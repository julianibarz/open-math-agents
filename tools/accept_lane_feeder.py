"""Opt-in box feeder support; no authentication policy or receipt verification lives here.

Only --loop uses the runtime. All persisted data is scheduling metadata and claim/receipt
identifiers, never credentials, submitted content, responses or exception messages.
"""
import email.utils
import fcntl
import http.client
import json
import math
import os
import random
import re
import tempfile
import threading
import time
import urllib.error


class CoolingDown(Exception):
    pass


class Stopped(Exception):
    pass


def settings(c, env, loop, state_dir):
    """Strict settings for the opt-in path. Errors name the variable, never its value."""
    def integer(name, default, lo, hi, alias=None):
        values = []
        for key in (name, alias):
            if key is None or key not in env:
                continue
            value = env[key]
            if not re.fullmatch(r"[0-9]{1,7}", value) or not lo <= int(value) <= hi:
                raise ValueError(f"{key}: integer {lo}..{hi} required")
            values.append(int(value))
        if len(set(values)) > 1:
            raise ValueError(f"{name} and {alias} disagree")
        return values[0] if values else default

    c.inflight = integer("OMA_ACCEPT_LANE_INFLIGHT", 4 if c.key_mode else 1, 1, 32, "ACCEPT_LANE_INFLIGHT")
    c.idle_only = bool(integer("OMA_ACCEPT_LANE_IDLE_ONLY", 0 if c.key_mode else 1, 0, 1, "ACCEPT_LANE_IDLE_ONLY"))
    order = env.get("OMA_ACCEPT_LANE_ORDER", "normal" if c.key_mode else "last")
    if order not in ("normal", "last"):
        raise ValueError("OMA_ACCEPT_LANE_ORDER: normal or last required")
    c.order_last = order == "last"
    c.backoff_base = integer("OMA_ACCEPT_LANE_BACKOFF_BASE", 5, 1, 3600)
    c.backoff_max = integer("OMA_ACCEPT_LANE_BACKOFF_MAX", 60, c.backoff_base, 3600)
    if not loop:
        return
    if c.once:
        raise ValueError("--loop conflicts with ACCEPT_LANE_ONCE=1")
    if not state_dir or not os.path.isabs(state_dir) or not os.path.isdir(state_dir):
        raise ValueError("--loop requires an existing absolute ACCEPT_LANE_STATE_DIR (or STATE_DIRECTORY)")
    c.feeder_state = os.path.join(state_dir, "feeder.json")
    c.feeder_lock = os.path.join(state_dir, "feeder.lock")
    c.heartbeat_file = env.get("OMA_ACCEPT_LANE_HEARTBEAT_FILE", os.path.join(state_dir, "heartbeat.json"))
    c.stop_file = env.get("OMA_ACCEPT_LANE_STOP_FILE", os.path.join(state_dir, "STOP"))
    paths = [c.feeder_state, c.feeder_lock, c.heartbeat_file, c.stop_file,
             c.checks.path, c.syncs.path, c.site_key, env["LEANFAST_SECRET_FILE"]]
    if c.status_file:
        paths.append(c.status_file)
    if len({os.path.realpath(p) for p in paths}) != len(paths):
        raise ValueError("feeder paths must be distinct from each other and credential/status/check files")
    for name, path in (("OMA_ACCEPT_LANE_HEARTBEAT_FILE", c.heartbeat_file),
                       ("OMA_ACCEPT_LANE_STOP_FILE", c.stop_file)):
        if not os.path.isabs(path) or not os.path.isdir(os.path.dirname(path)) or os.path.islink(path):
            raise ValueError(f"{name}: absolute path in an existing directory required (no symlink)")
        if os.path.exists(path) and not os.path.isfile(path):
            raise ValueError(f"{name}: file path required")


def atomic_json(path, value):
    fd, tmp = tempfile.mkstemp(prefix=".feeder-", dir=os.path.dirname(path))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(value, f, separators=(",", ":"), allow_nan=False)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
        fd = os.open(os.path.dirname(path), os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def backoff(base, cap, failures):
    ceiling = min(cap, base * 2 ** min(max(0, failures - 1), 20))
    return random.uniform(ceiling / 2, ceiling)


def retry_after(headers, body, now):
    """Retry-After seconds or HTTP-date, JSON retry_after, and exhausted GitHub windows."""
    delays = [0]
    for value in (headers.get("Retry-After"), body.get("retry_after") if isinstance(body, dict) else None):
        if value is None or isinstance(value, bool):
            continue
        try:
            delay = float(value)
        except (TypeError, ValueError):
            try:
                delay = email.utils.parsedate_to_datetime(str(value)).timestamp() - now
            except (TypeError, ValueError, OverflowError):
                continue
        if math.isfinite(delay):
            delays.append(max(0, delay))
    if headers.get("X-RateLimit-Remaining") == "0":
        try:
            delay = float(headers.get("X-RateLimit-Reset", 0)) - now
            if math.isfinite(delay):
                delays.append(max(0, delay))
        except (ValueError, TypeError):
            pass
    return max(delays)


def rate_limited(status, headers, body):
    if status == 429:
        return True
    if status != 403:
        return False
    reason = " ".join(str(body.get(k, "")) for k in ("error", "message")) if isinstance(body, dict) else ""
    reason = reason.lower().replace("_", " ").replace("-", " ")
    return (headers.get("Retry-After") is not None or headers.get("X-RateLimit-Remaining") == "0"
            or any(s in reason for s in ("rate limit", "secondary limit", "abuse detection")))


class Feeder:
    def __init__(self, cfg, stop, stop_left, log):
        self.cfg, self.stop, self.stop_left, self.log = cfg, stop, stop_left, log
        self.lock = threading.RLock()
        self.requests = {name: threading.Lock() for name in ("site", "gateway")}
        self.state, self.last_result, self.last_beat = "starting", None, 0
        self.failed = False
        self.data = {"cooldowns": {}, "pending": {}}
        self.owner = open(cfg.feeder_lock, "a", encoding="utf-8")
        try:
            fcntl.flock(self.owner, fcntl.LOCK_EX | fcntl.LOCK_NB)
            try:
                with open(cfg.feeder_state, encoding="utf-8") as f:
                    self.data = json.load(f)
            except FileNotFoundError:
                pass
            self._validate()
            self._save()  # Refuse to start if durable scheduling cannot be written.
            self.heartbeat(force=True)
        except Exception:
            self.owner.close()
            raise

    def _validate(self):
        if (not isinstance(self.data, dict) or set(self.data) != {"cooldowns", "pending"}
                or not all(isinstance(v, dict) for v in self.data.values())):
            raise ValueError("invalid feeder state")
        for source, v in self.data["cooldowns"].items():
            if (source not in self.requests or not isinstance(v, dict) or set(v) != {"until", "delay"}
                    or type(v["until"]) not in (int, float) or not math.isfinite(v["until"]) or v["until"] < 0
                    or v["delay"] not in (300, 600)):
                raise ValueError("invalid cooldown")
        for claim, v in self.data["pending"].items():
            if (not re.fullmatch(r"c[0-9]{14}hzl[0-9a-f]{8,16}", claim) or not isinstance(v, dict)
                    or set(v) != {"seqs", "mode"} or v["mode"] not in ("live", "shadow")
                    or not isinstance(v["seqs"], list) or any(type(n) is not int for n in v["seqs"])):
                raise ValueError("invalid pending claim")

    def _save(self):
        try:
            atomic_json(self.cfg.feeder_state, self.data)
        except OSError:
            self.failed = True
            self.stop_left()
            self.stop.set()
            self.log("feeder state write failed: stopping; pending claims require recovery")
            raise

    def close(self):
        self.owner.close()

    def stopping(self):
        if os.path.exists(self.cfg.stop_file) and not self.stop.is_set():
            self.stop_left()
            self.stop.set()
        return self.stop.is_set()

    def wait(self, seconds, must=False):
        end = time.monotonic() + max(0, seconds)
        while True:
            try:
                self.heartbeat()
            except OSError:
                self.failed = True
                self.stop_left()
                self.stop.set()
                self.log("feeder heartbeat unavailable: stopping")
                return False
            stopping = self.stopping()
            left = end - time.monotonic()
            if stopping and (not must or self.stop_left() <= left + 2):
                return False  # Never shorten Retry-After to fit the shutdown budget.
            if left <= 0:
                return True
            if stopping:
                time.sleep(min(left, 0.25))
            else:
                self.stop.wait(min(left, 0.25))

    def cooldown_left(self):
        with self.lock:
            return max([0] + [v["until"] - time.time() for v in self.data["cooldowns"].values()])

    def heartbeat(self, state=None, result=None, force=False):
        with self.lock:
            if state is not None:
                self.state = state
            if result is not None:
                self.last_result = result
            now = time.time()
            if not force and now - self.last_beat < 10:
                return
            state = "stopping" if self.stopping() and self.state != "stopped" else self.state
            if state not in ("stopping", "stopped") and self.cooldown_left() > 0:
                state = "cooldown"
            atomic_json(self.cfg.heartbeat_file, {
                "time": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)), "pid": os.getpid(),
                "state": state, "last_result": self.last_result, "pending_claims": len(self.data["pending"]),
            })
            self.last_beat = now

    def remember(self, claim, mode, seqs):
        with self.lock:
            self.data["pending"][claim] = {"mode": mode, "seqs": list(seqs)}
            self._save()

    def released(self, claim, seqs):
        with self.lock:
            row = self.data["pending"].get(claim)
            if row is None:
                return
            row["seqs"] = [s for s in row["seqs"] if s not in seqs]
            if not row["seqs"]:
                del self.data["pending"][claim]
            try:
                self._save()
            except OSError:
                pass   # Stop is set; still give back over HTTP. The older journal is safe to replay.

    def pending(self):
        with self.lock:
            return {k: {"mode": v["mode"], "seqs": list(v["seqs"])} for k, v in self.data["pending"].items()}

    def request(self, source, send, must=False, on_limit=None):
        """One request normally; cleanup retries obey the same persisted gate, even on STOP.

        Each service serializes its requests, including the response and durable reservation.
        An expired cooldown reserves the next window BEFORE probing, so a restart cannot
        produce a second probe. A successful probe reopens normal traffic.
        """
        with self.requests[source]:
            for attempt in range(8 if must else 1):
                if self.stopping() and (not must or self.stop_left() <= 2):
                    if must:
                        return {"status": 0, "body": None}
                    raise Stopped()
                with self.lock:
                    cd = self.data["cooldowns"].get(source)
                    wait = max(0, cd["until"] - time.time()) if cd else 0
                if wait:
                    if not must:
                        raise CoolingDown()
                    if not self.wait(wait, must=True):
                        return {"status": 429, "body": None}
                with self.lock:
                    if cd:
                        cd["until"] = time.time() + cd["delay"]
                        self._save()
                headers = {}
                try:
                    status, raw, headers = send()
                except urllib.error.HTTPError as e:
                    status, headers = e.code, e.headers or {}
                    try:
                        raw = e.read()
                    except (OSError, http.client.HTTPException):
                        raw = b""
                    finally:
                        e.close()
                except (urllib.error.URLError, OSError, ValueError, http.client.HTTPException):
                    status, raw = 0, b""
                try:
                    body = json.loads(raw or b"null")
                except (ValueError, UnicodeError):
                    body = None
                limited = rate_limited(status, headers, body)
                if limited:
                    with self.lock:
                        delay = min(600, cd["delay"] * 2) if cd else 300
                        wait = max(delay, retry_after(headers, body, time.time()))
                        self.data["cooldowns"][source] = {"until": time.time() + wait, "delay": delay}
                        self._save()
                    if on_limit is not None:
                        on_limit(status)
                    self.log(f"feeder {source}: HTTP {status}, cooldown {math.ceil(wait)} s")
                    self.heartbeat(result="rate_limited", force=True)
                    if not must:
                        raise CoolingDown()
                elif cd and 200 <= status < 300:
                    with self.lock:
                        self.data["cooldowns"].pop(source, None)
                        self._save()
                if not must or (not limited and status != 0 and status < 500):
                    return {"status": status, "body": body}
                if attempt < 7 and not self.wait(wait if limited else backoff(
                        self.cfg.backoff_base, self.cfg.backoff_max, attempt + 1), must=True):
                    break
            return {"status": status, "body": body, "rate_limited": limited}

    def gateway_call(self, lf, method, path, payload=None, timeout=90):
        def send():
            limit = min(timeout, max(1, self.stop_left())) if self.stop.is_set() else timeout
            return lf._signed(method, path, payload, timeout=limit)
        return self.request("gateway", send, must=method == "DELETE")
