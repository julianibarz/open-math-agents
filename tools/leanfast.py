#!/usr/bin/env python3
"""Client for the leanfast checking server (offered by Julian Ibarz, 5 Dec 2026). Not wired into any lane yet.

Intended use, pending Metavert's and the owner's decision: a FAST-REJECT pre-pass only. A file leanfast rejects on a
clear compile error can be rejected at once; a file it accepts (or one that faults or times out) still goes through
tools/check.sh as today, so the official Lean toolchain stays the only thing that can make a proof count.

Configuration, all from the environment (repository secrets / variables, never committed):
  LEANFAST_URL     base URL, e.g. https://leanfast.example.org   (unset: the client refuses to run)
  LEANFAST_KEY_ID  key id sent in X-LF-Key
  LEANFAST_SECRET  HMAC secret (hex string, used as given)

Auth (server spec): X-LF-Timestamp = unix seconds; X-LF-Signature = hex HMAC-SHA256(secret,
  timestamp + "." + METHOD + "." + path + "." + sha256_hex(body)); requests more than 5 min off are rejected.
  The signed path is the full request target: path, plus "?" and the query exactly as sent (confirmed 5 Dec).

Usage:
  leanfast.py check FILE [--commit SHA]            one file (POST /v1/check, waits up to 60 s); prints the JSON result
  leanfast.py batch --commit SHA FILE...           POST /v1/batches, then follows /events until batch.done;
                                                   prints one JSON result per line (id = file path)

Steps for tools/site_batch.sh (the site's remote lanes, SITE_REMOTE_WAVES=1). Each prints ONE JSON line
{"status": HTTP status (0: no answer), "retry_after": s or null, "body": the server's JSON or null} and exits 0 (never
raises: the caller decides what an error means):
  leanfast.py capacity                             GET /v1/capacity
  leanfast.py submit MANIFEST --commit SHA [--client-batch-id ID] [--try-timeout S] [--lease S]
                                                   POST /v1/batches; MANIFEST: "<id>\t<path>\t<order>\t<file>" lines
  leanfast.py events BATCH AFTER WAIT              GET /v1/batches/BATCH/events?after=AFTER&wait=WAIT (keeps its lease)
  leanfast.py renew BATCH                          POST /v1/batches/BATCH/renew
  leanfast.py cancel BATCH                         DELETE /v1/batches/BATCH (its queued and running jobs)
"""
import hashlib, hmac, json, os, sys, time, urllib.error, urllib.parse, urllib.request

TIMEOUT = 90


def _key(secret: str) -> bytes:
    """HMAC key: the hex-decoded secret (confirmed against the live server, 5 Dec); LEANFAST_KEY_MODE=raw uses the UTF-8 string.
    Surrounding whitespace (e.g. a trailing newline pasted into a repository secret) is always dropped."""
    s = secret.strip()
    return bytes.fromhex(s) if os.environ.get("LEANFAST_KEY_MODE", "hex") == "hex" else s.encode()


def sign(secret: str, ts: str, method: str, path: str, body: bytes) -> str:
    msg = f"{ts}.{method.upper()}.{path}.{hashlib.sha256(body).hexdigest()}"
    return hmac.new(_key(secret), msg.encode(), hashlib.sha256).hexdigest()


def verify_callback(secret: str, headers: dict, method: str, path: str, body: bytes, now: float | None = None) -> bool:
    """True when a callback really comes from the server: valid signature and a timestamp within 5 minutes."""
    try:
        ts = headers["X-LF-Timestamp"]
        if abs((now or time.time()) - int(ts)) > 300:
            return False
        return hmac.compare_digest(sign(secret, ts, method, path, body), headers["X-LF-Signature"])
    except (KeyError, ValueError):
        return False


def _config():
    url, key, secret = (os.environ.get(k, "").strip() for k in ("LEANFAST_URL", "LEANFAST_KEY_ID", "LEANFAST_SECRET"))
    if not (url and key and secret):
        sys.exit("leanfast: LEANFAST_URL, LEANFAST_KEY_ID and LEANFAST_SECRET must all be set")
    return url.rstrip("/"), key, secret


def request(method: str, path: str, payload=None, timeout: int = TIMEOUT):
    base, key, secret = _config()
    body = b"" if payload is None else json.dumps(payload, separators=(",", ":")).encode()
    ts = str(int(time.time()))
    req = urllib.request.Request(base + path, data=body if payload is not None else None, method=method)
    req.add_header("X-LF-Key", key)
    req.add_header("X-LF-Timestamp", ts)
    u = urllib.parse.urlsplit(base + path)
    req.add_header("X-LF-Signature", sign(secret, ts, method, u.path + ("?" + u.query if u.query else ""), body))
    if payload is not None:
        req.add_header("Content-Type", "application/json")
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.load(r)


def call(method: str, path: str, payload=None, timeout: int = TIMEOUT) -> dict:
    """request(), but every outcome as {status, retry_after, body}: an HTTP error keeps its status (429: Retry-After),
    no answer at all (network, TLS, timeout) is status 0."""
    try:
        return {"status": 200, "retry_after": None, "body": request(method, path, payload, timeout)}
    except urllib.error.HTTPError as e:
        try:
            body = json.loads(e.read() or b"null")
        except ValueError:
            body = None
        ra = e.headers.get("Retry-After") if e.headers else None
        return {"status": e.code, "retry_after": int(ra) if ra and ra.isdigit() else None, "body": body}
    except (urllib.error.URLError, OSError, ValueError) as e:
        return {"status": 0, "retry_after": None, "body": {"error": str(e)[:200]}}


def _submit(argv: list[str]) -> dict:
    manifest, opts = argv[0], {}
    flags = {"--commit": ("oma_commit", str), "--client-batch-id": ("client_batch_id", str),
             "--try-timeout": ("try_timeout_s", int), "--lease": ("lease_s", int)}
    rest = argv[1:]
    while rest and rest[0] in flags and len(rest) >= 2:
        name, conv = flags[rest[0]]
        opts[name] = conv(rest[1]); rest = rest[2:]
    files = []
    with open(manifest, encoding="utf-8") as m:
        for line in m:
            fid, path, order, fname = line.rstrip("\n").split("\t")
            with open(fname, encoding="utf-8") as f:
                files.append({"id": fid, "path": path, "order": int(order), "content": f.read()})
    return call("POST", "/v1/batches", {"files": files, **opts}, timeout=120)


def _file(path: str) -> dict:
    with open(path, encoding="utf-8") as f:
        return {"id": path, "path": path, "content": f.read()}


def check(path: str, commit: str) -> dict:
    return request("POST", "/v1/check", {"oma_commit": commit, "file": _file(path)}, timeout=75)


def _result(event: dict) -> dict | None:
    """A job event as one flat result {id, path, verdict, reason, log, elapsed_ms, ...}; None for other events.
    Event shape (server author, 5 Dec): {"event_id", "type": "job.done"|"job.failed"|"batch.done", "batch_id", "created",
    "data"}; job data = {"job_id", "id", "path", "state": "done"|"failed", "result": {"verdict", "reason", "log", ...}}."""
    if event.get("type") not in ("job.done", "job.failed"):
        return None
    d = event.get("data") or {}
    r = dict(d.get("result") or {})
    r.setdefault("verdict", "fault")  # a failed job without a verdict is a fault: fall back to the official check
    return {"id": d.get("id"), "path": d.get("path"), "job_id": d.get("job_id"), "state": d.get("state"), **r}


def events(batch_id: str, after: int = 0, wait: int = 30):
    """GET /v1/batches/{id}/events: returns (events, next_after, batch_done)."""
    ev = request("GET", f"/v1/batches/{urllib.parse.quote(batch_id)}/events?after={after}&wait={wait}", timeout=wait + 15)
    return ev.get("events", []), int(ev.get("next_after", after)), bool(ev.get("batch_done"))


def batch(paths: list[str], commit: str, deadline_s: int = 3600):
    """Yields one result per file as it finishes; a file with no answer by the deadline yields verdict 'fault'.
    `commit` must be a commit on main (the server refuses others); it commits each file on top and runs that commit's
    own tools/batch_check.sh. A proof whose statement is not on main yet gets the missing-prerequisite rejection."""
    b = request("POST", "/v1/batches", {"oma_commit": commit, "files": [_file(p) for p in paths]})
    bid, after, left = b["batch_id"], 0, set(paths)
    end = time.time() + deadline_s
    while left and time.time() < end:
        try:
            evs, after, done = events(bid, after)
        except (urllib.error.URLError, TimeoutError):
            time.sleep(5)
            continue
        for e in evs:
            r = _result(e)
            if r and r["id"] in left:
                left.discard(r["id"])
                yield r
        if done:
            break
    for p in sorted(left):
        yield {"id": p, "verdict": "fault", "reason": "no answer from leanfast before the deadline"}


def main(argv):
    if len(argv) >= 2 and argv[0] == "check":
        commit = argv[argv.index("--commit") + 1] if "--commit" in argv else os.environ.get("OMA_COMMIT", "")
        print(json.dumps(check(argv[1], commit)))
    elif argv[:1] == ["batch"] and "--commit" in argv:
        i = argv.index("--commit")
        commit, files = argv[i + 1], argv[1:i] + argv[i + 2:]
        for r in batch(files, commit):
            print(json.dumps(r), flush=True)
    elif argv[:1] == ["capacity"]:
        print(json.dumps(call("GET", "/v1/capacity", timeout=30)))
    elif argv[:1] == ["submit"] and len(argv) >= 2:
        print(json.dumps(_submit(argv[1:])))
    elif argv[:1] == ["events"] and len(argv) == 4:
        q = urllib.parse.quote(argv[1])
        print(json.dumps(call("GET", f"/v1/batches/{q}/events?after={int(argv[2])}&wait={int(argv[3])}", timeout=int(argv[3]) + 20)))
    elif argv[:1] == ["renew"] and len(argv) == 2:
        print(json.dumps(call("POST", f"/v1/batches/{urllib.parse.quote(argv[1])}/renew", {}, timeout=30)))
    elif argv[:1] == ["cancel"] and len(argv) == 2:
        print(json.dumps(call("DELETE", f"/v1/batches/{urllib.parse.quote(argv[1])}", timeout=30)))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
