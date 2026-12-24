#!/usr/bin/env python3
"""Opt-in retry ledger. No PR code is read or executed. One JSON line per target.

Only the merger dispatcher submits reruns. Workers report results, and batch census
consumes batch_wait rows. Intent must be checkpointed before `submit`; an ambiguous
POST is reconciled by run_attempt, never blindly sent a second time.
Optional .github/merger-retry-seed rows are PR HEAD RUN (whitespace separated,
with # comments); absent means no seeds. Holds use failure evidence and the
existing merger_hold.txt configuration, never built-in PR numbers.
"""
import base64
import contextlib
import copy
import datetime
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time
import zipfile

HEAD = re.compile(r"[0-9a-f]{40}")
FILE = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
MEMORY = re.compile(r"out.of.memory|memory|oom|bad_alloc|allocation failed|exit (?:code )?137", re.I)
TRANSIENT = re.compile(r"timeout|timed out|download|HTTP (?:429|5\d\d)|connection|network|runner|rate.limit|unavailable|EOF", re.I)
TERMINAL = {"exhausted", "memory-held", "human", "settled", "stale", "superseded"}
# A guarded submission needs at least four reads before its POST. Commands may
# use the whole tick, but never extend the dispatcher's shared deadline.
COMMAND_BUDGET = 8
API_TIMEOUT = 2
POST_MIN_BUDGET = 1.5
MAX_RESUMES = 3
SAVE_FAILURE_TTL = 3600
PREPARED_TTL = 120
VERDICT_WAIT_TTL = 30 * 60
POLL = 300
QUARANTINE = "merger-retry-quarantine.jsonl"
# Legacy censuses have no reservation owner or only a boolean result marker.
# Their maximum job lifetime is census (50 minutes) plus checker (90 minutes);
# never reserve a missing result forever.
BATCH_LEASE = 3 * 3600


def enabled(base):
    return (Path(base) / ".github/merger-retry").is_file()


def warn_bad_line(path, number, raw):
    """One warning per distinct bad line, including across short-lived CLI calls."""
    digest = hashlib.sha256(raw).hexdigest()
    marker = Path(path).parent / (".retry-bad-" + digest)
    try:
        fd = os.open(marker, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        os.close(fd)
    except FileExistsError:
        return
    except OSError:
        # Diagnostics must never turn corrupt optional state into an outage.
        pass
    print(f"merger retry: skipped bad line {number} in {path}", file=sys.stderr)


def valid_row(r):
    assert isinstance(r, dict)
    assert isinstance(r["run"], str) and re.fullmatch(r"[1-9][0-9]*", r["run"])
    assert isinstance(r["head"], str)
    for name in ("observed", "due", "failures"):
        assert type(r[name]) is int and r[name] >= 0
    for name in ("poll_after", "watch_after", "pending_at", "completed_at", "queued_at",
                 "read_failures", "watch_ready", "awaiting_result", "selected_at", "resumes", "validated_at",
                 "save_failures", "save_failed_at", "verdict_wait_since", "batch_released_since"):
        if name in r:
            assert type(r[name]) is int and r[name] >= 0
    for name in ("checkpointed", "checkpoint_pending"):
        if name in r:
            assert type(r[name]) is bool
    if "verdict_waiting" in r:
        assert type(r["verdict_waiting"]) is bool
    if "comment_body" in r:
        assert isinstance(r["comment_body"], str)
    assert isinstance(r["status"], str)
    if r.get("discovery") is True:
        assert r["observed"] > 0
        assert r["key"] == f"discover:{r['run']}.{r['observed']}"
        assert r["status"] in {"discovery", "discovered", "human"}
        if "seed_pr" in r:
            assert type(r["seed_pr"]) is int and r["seed_pr"] > 0 and HEAD.fullmatch(r["head"])
    else:
        assert type(r["pr"]) is int and r["pr"] > 0
        assert HEAD.fullmatch(r["head"]) and isinstance(r["file"], str) and FILE.fullmatch(r["file"])
        assert type(r["attempts"]) is int and r["attempts"] >= 0
        assert r["key"] == target(r["pr"], r["head"], r["file"])
        assert r["status"] in TERMINAL | {"waiting", "batch_wait", "pending", "result_wait"}
        for name in ("links", "seen"):
            assert isinstance(r[name], list) and all(isinstance(x, str) for x in r[name])


def quarantine_lines(path, rejected=()):
    """Keep rejected raw lines before any ledger rewrite, including duplicates.

    A separate short lock serializes readers that find corruption concurrently.
    Failure to preserve evidence must fail closed, not return a partial ledger.
    """
    path = Path(path).parent / QUARANTINE
    if not rejected:
        return path.read_bytes().splitlines(keepends=True) if path.exists() else []
    with path.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        lines = path.read_bytes().splitlines(keepends=True) if path.exists() else []
        for line in rejected:
            if not line.endswith(b"\n"):
                line += b"\n"
            if line not in lines:
                lines.append(line)
        atomic(path, b"".join(line if line.endswith(b"\n") else line + b"\n" for line in lines))
        directory = os.open(path.parent, os.O_RDONLY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
        return lines


def quarantine_matches(lines, *, run=None, head=None, pr=None):
    for raw in lines:
        try:
            row = json.loads(raw)
        except (ValueError, RecursionError):
            row = None
        if not isinstance(row, dict):
            # A truncated object may still identify a lost retry. Recover only
            # complete scalar identity fields, never arbitrary text/JSON values.
            row = {}
            if raw.lstrip().startswith(b"{"):
                for name, pattern in (
                        ("pr", rb'([1-9][0-9]*)'), ("seed_pr", rb'([1-9][0-9]*)'),
                        ("head", rb'"([0-9a-f]{40})"'), ("run", rb'"([1-9][0-9]*)"')):
                    values = set(re.findall(rb'(?:\{|,)\s*"' + name.encode() + rb'"\s*:\s*'
                                            + pattern + rb'\s*(?=[,}]|$)', raw))
                    if len(values) == 1:
                        value = values.pop().decode("ascii")
                        try:
                            row[name] = int(value) if name in {"pr", "seed_pr"} else value
                        except ValueError:
                            pass  # e.g. an integer beyond Python's parsing limit
        saved_run = str(row.get("run", ""))
        saved_head = row.get("head")
        saved_pr = row.get("pr", row.get("seed_pr"))
        known_run = re.fullmatch(r"[1-9][0-9]*", saved_run)
        known_head = isinstance(saved_head, str) and HEAD.fullmatch(saved_head)
        known_pr = type(saved_pr) is int and saved_pr > 0
        # Execution budgets belong to the PR/head, even across workflow or
        # synthetic batch run IDs. Run/artifact-only lookups remain specific.
        if pr is not None and head and known_pr and known_head:
            if pr == saved_pr and head == saved_head:
                return True
            continue
        matches = []
        if run is not None and known_run:
            matches.append(str(run) == saved_run)
        if head and known_head:
            matches.append(head == saved_head)
        if pr is not None and known_pr:
            matches.append(pr == saved_pr)
        # Unknown identity is audit evidence, not a wildcard. All comparable
        # fields must agree: one shared head must not poison another PR/run.
        if matches and all(matches):
            return True
    return False


def read_rows(path):
    rows = {}
    rejected = []
    try:
        lines = Path(path).read_bytes().splitlines(keepends=True)
    except FileNotFoundError:
        lines = []
    for number, line in enumerate(lines, 1):
        try:
            r = json.loads(line)
            valid_row(r)
            assert r["key"] not in rows
        except (ValueError, KeyError, TypeError, AssertionError, RecursionError):
            warn_bad_line(path, number, line)
            rejected.append(line)
            continue
        rows[r["key"]] = r
    quarantine = quarantine_lines(path, rejected)
    for r in rows.values():
        if quarantine_matches(quarantine, run=r["run"], head=r["head"], pr=r.get("pr")):
            r["needs_reconciliation"] = True
            if r.get("discovery") and r["status"] == "discovered" and not any(
                    not t.get("discovery") and t["run"] == r["run"] for t in rows.values()):
                # A completed marker must not hide a lost active target.
                r.update(status="discovery", due=0)
                r.pop("poll_after", None)
    return rows


def target(pr, head, file):
    return f"{pr}:{head}:{file}"


def atomic(path, value):
    path = Path(path)
    fd, name = tempfile.mkstemp(dir=path.parent, prefix=".retry-")
    try:
        with os.fdopen(fd, "wb" if isinstance(value, bytes) else "w") as f:
            f.write(value)
            f.flush()
            os.fsync(f.fileno())
        os.replace(name, path)
    finally:
        if os.path.exists(name):
            os.unlink(name)


def encoded(rows):
    return "".join(json.dumps(r, sort_keys=True) + "\n" for _, r in sorted(rows.items()))


class APIError(Exception):
    pass


class BudgetExpired(APIError):
    pass


class Retry:
    def __init__(self, root, now=None):
        self.root = Path(root)
        self.base = self.root / "base"
        self.path = self.root / "merger-retry.jsonl"
        self.now = int(time.time()) if now is None else now
        self.rows = {}
        self.deadline = min(time.monotonic() + COMMAND_BUDGET,
                            float(os.environ.get("OMA_RETRY_DEADLINE", "inf")))
        self.original = None
        self.lock_depth = 0

    @contextlib.contextmanager
    def locked(self):
        with (self.root / "merger-retry.lock").open("a") as f:
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as error:
                raise APIError("retry ledger busy; retry next tick") from error
            self.rows = read_rows(self.path)
            before = encoded(self.rows)
            self.lock_depth += 1
            try:
                yield
                after = encoded(self.rows)
                if before != after:
                    atomic(self.path, after)
            finally:
                self.lock_depth -= 1

    def load(self):
        # Atomic replacement makes readers safe without acquiring the writer lock.
        self.rows = read_rows(self.path)
        self.original = copy.deepcopy(self.rows)

    def commit(self):
        """Compare each changed row with its snapshot; concurrent results win."""
        if self.original is None:  # in-memory callers
            return set(self.rows)
        planned, original = self.rows, self.original
        applied = set()
        with self.locked():
            for key, row in planned.items():
                if self.rows.get(key) == original.get(key):
                    self.rows[key] = row
                    applied.add(key)
        self.rows = planned
        self.original = copy.deepcopy(planned)
        return applied

    def managed(self, run_id, head):
        return quarantine_matches(quarantine_lines(self.path), run=run_id, head=head) or any(
                   not r.get("discovery") and r["run"] == str(run_id) and r["head"] == head
                   for r in self.rows.values())

    def api(self, endpoint, method="GET", body=None, *, raw=False):
        assert not self.lock_depth, "network I/O under retry ledger lock"
        # Reads use the App-aware wrapper; writes use the actions-capable base
        # token once. Falling back after a timeout could submit a second request.
        env = os.environ.copy()
        args = ["api", f"repos/{env['REPO']}/{endpoint}"]
        if method != "GET":
            args += ["-X", method]
        if body is not None:
            args += ["-f", f"body={body}"]
        if method == "POST":
            env["GH_TOKEN"] = env.get("GH_TOKEN_BASE", env.get("GH_TOKEN", ""))
            cmd = [env.get("GH_BIN", "gh"), *args]
        else:
            cmd = [env.get("BASH", "bash"), "-c", 'gh "$@"', "_", *args]
        try:
            remaining = self.deadline - time.monotonic()
            if remaining <= 0 or (method == "POST" and remaining < POST_MIN_BUDGET):
                raise BudgetExpired("retry tick budget; retry next tick")
            stdout, stderr, code = self.process(cmd, env=env, **({"binary": True} if raw else {}))
        except subprocess.TimeoutExpired as e:
            if method == "GET":
                raise BudgetExpired("retry read timed out; retry next tick") from e
            raise APIError("ambiguous timeout") from e
        if code:
            raise APIError(stderr[-500:].decode(errors="replace") if raw else stderr[-500:])
        if raw:
            return stdout
        return json.loads(stdout) if stdout.strip() else None

    def process(self, cmd, *, env=None, limit=None, input=None, binary=False):
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            raise BudgetExpired("retry tick budget; retry next tick")
        # Bound checkpoint writes/pushes as well as API calls. Kill the whole process
        # group so wrappers/transport children cannot outlive the deadline.
        with subprocess.Popen(cmd, env=env, text=not binary, stdin=subprocess.PIPE if input is not None else None,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as p:
            try:
                stdout, stderr = p.communicate(timeout=min(API_TIMEOUT if limit is None else limit, remaining),
                                               **({"input": input} if input is not None else {}))
            except subprocess.TimeoutExpired:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(p.pid, signal.SIGKILL)
                p.communicate()
                raise
        return stdout, stderr, p.returncode

    def checkpoint_commit(self, directory, files):
        """All local Git writes share the tick's deadline, including children."""
        def git(*args, input=None):
            try:
                stdout, stderr, code = self.process(["git", "-C", str(self.base), *args],
                                                    input=input, limit=COMMAND_BUDGET)
            except subprocess.TimeoutExpired as error:
                raise APIError("retry checkpoint local write timed out") from error
            if code:
                raise APIError(stderr[-500:])
            return stdout.strip()

        # One process for the blobs avoids paying process startup per state file.
        hashes = git("hash-object", "-w", "--", *(str(Path(directory) / f) for f in files)).splitlines()
        if len(hashes) != len(files) or any(not HEAD.fullmatch(h) for h in hashes):
            raise APIError("incomplete checkpoint blobs")
        tree = git("mktree", input="".join(f"100644 blob {h}\t{f}\n" for h, f in zip(hashes, files)))
        return git("-c", "user.name=oma-merger", "-c", "user.email=oma-merger@users.noreply.github.com",
                   "commit-tree", tree, "-m", "merger state")

    def checkpoint_push(self, commit):
        try:
            _, stderr, code = self.process(
                ["git", "-C", str(self.base), "push", "-q", "--force", "origin",
                 f"{commit}:refs/heads/merger-state"], limit=COMMAND_BUDGET)
        except subprocess.TimeoutExpired as error:
            raise APIError("retry checkpoint timed out") from error
        if code:
            raise APIError(stderr[-500:])

    def paged(self, endpoint, field=None):
        rows = []
        for page in range(1, 11):
            data = self.api(f"{endpoint}{'&' if '?' in endpoint else '?'}per_page=100&page={page}")
            data = data[field] if field else data
            if not isinstance(data, list):
                raise APIError("incomplete listing")
            rows += data
            if len(data) < 100:
                return rows
        raise APIError("listing truncated")

    def add(self, pr, head, file, run, attempt, kind, reason="", batch=None):
        if batch is None and not re.fullmatch(r"[1-9][0-9]*", str(run)):
            return None  # synthetic, unmanaged batch FAULT: no retry event
        assert HEAD.fullmatch(head) and FILE.fullmatch(file) and int(pr) > 0
        key = target(int(pr), head, file)
        r = self.rows.get(key)
        if r is None:
            r = dict(key=key, pr=int(pr), head=head, file=file, run=str(batch['run'] if batch else run), observed=0,
                     attempts=0, due=self.now, status="waiting", failures=0, links=[], seen=[])
            self.rows[key] = r
        if r.get("needs_reconciliation") or quarantine_matches(quarantine_lines(self.path), run=run, head=head, pr=int(pr)):
            r.update(needs_reconciliation=True, status="human", note="quarantined retry requires reconciliation")
            return r
        # A delivery timeout stops submissions, but must not discard the result
        # of the exact execution we were waiting for. Other human holds stay put.
        awaiting = r.get("awaiting_result")
        if awaiting is None and r.get("note") == "completed retry has no matched result; inspect its artifact":
            awaiting = r.get("watch_ready")  # completion recorded by older ledgers
        late_result = (batch is None and awaiting == int(attempt)
                       and str(run) == r["run"] and int(attempt) > r["observed"])
        if r["status"] in TERMINAL and not (r["status"] == "human" and late_result):
            return r
        event = f"{run}.{attempt}" if batch is None else f"batch:{batch['run']}:{batch['attempt']}"
        if event in r["seen"]:
            return r
        if kind == "startup" and r.get("kind") == "batch" and str(run) == r["run"]:
            # A further failure to START the old workflow must not release a
            # reservation already handed to a running batch round.
            r["seen"].append(event)
            r["observed"] = max(r["observed"], int(attempt))
            return r
        if batch is not None:
            # Synthetic batch row attempt=3 is NOT GitHub's run_attempt.
            if batch.get("parent") != key or batch.get("attempt") != r["attempts"] + 1:
                r.update(status="human", note="batch result does not match the saved execution budget")
                return r
            r["attempts"] = batch["attempt"]
            r["kind"] = "batch"
        elif str(run) != r["run"]:
            if int(run) < int(r["run"]):
                return r
            # A newer result never grants another three tries.
            r.update(status="superseded", note="another run exists for this head; inspect its result")
            return r
        else:
            if int(attempt) < r["observed"]:
                return r
            r["observed"] = int(attempt)
            if kind != "startup":
                r["attempts"] = max(r["attempts"], int(attempt))
            r["kind"] = "batch" if kind == "startup" else "fault"
        r["seen"].append(event)
        rid = batch["run"] if batch else run
        r["links"] = list(dict.fromkeys([*r["links"], str(rid)]))
        self.clear_intent(r)
        r.pop("verdict_waiting", None)
        r.pop("pending_at", None)
        r.pop("poll_after", None)
        r.pop("watch_ready", None)
        r.pop("completed_at", None)
        r.pop("awaiting_result", None)
        r["note"] = reason[:500]
        if MEMORY.search(reason):
            r["status"] = "memory-held"
        elif r["attempts"] >= 3:
            r["status"] = "exhausted"
        elif kind != "startup" and batch is None and not (
                reason.startswith("checker produced no verdict: ") and TRANSIENT.search(reason)):
            r.update(status="human", note="fault is not a recognized transient: " + reason[:400])
        else:
            r.update(status="batch_wait" if r["kind"] == "batch" else "waiting",
                     due=self.now + (1200 if r["attempts"] >= 2 else 300), queued_at=self.now)
        return r

    def ingest(self, path):
        # Preserve raw TSV bytes, including empty head/title fields. Startup
        # discovery cannot go through the ordinary queue's strict row validator.
        kept = []
        for line in Path(path).read_text().splitlines(keepends=True):
            cols = line.rstrip("\n").split("\t")
            if (len(cols) >= 6 and cols[5] == "startup_failure" and re.fullmatch(r"[1-9][0-9]*", cols[0])
                    and re.fullmatch(r"[1-9][0-9]*", cols[2])):
                key = f"discover:{cols[0]}.{cols[2]}"
                if key not in self.rows:
                    self.rows[key] = dict(key=key, discovery=True, run=cols[0], head=cols[1], observed=int(cols[2]),
                                          status="discovery", due=self.now, failures=0)
            else:
                kept.append(line)
        return "".join(kept)

    def discover(self, run_id, head="", attempt=None, seed_pr=None):
        run = self.api(f"actions/runs/{run_id}")
        if run.get("path") != ".github/workflows/check-proof.yml" or run.get("conclusion") != "startup_failure":
            return
        if attempt is not None and int(run.get("run_attempt", 0)) != int(attempt):
            return
        prs = {p["number"] for p in run.get("pull_requests", []) if p.get("number")}
        if seed_pr is not None:
            prs = {seed_pr}
        if not prs:
            for row in (self.root / "open_all.jsonl").read_text().splitlines() if (self.root / "open_all.jsonl").exists() else []:
                p = json.loads(row)
                if p.get("head") in {head, run.get("head_sha")}:
                    prs.add(p["number"])
        if len(prs) != 1:
            raise APIError("startup PR unresolved; keep watching")
        pr = prs.pop()
        p = self.api(f"pulls/{pr}")
        associated = next((x.get("head", {}).get("sha", "") for x in run.get("pull_requests", [])
                           if x.get("number") == pr), "")
        expected = head if seed_pr is not None else associated or head or run.get("head_sha", "")
        if p.get("state") != "open" or p.get("head", {}).get("sha") != expected:
            return
        files = self.paged(f"pulls/{pr}/files")
        if len(files) != 1 or not FILE.fullmatch(files[0].get("filename", "")):
            return
        self.add(pr, expected, files[0]["filename"], run_id, run["run_attempt"], "startup", "check never started; queued for batch checker")

    def artifact(self, run_id, attempt, head):
        if quarantine_matches(quarantine_lines(self.path), run=run_id, head=head):
            raise APIError("quarantined retry requires reconciliation before artifact consumption")
        if not self.managed(run_id, head):
            return
        run = self.api(f"actions/runs/{run_id}")
        if (run.get("path") != ".github/workflows/check-proof.yml" or run.get("head_sha") != head
                or run.get("status") != "completed" or int(run["run_attempt"]) != int(attempt)):
            raise APIError("run changed before artifact read")
        started = datetime.datetime.fromisoformat(run["run_started_at"].replace("Z", "+00:00"))
        artifacts = self.paged(f"actions/runs/{run_id}/artifacts", "artifacts")
        matches = [a for a in artifacts if a.get("name") == "verdict" and not a.get("expired")
                   and datetime.datetime.fromisoformat(a["created_at"].replace("Z", "+00:00")) >= started]
        if len(matches) != 1:
            raise APIError("no unique artifact for this attempt")
        print(int(matches[0]["id"]))

    def held(self, r):
        if (self.root / "budget_low").exists():
            return True
        for name in ("merger_hold.txt",):
            try:
                if str(r["pr"]) in [re.sub(r"\D", "", l.split("#", 1)[0]) for l in (self.base / "tools" / name).read_text().splitlines()]:
                    return True
            except FileNotFoundError:
                pass
        if (self.root / "flaghold" / f"{r['pr']}.{r['head']}").exists():
            return True
        return any((self.root / "done" / f"{name}.{r['pr']}.{r['head']}").exists() for name in ("landhold",))

    def guard(self, r):
        try:
            return self._guard(r)
        except APIError as error:
            r["note"] = str(error)
            if re.search(r"HTTP (?:401|403)", str(error)) and not re.search(r"rate.limit", str(error), re.I):
                r["status"] = "human"
                return False
            raise

    def read_for(self, r, endpoint):
        try:
            return self.api(endpoint)
        except APIError as error:
            if re.search(r"HTTP (?:401|403)", str(error)) and not re.search(r"rate.limit", str(error), re.I):
                r.update(status="human", note=str(error))
                return None
            raise

    def _guard(self, r):
        if r.get("needs_reconciliation"):
            return False
        if (self.root / "done" / f"pr.{r['pr']}.{r['head']}").exists():
            r["status"] = "settled"
            return False
        r["held"] = self.held(r)
        if r["held"]:
            return False
        pr = self.api(f"pulls/{r['pr']}")
        if pr.get("state") != "open" or pr.get("head", {}).get("sha") != r["head"] or pr.get("base", {}).get("ref") != "main":
            r["status"] = "stale"
            return False
        files = self.paged(f"pulls/{r['pr']}/files")
        if len(files) != 1 or files[0].get("filename") != r["file"]:
            r["status"] = "stale"
            return False
        runs = self.paged(f"actions/workflows/check-proof.yml/runs?head_sha={r['head']}", "workflow_runs")
        for run in runs:
            same_head = run.get("head_sha") == r["head"] or any(
                p.get("number") == r["pr"] and p.get("head", {}).get("sha") == r["head"]
                for p in run.get("pull_requests", []))
            if not same_head or run.get("conclusion") == "cancelled":
                continue
            if r.get("kind") == "batch" and str(run["id"]) == r["run"] and (
                    run.get("status", "completed") != "completed" or
                    (int(run.get("run_attempt", 0)) > r["observed"] and run.get("conclusion") != "startup_failure")):
                r.update(status="superseded", note="the original check was started separately; wait for its result")
                return False
            if str(run["id"]) != r["run"] and (int(run["id"]) > int(r["run"]) or
                    run.get("status") in {"queued", "in_progress", "pending", "waiting", "requested"}):
                r.update(status="superseded", note="another check exists; no duplicate execution")
                return False
        return True

    def read_failed(self, r, error):
        failures = r.get("read_failures", 0) + 1
        r.update(read_failures=failures, poll_after=self.now + min(3600, POLL * 4 ** min(failures - 1, 2)),
                 note=str(error))
        if re.search(r"HTTP (?:401|403)", str(error)) and not re.search(r"rate.limit", str(error), re.I):
            r["status"] = "human"

    def seed(self):
        # Optional whitespace-separated PR HEAD RUN rows; absent means no seeds.
        path = self.base / ".github/merger-retry-seed"
        try:
            lines = path.read_bytes().splitlines()
        except FileNotFoundError:
            return
        for number, line in enumerate(lines, 1):
            raw = line.split(b"#", 1)[0].strip()
            if not raw:
                continue
            try:
                pr, head, run = raw.decode().split()
                assert re.fullmatch(r"[1-9][0-9]*", pr) and HEAD.fullmatch(head)
                assert re.fullmatch(r"[1-9][0-9]*", run)
            except (ValueError, AssertionError):
                warn_bad_line(path, number, line)
                continue
            if any(r.get("pr") == int(pr) and r["head"] == head for r in self.rows.values()):
                continue
            key = f"discover:{run}.1"
            self.rows.setdefault(key, dict(key=key, discovery=True, seed_pr=int(pr), run=run, head=head,
                                          observed=1, status="discovery", due=self.now, failures=0))

    def prepare(self):
        for r in self.rows.values():
            if "save_failed_at" in r and self.now - r["save_failed_at"] >= SAVE_FAILURE_TTL:
                self.saved(r)
        for r in [r for r in self.rows.values() if r.get("discovery") and r["status"] == "discovery"
                  and max(r["due"], r.get("poll_after", 0)) <= self.now][:4]:
            before = copy.deepcopy(r)
            try:
                self.discover(r["run"], r["head"], None if r.get("seed_pr") else r["observed"],
                              seed_pr=r.get("seed_pr"))
                r["status"] = "discovered"
            except BudgetExpired as error:
                r.clear(); r.update(before)
                r.update(poll_after=self.now + POLL, note=str(error))
                return ""
            except APIError as error:
                self.read_failed(r, error)
        # Drain validated, durable intents while their lease is still live;
        # otherwise a busy queue can rotate them until every lease expires.
        for r in sorted(self.rows.values(), key=lambda r: (
                not (r.get("intent") and r.get("checkpointed") and "validated_at" in r
                     and 0 <= self.now - r["validated_at"] <= PREPARED_TTL),
                r.get("selected_at", 0), r["key"])):
            if r.get("discovery"):
                continue
            if (self.root / "done" / f"pr.{r['pr']}.{r['head']}").exists():
                r["status"] = "settled"
            if (r.get("needs_reconciliation") or r["status"] in TERMINAL - {"exhausted"}
                    or self.now < r.get("poll_after", 0)):
                continue
            if time.monotonic() >= self.deadline:
                break
            r["selected_at"] = self.now
            before = copy.deepcopy(r)
            try:
                key = self.prepare_row(r)
                r["read_failures"] = 0
                if key:
                    return key
            except BudgetExpired as error:
                r.clear(); r.update(before)
                r.update(poll_after=self.now + POLL, note=str(error))
                break
            except APIError as error:
                self.read_failed(r, error)
        return ""

    def prepare_row(self, r):
        if r.get("intent"):
            # Until a checkpoint succeeds, no submission is authorized. Even
            # if recording a save failure itself lost a ledger-lock race, a
            # failed save must never consume the validation-resume budget.
            if r.get("checkpointed") and not r.get("checkpoint_pending"):
                if r.get("resumes", 0) >= MAX_RESUMES:
                    self.clear_intent(r)
                    r.update(status="human", needs_reconciliation=True,
                             note="retry preparation repeatedly deferred; reconcile before retrying")
                    return
                r["resumes"] = r.get("resumes", 0) + 1
            if r["intent"] == "comment" and not (self.base / ".github/merger-retry-comment").is_file():
                self.unposted(r)
                return
            return r["key"]
        if r["status"] == "exhausted":
            if (self.base / ".github/merger-retry-comment").is_file() and not r.get("comment"):
                r["poll_after"] = self.now + POLL
                if self.guard(r):
                    r.update(intent="comment", pending_at=self.now, comment="pending")
                    return r["key"]
            return
        if self.now < r["due"]:
            return
        r["poll_after"] = self.now + POLL
        if r["status"] == "batch_wait":
            rate = self.base / ".github/batch-check-round"
            value = re.match(r"\s*(\d+)", rate.read_text()) if rate.exists() else None
            if value is None or int(value[1]) == 0:
                r["note"] = "batch checker off; exact revision remains queued"
                return
            self.guard(r)
            return
        # Pending requests only need their run (and execution evidence). Full PR,
        # file and competing-workflow guards run before each new submission.
        if r["status"] not in {"pending", "result_wait"} and not self.guard(r):
            return
        run = self.read_for(r, f"actions/runs/{r['run']}")
        if run is None:
            return
        att = int(run["run_attempt"])
        if att > r["observed"]:
            r.update(status="result_wait")
            r.setdefault("pending_at", self.now)
            if att > r["attempts"] and run.get("conclusion") != "startup_failure":
                jobs = self.read_for(r, f"actions/runs/{r['run']}/attempts/{att}/jobs?per_page=100")
                if jobs is None:
                    return
                if any(j.get("started_at") for j in jobs.get("jobs", [])):
                    r["attempts"] = max(r["attempts"], att)
            if run.get("status") == "completed":
                r["watch_ready"] = att
                if r.get("awaiting_result") != att:
                    # First observed completion is a conservative delivery
                    # deadline; queue/run time must not consume this grace.
                    r.update(awaiting_result=att, completed_at=self.now)
                if self.now - r["completed_at"] >= 1200:
                    r.update(status="human", note="completed retry has no matched result; inspect its artifact")
            return
        if r["status"] in {"pending", "result_wait"}:
            if self.now - r.get("pending_at", self.now) >= 1200:
                r.update(status="human", note="ambiguous request/result: inspect run before any resend")
            return
        if (att != r["observed"] or run.get("status") != "completed"
                or run.get("conclusion") not in {"failure", "timed_out"}
                or run.get("path") != ".github/workflows/check-proof.yml"):
            return
        if r["attempts"] >= 3:
            r["status"] = "exhausted"
            return
        gate = Path(os.environ.get("OMA_RERUN_GATE", "/tmp/oma-rerun-gate"))
        try:
            last = int(gate.read_text())
        except (FileNotFoundError, ValueError):
            last = 0
        if self.now - last < int(os.environ.get("OMA_RERUN_EVERY", "45")):
            r["due"] = r["poll_after"] = last + int(os.environ.get("OMA_RERUN_EVERY", "45"))
            return
        r.update(status="pending", intent="rerun", pending_at=self.now)
        return r["key"]

    @staticmethod
    def saved(r):
        # Save failures are local infrastructure trouble, never an ambiguous
        # POST. They must not spend the validation-resume/reconciliation budget.
        r.pop("checkpoint_pending", None)
        if r.pop("save_failed_at", None) is not None:
            r.pop("save_failures", None)
            r.pop("resumes", None)

    def save_failed(self, r):
        if r.get("intent"):
            r.pop("checkpointed", None)
            r.pop("checkpoint_pending", None)
            r.update(save_failures=r.get("save_failures", 0) + 1, save_failed_at=self.now)
            r.pop("resumes", None)

    @staticmethod
    def clear_intent(r):
        intent = r.pop("intent", None)
        for name in ("checkpointed", "checkpoint_pending", "validated_at", "comment_body", "resumes", "save_failed_at", "save_failures"):
            r.pop(name, None)
        return intent

    @staticmethod
    def clear_verdict_wait(r):
        r.pop("verdict_waiting", None)
        since = r.pop("verdict_wait_since", None)
        if since is not None:
            # Clearing a wait must not forget an earlier release to batch. This
            # watermark retains prior ownership/receipts, never new admission.
            r.setdefault("batch_released_since", since)

    def unposted(self, r, *, verdict_wait=False):
        intent = self.clear_intent(r)
        if not verdict_wait:
            self.clear_verdict_wait(r)
        r.pop("pending_at", None)
        if intent == "comment":
            r.pop("comment", None)
        elif r["status"] == "pending":
            r["status"] = "waiting"
        r["poll_after"] = max(r.get("poll_after", 0), self.now + POLL)

    def claim(self, r):
        # Persist the one-shot claim only after network guards, then release the
        # lock before POST. A concurrent result or settlement invalidates it.
        if (r.get("needs_reconciliation")
                or self.held(r) or (self.root / "done" / f"pr.{r['pr']}.{r['head']}").exists()):
            self.unposted(r)
            return False
        if self.local_verdict_blocked(r):
            self.unposted(r, verdict_wait=True)
            r["poll_after"] = min(r["poll_after"], r["verdict_wait_since"] + VERDICT_WAIT_TTL)
            return False
        if self.deadline - time.monotonic() < POST_MIN_BUDGET:
            r["poll_after"] = self.now + 60
            return False
        if r.get("intent"):
            try:
                self.published_intent(r)
                owner = self.batch_owner(r)
            except APIError as error:
                # Ownership is still unknown. Retain cached validation without
                # spending the resume budget. The published exclusion remains
                # in force until ownership is known or the intent is cancelled.
                r.pop("resumes", None)
                r.update(poll_after=self.now + 60, note=str(error))
                return False
            if owner is not None:
                run, at = owner
                self.unposted(r)
                r.update(status="batch_wait", kind="batch", queued_at=min(r.get("queued_at", at), at),
                         note=f"batch run {run} owns the head before retry submission")
                return False
        if self.deadline - time.monotonic() < POST_MIN_BUDGET:
            r["poll_after"] = self.now + 60
            return False  # completed validation is saved for the next tick
        self.clear_intent(r)
        return r["key"] in self.commit()

    def published_intent(self, r):
        """Require the same exclusion that a new batch census will read."""
        data = self.api("contents/merger-retry.jsonl?ref=merger-state")
        try:
            if data["encoding"] != "base64":
                raise ValueError("missing checkpoint content")
            rows = [json.loads(line) for line in base64.b64decode(data["content"]).splitlines()]
            for row in rows:
                valid_row(row)
            matches = [row for row in rows if row["key"] == r["key"]]
            published = matches[0] if len(matches) == 1 else {}
            if (not published.get("checkpointed") or published.get("needs_reconciliation")
                    or verdict_released(published) or any(published.get(name) != r.get(name)
                    for name in ("intent", "pending_at", "status", "run", "observed", "attempts"))):
                raise ValueError("retry exclusion is not published")
        except (ValueError, KeyError, TypeError, AssertionError) as error:
            # A lost/overwritten save must be published again, even when this
            # local runner remembers a previous successful checkpoint.
            r["checkpoint_pending"] = True
            raise APIError("retry exclusion is not published; checkpoint again") from error

    def batch_owner(self, r):
        """Reconcile the head against the latest census and pending batch runs.

        The dispatcher has no local census. Read the owning workflow and its
        artifact afresh, including when pre-POST validation was cached. A live
        census without an artifact can still select this released head, so hand
        it to batch reconciliation rather than race that selection with a POST.
        """
        since = r.get("batch_released_since", r.get("verdict_wait_since", r.get("queued_at", self.now)))
        # The newest census is cumulative. Do not paginate the entire workflow
        # history before inspecting it; that would exhaust the dispatch budget.
        runs = self.api("actions/workflows/batch-check.yml/runs?branch=main&per_page=100")["workflow_runs"]
        census_seen = False
        for run in runs:
            if (run.get("path") != ".github/workflows/batch-check.yml" or run.get("head_branch") != "main"
                    or run.get("event") not in {"schedule", "workflow_dispatch", "push"}):
                continue
            rid = str(run["id"])
            pending = run.get("status") != "completed"
            if census_seen and not pending:
                continue
            artifacts = self.paged(f"actions/runs/{rid}/artifacts", "artifacts")
            censuses = [a for a in artifacts if a.get("name") == "bcensus" and not a.get("expired")]
            if not censuses:
                if pending:
                    return rid, since
                continue
            archive = self.api(f"actions/artifacts/{max(censuses, key=lambda a: int(a['id']))['id']}/zip", raw=True)
            try:
                with zipfile.ZipFile(io.BytesIO(archive)) as z:
                    tried = {}
                    for line in z.read("tried.tsv").decode().splitlines():
                        pr, head, _, at = line.split()
                        tried[pr, head] = int(at)
                    reservations = [json.loads(line) for line in z.read("retry-batches.jsonl").splitlines()] if (
                        "retry-batches.jsonl" in z.namelist()) else []
                    round_rows = z.read("round.tsv").decode().splitlines() if "round.tsv" in z.namelist() else []
                at = tried.get((str(r["pr"]), r["head"]), 0)
                for reservation in reservations:
                    if (reservation["key"] == r["key"] and reservation["attempt"] == r["attempts"] + 1
                            and reservation["at"] >= r.get("queued_at", since)):
                        return str(reservation["run"]), reservation["at"]
                # tried.tsv is cumulative, including selections in older rounds.
                # A preparation-only entry may conservatively hand off as well;
                # the existing census reconciliation releases it without a try.
                if at >= since:
                    return rid, at
                if pending:
                    for line in round_rows:
                        _, pr, head, _, file, *_ = line.split()
                        if (pr, head, file) == (str(r["pr"]), r["head"], r["file"]):
                            return rid, at or since
            except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile) as error:
                raise APIError("unreadable batch ownership census") from error
            # The newest census carries prior reservations, but an older live
            # run may still be selecting from a pre-exclusion checkpoint.
            census_seen = True
        if not census_seen and len(runs) == 100:
            raise APIError("no recent batch census; ownership reconciliation deferred")
        return None

    def local_verdict_blocked(self, r):
        # Never renew this head's grace on another receipt, retry or restart.
        # Expiry bypasses the scan too, so a broken/slow local file cannot hold
        # submissions forever. All other pre-POST guards still apply.
        since = r.get("verdict_wait_since")
        if since is not None and self.now >= since + VERDICT_WAIT_TTL:
            r.pop("verdict_waiting", None)
            print(f"merger retry: local verdict hold expired for #{r['pr']} {r['head']}; "
                  "continuing after 30 minutes", file=sys.stderr)
            return False
        try:
            pending = self.local_verdict_pending(r)
        except APIError as error:
            # No POST was attempted. Use the same bounded wait, without an
            # ambiguous intent or validation-resume budget blocking batch rounds.
            print(f"merger retry: local verdict scan deferred ({error})", file=sys.stderr)
            pending = True
        if pending:
            r.setdefault("verdict_wait_since", self.now)
            r["verdict_waiting"] = True
        else:
            r.pop("verdict_waiting", None)
        return pending

    def local_verdict_pending(self, r):
        """Read the pollers' local output just before claiming either POST.

        batch_verdicts.sh and merger_hz1.py publish the same batch files/rows.
        A run's done marker is provisional while a review or publisher turn
        exists; only a consumed receipt can be ignored. No GitHub reads here.
        """
        pr, head = r["pr"], r["head"]
        prefix = f"b{pr}-{head[:12]}"
        reviews = Path(os.environ.get("ORDER_ROWS", self.root / "review-rows"))

        def unprocessed(vid):
            return (not (self.root / "done" / f"{vid}.3").exists()
                    or (reviews / f"{vid}.3").exists()
                    or (self.root / "writer-turns" / f"{vid}.3").exists())

        def lines(path):
            try:
                with path.open() as f:
                    for line in f:
                        if time.monotonic() >= self.deadline:
                            raise BudgetExpired("retry local verdict scan timed out")
                        yield line
            except FileNotFoundError:
                return  # atomic moves between spool, queue and review are normal
            except (OSError, UnicodeError) as error:
                raise APIError("unreadable local verdict state") from error

        def json_rows(path):
            for line in lines(path):
                try:
                    value = json.loads(line)
                except ValueError:
                    continue  # an append-only result can still be in flight
                if isinstance(value, dict):
                    yield value

        def identity(v):
            return v.get("pr") == pr and v.get("head") == head

        # Saved reviews cover in-flight workers and publisher waits, even when
        # the dispatcher has already removed their rows from queue.tsv.
        paths = [self.root / "queue.tsv", self.root / "restored-queue.tsv"]
        paths += list((self.root / "spool").glob("*c.*"))
        paths += list(reviews.glob(f"{prefix}*.3"))
        for path in paths:
            for line in lines(path):
                fields = line.rstrip("\n").split("\t")
                if (len(fields) == 8 and fields[1] == head and fields[2] == "3"
                        and fields[6:] == [f"batch #{pr}", "batch"]
                        and re.fullmatch(re.escape(prefix) + r"(?:-r[0-9]+)?", fields[0])
                        and unprocessed(fields[0])):
                    return True

        # order.json carries a full head; the directory name alone is only a
        # 12-character prefix. It is published before the queue row is emitted.
        for path in (self.root / "batch").glob(f"{prefix}*/order.json"):
            for v in json_rows(path):
                batch = v.get("batch")
                if (isinstance(batch, dict) and identity(batch) and batch.get("id") == path.parent.name
                        and unprocessed(path.parent.name)):
                    return True

        # Mirror batch_verdicts.sh's current-artifact eligibility before
        # hydration (pinned against the real producer in test_merger_retry.py).
        # START/FLOOR come from the same dispatcher window as that poller.
        floor, start = int(os.environ.get("FLOOR", "0")), int(os.environ.get("START", "0"))
        heads, merges = {}, {}
        for line in lines(self.root / "batchv/refs.txt"):
            m = re.fullmatch(r"([0-9a-f]{40})\trefs/pull/(\d+)/(head|merge)", line.strip())
            if m:
                (heads if m[3] == "head" else merges)[int(m[2])] = m[1]
        current_paths = list((self.root / "batchv").glob("cur.bv-*"))
        if enabled(self.base):
            current_paths.append(self.root / "batchv/cur.bcensus")
        for current in current_paths:
            for line in lines(current):
                fields = line.strip().split("\t", 1)
                if (len(fields) != 2 or not re.fullmatch(r"[1-9][0-9]*", fields[0])
                        or not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+/actions/runs/\d+", fields[1])):
                    continue
                for v in json_rows(self.root / "batchv/art" / f"{fields[0]}.jsonl"):
                    try:
                        p, h, t = int(v["pr"]), str(v["head"]), int(v["t"])
                        datetime.datetime.fromtimestamp(t, datetime.timezone.utc)
                    except (KeyError, TypeError, ValueError, OverflowError, OSError):
                        continue
                    if p != pr or h != head or v.get("verdict") not in ("accepted", "rejected", "fault"):
                        continue
                    payload = v.get("retry")
                    replay = (isinstance(payload, dict)
                              and matching_batch_result(self.rows.get(payload.get("parent")), v))
                    if t < floor and not replay:
                        continue
                    if heads and (heads.get(p) != h or (p not in merges and t < start)):
                        continue
                    vid = prefix + (f"-r{t}" if v.get("rechecked") is True else "")
                    if unprocessed(vid) or replay:
                        return True

        # hz1 writes this before batch_row(). Recorded-only accepts (audit
        # stop or missing run/repo) never get a done marker. Legacy results
        # without emit are covered only by their actual batch files/queue rows.
        for v in json_rows(self.root / "hz1/results.jsonl"):
            if (identity(v) and v.get("mode") == "hz1" and v.get("hz1") == "accepted"
                    and v.get("emit") is True
                    and type(v.get("t")) is int and unprocessed(f"{prefix}-r{v['t']}")):
                return True
        return False

    def submit(self, key):
        r = self.rows.get(key)
        if not r or not r.get("intent"):
            return
        try:
            if r["intent"] == "comment" and not (self.base / ".github/merger-retry-comment").is_file():
                self.unposted(r)
                return
            # Cache the expensive PR/file/listing guards, but recheck execution
            # state for reruns: another actor may have rerun since validation.
            validated = "validated_at" in r and 0 <= self.now - r["validated_at"] <= PREPARED_TTL
            if not validated:
                if not self.guard(r):
                    self.unposted(r)
                    return
                if r["intent"] == "comment":
                    marker = f"<!-- merger-retry:{key} -->"
                    if any(marker in x.get("body", "") for x in self.paged(f"issues/{r['pr']}/comments")):
                        r["comment"] = "sent"
                        self.clear_intent(r)
                        return
                    links = " ".join(f"[Run {rid}](https://github.com/{os.environ['REPO']}/actions/runs/{rid})" for rid in r["links"])
                    r["comment_body"] = (f"{marker}\nChecking infrastructure failed after {r['attempts']} runs for `{r['head']}` / `{r['file']}`. "
                                         f"This is not a rejection; the PR remains unjudged. A maintainer must inspect the runs and repair the checker before retrying. {links}")
            if r["intent"] == "rerun":
                run = self.read_for(r, f"actions/runs/{r['run']}")
                if run is None:
                    self.unposted(r)
                    return
                try:
                    attempt = int(run["run_attempt"])
                except (KeyError, TypeError, ValueError) as error:
                    raise APIError("unreadable retry run state") from error
                if (attempt != r["observed"] or run.get("status") != "completed"
                        or run.get("conclusion") not in {"failure", "timed_out"}
                        or run.get("path") != ".github/workflows/check-proof.yml"):
                    self.unposted(r)
                    return
            if not validated:
                r["validated_at"] = self.now
            if r["intent"] == "comment":
                body = r["comment_body"]
                if not self.claim(r):
                    return
                try:
                    self.api(f"issues/{r['pr']}/comments", "POST", body)
                    r["comment"] = "sent"
                except BudgetExpired:
                    r.pop("comment", None)
                    r["poll_after"] = self.now + 60
                except APIError:
                    r["comment"] = "uncertain"
                return
        except APIError as error:
            if isinstance(error, BudgetExpired):
                r["poll_after"] = self.now + 60
            else:
                self.unposted(r)
                self.read_failed(r, error)
            return
        gate = Path(os.environ.get("OMA_RERUN_GATE", "/tmp/oma-rerun-gate"))
        with Path(str(gate) + ".lock").open("a") as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                self.unposted(r)
                r["poll_after"] = self.now + 60
                return
            try:
                last = int(gate.read_text())
            except (FileNotFoundError, ValueError):
                last = 0
            gap = int(os.environ.get("OMA_RERUN_EVERY", "45"))
            if self.now - last < gap:
                self.unposted(r)
                r["due"] = r["poll_after"] = last + gap
                return
            if not self.claim(r):
                return
            atomic(gate, str(self.now))
        try:
            self.api(f"actions/runs/{r['run']}/rerun", "POST")
        except BudgetExpired:
            # No subprocess was started, so this is safe to retry.
            r.update(status="waiting", poll_after=self.now + 60)
            r.pop("pending_at", None)
        except APIError as error:
            r["failures"] += 1
            r["note"] = str(error)
            if re.search(r"HTTP (?:401|403|404|422)", str(error)):
                r["status"] = "human"
            elif "HTTP 429" in str(error) and r["failures"] < 3:
                r.update(status="waiting", due=self.now + 300)
            elif r["failures"] >= 3:
                r["status"] = "human"
            # timeout / 5xx: retain pending until GitHub shows the new attempt

    def watch(self):
        for r in self.rows.values():
            waiting = r["status"] == "result_wait" or (r["status"] == "human" and r.get("awaiting_result"))
            if waiting and r.get("watch_ready") and self.now >= r.get("watch_after", 0):
                print(r["run"])
                r["watch_after"] = self.now + POLL
                r.pop("watch_ready", None)


def reservation_rows(out):
    path = Path(out) / "retry-batches.jsonl"
    return {r["key"]: r for r in map(json.loads, path.read_text().splitlines())} if path.exists() else {}


def verdict_released(r):
    return (not (r.get("intent") and r.get("checkpointed"))
            and r.get("verdict_waiting") and (r["status"] == "waiting" or (
        r["status"] == "pending" and r.get("intent") == "rerun")))


def batch_eligible(r):
    return r.get("status") == "batch_wait" or verdict_released(r)


def batch_outstanding(r):
    # A cleared guard revokes new admission, not ownership of a batch already
    # selected. Keep its reservation/receipt through unposted and cold restore.
    return batch_eligible(r) or ("batch_released_since" in r
                                and r.get("status") in {"waiting", "pending", "result_wait"})


def matching_batch_result(r, verdict):
    if not isinstance(verdict, dict):
        return False
    payload = verdict.get("retry") or {}
    return (r is not None and not r.get("needs_reconciliation")
            and batch_outstanding(r) and isinstance(payload, dict)
            and payload.get("parent") == r["key"] and verdict.get("pr") == r["pr"]
            and verdict.get("head") == r["head"] and payload.get("attempt") == r["attempts"] + 1
            and re.fullmatch(r"[1-9][0-9]*", str(payload.get("run", ""))) is not None)


def newer_batch_verdict(candidate, kept):
    """Execution order wins for the same retry target; otherwise use check time."""
    new_retry, old_retry = candidate.get("retry") or {}, kept.get("retry") or {}
    if (isinstance(new_retry, dict) and isinstance(old_retry, dict)
            and new_retry.get("parent") and new_retry.get("parent") == old_retry.get("parent")):
        new_attempt, old_attempt = int(new_retry.get("attempt", 0)), int(old_retry.get("attempt", 0))
        if new_attempt != old_attempt:
            return new_attempt > old_attempt
    return (int(candidate.get("t", 0)) > int(kept.get("t", 0)) or
            (int(candidate.get("t", 0)) == int(kept.get("t", 0))
             and kept.get("checker") == "remote" and candidate.get("checker") != "remote"))


def reserve_batch(out, base, selected, jobs, now, run):
    """`jobs`: how many they are, taken in turn, or the job of each of `selected` (a round with one to check alone)."""
    if not enabled(base):
        return
    ledger = read_rows(Path(out) / "merger-retry.jsonl")
    reservations = reservation_rows(out)
    for index, (pr, head, _, file) in enumerate(selected):
        key = target(int(pr), head, file)
        r = ledger.get(key)
        if r and not r.get("needs_reconciliation") and batch_eligible(r):
            reservations[key] = dict(key=key, run=run, shard=jobs[index] if isinstance(jobs, list) else index % jobs, at=now,
                                     attempt=r["attempts"] + 1)
    atomic(Path(out) / "retry-batches.jsonl", encoded(reservations))


def reconcile_batches(q, out, previous):
    """Census-only network reads. A selection or a job start is not a PR result.

    Carry reservations only while their owning run/shard may still answer, or
    while a recovered result awaits merger ingestion. Keep that result in the
    reservation ledger and republish it until the merger checkpoint acknowledges
    the attempt or settles the target. Dropped/preparation-only entries in
    tried.tsv never own a reservation.
    """
    out, previous = Path(out), Path(previous)
    ledger = read_rows(out / "merger-retry.jsonl")
    reservations = reservation_rows(previous)
    source = previous / "retry-source-run"
    owner = source.read_text().strip() if source.exists() else ""
    tried = {}
    tried_path = out / "tried.tsv"
    for line in tried_path.read_text().splitlines() if tried_path.exists() else []:
        p, h, _, at = line.split()
        tried[p, h] = int(at)
    prior_round = previous / "round.tsv"
    if prior_round.exists():
        for line in prior_round.read_text().splitlines():
            shard, pr, head, _, file = line.split()[:5]     # (then "alone", for one to check alone)
            key = target(int(pr), head, file)
            r = ledger.get(key)
            at = tried.get((pr, head), 0)
            if r and batch_outstanding(r) and at >= r.get("queued_at", q.now + 1):
                reservations.setdefault(key, dict(key=key, run=owner, shard=int(shard), at=at,
                                                 attempt=r["attempts"] + 1))
    elif not (previous / "retry-batches.jsonl").exists():
        # Migration from a legacy census with only tried.tsv: bounded grace.
        for key, r in ledger.items():
            at = tried.get((str(r.get("pr")), r.get("head")), 0)
            if batch_outstanding(r) and at >= r.get("queued_at", q.now + 1):
                reservations[key] = dict(key=key, run=owner, shard=None, at=at, attempt=r["attempts"] + 1)
    receipts = {}
    verdicts = out / "verdicts.jsonl"
    published = [json.loads(line) for line in verdicts.read_text().splitlines()] if verdicts.exists() else []
    # The reservation ledger carries the whole immutable result, not just a
    # boolean. Also recover receipts that the ordinary three-hour merge expired
    # on this very census. Neither path changes the result's timestamp/identity.
    recovered = []
    for reservation in reservations.values():
        v = reservation.get("receipt")
        if (isinstance(v, dict) and isinstance(v.get("retry"), dict)
                and v["retry"].get("parent") == reservation["key"]
                and v["retry"].get("attempt") == reservation["attempt"]
                and str(v["retry"].get("run")) == str(reservation["run"])):
            recovered.append(v)
    raw = out / "tmp/verdicts.jsonl"
    if raw.exists():
        for line in raw.read_text().splitlines():
            try:
                recovered.append(json.loads(line))
            except ValueError:
                continue
    for v in [*recovered, *published]:
        if not isinstance(v, dict) or not isinstance(v.get("retry"), dict):
            continue
        payload = v["retry"]
        r = ledger.get(payload.get("parent"))
        if matching_batch_result(r, v):
            key = r["key"]
            if key not in receipts or newer_batch_verdict(v, receipts[key]):
                receipts[key] = v
    for key, v in receipts.items():
        payload = v["retry"]
        reservations[key] = dict(key=key, run=payload["run"], at=q.now,
                                 attempt=payload["attempt"], result=True, receipt=v)
    kept, runs, jobs, errors = {}, {}, {}, {}
    for key, reservation in reservations.items():
        r = ledger.get(key)
        if (not r or not batch_outstanding(r) or reservation["attempt"] != r["attempts"] + 1
                or reservation["at"] < r.get("queued_at", q.now + 1)):
            continue
        if key in receipts:
            kept[key] = reservation
            continue
        if reservation.get("result"):
            # Migrate old boolean-only reservations without pinning a lost
            # receipt forever, even if a cached poll deadline is far ahead.
            if q.now - reservation["at"] < BATCH_LEASE:
                kept[key] = reservation
            continue
        rid = str(reservation["run"])
        if not re.fullmatch(r"[1-9][0-9]*", rid):
            if q.now - reservation["at"] < BATCH_LEASE:
                kept[key] = reservation
            continue
        if q.now < reservation.get("poll_after", 0):
            kept[key] = reservation
            continue
        try:
            if rid in errors:
                raise errors[rid]
            if rid not in runs:
                runs[rid] = q.api(f"actions/runs/{rid}")
            if runs[rid].get("status") == "completed":
                continue
            shard = reservation.get("shard")
            if shard is not None:
                if rid not in jobs:
                    jobs[rid] = q.paged(f"actions/runs/{rid}/jobs", "jobs")
                if any(j.get("name") == f"check ({shard})" and j.get("status") == "completed"
                       for j in jobs[rid]):
                    continue
            reservation.update(poll_after=q.now + POLL, read_failures=0)
        except APIError as error:
            errors[rid] = error
            q.read_failed(reservation, error)
        kept[key] = reservation
    atomic(out / "retry-batches.jsonl", encoded(kept))
    if receipts:
        replayed = {(v["pr"], v["head"]): v for v in receipts.values()}
        published = [v for v in published if (v.get("pr"), v.get("head")) not in replayed]
        published.extend(replayed.values())
        atomic(verdicts, "".join(json.dumps(v, ensure_ascii=False) + "\n" for v in published))


def batch_candidates(out, base, now, candidates=()):
    """Exact-head priorities plus managed heads to exclude from the normal backlog.
    Live owners and unconsumed results reserve a head; tried.tsv alone does not.
    """
    if not enabled(base):
        return {}, set()
    rows = read_rows(Path(out) / "merger-retry.jsonl")
    reservations = reservation_rows(out)
    reconciled = (Path(out) / "retry-batches.jsonl").exists()
    tried = {}
    tried_path = Path(out) / "tried.tsv"
    for l in tried_path.read_text().splitlines() if tried_path.exists() else []:
        p, h, _, t = l.split()
        tried[p, h] = int(t)
    quarantine = quarantine_lines(Path(out) / "merger-retry.jsonl")
    first, blocked = {}, {key for key in candidates
                          if quarantine_matches(quarantine, pr=int(key[0]), head=key[1])}
    for r in rows.values():
        if r.get("discovery"):
            continue
        key = str(r["pr"]), r["head"]
        hold_file = Path(base) / "tools/merger_hold.txt"
        held = hold_file.exists() and key[0] in [re.sub(r"\D", "", l.split("#", 1)[0]) for l in hold_file.read_text().splitlines()]
        reservation = reservations.get(r["key"])
        reserved = (reservation is not None and reservation["attempt"] == r["attempts"] + 1
                    and reservation["at"] >= r.get("queued_at", now + 1))
        if (verdict_released(r)
                and not r.get("needs_reconciliation") and not r.get("held") and not held and r["attempts"] < 3):
            # This guard cancelled the POST. A new checkpointed intent must
            # fence selection before the dispatcher checks existing ownership.
            if reserved:
                blocked.add(key)  # the selected batch owns this execution budget
            continue
        if (r.get("intent") == "rerun" and not r.get("checkpointed") and r["status"] == "pending"
                and not r.get("needs_reconciliation") and not r.get("held") and not held and r["attempts"] < 3):
            # No durable authorization to POST exists yet. A failed/unfinished
            # save must not reserve the head away from an ordinary batch round.
            continue
        if r.get("needs_reconciliation") or r.get("status") != "batch_wait":
            blocked.add(key)
            continue
        if reserved and reservation.get("result"):
            receipt = reservation.get("receipt") or {}
            reserved = ((matching_batch_result(r, receipt)
                         and str(receipt["retry"]["run"]) == str(reservation["run"]))
                        or now - reservation["at"] < BATCH_LEASE)
        if not reconciled:
            reserved = tried.get(key, 0) >= r.get("queued_at", now + 1) and now - tried[key] < BATCH_LEASE
        if (not r.get("held") and not held and r["attempts"] < 3
                and now >= r["due"] and not reserved):
            first[key] = -len(rows) + len(first)
        else:
            blocked.add(key)
    return first, blocked


def batch_row(out, pr, head):
    path = Path(out) / "merger-retry.jsonl"
    rows = read_rows(path)
    if quarantine_matches(quarantine_lines(path), pr=int(pr), head=head):
        raise APIError("quarantined retry requires reconciliation")
    for r in rows.values():
        if r.get("pr") == int(pr) and r["head"] == head:
            return r
    return None


def main():
    root = Path(os.environ.get("OMA_RETRY_ROOT", os.environ.get("ROOT", os.environ.get("GITHUB_WORKSPACE", "."))))
    cmd, *args = sys.argv[1:]
    if cmd in {"batch-managed", "batch-result"}:
        if not enabled(os.environ.get("WS", ".")):
            return 1
        r = batch_row(Path(os.environ["BATCH_ROUND"]).parent, args[0], args[1])
        if r is None:
            return 0 if cmd == "batch-result" else 1
        if cmd == "batch-result":
            print(json.dumps(dict(parent=r["key"], attempt=r["attempts"] + 1, run=os.environ["GITHUB_RUN_ID"])))
        return 0
    if cmd == "batch-reconcile":
        if enabled(os.environ.get("WS", ".")):
            reconcile_batches(Retry(root), *args)
        return 0
    q = Retry(root)
    if not enabled(q.base):
        return 0
    if cmd == "fault":
        env = os.environ
        artifact = json.loads(Path("artifact/verdict.json").read_text())
        batch = artifact.get("retry") if env.get("VERDICT_MODE") == "batch" else None
        # Reject unrelated synthetic batch faults before even opening the ledger.
        if (env.get("VERDICT_MODE") == "batch" and not isinstance(batch, dict)) or (
                batch is None and not re.fullmatch(r"[1-9][0-9]*", env["RUN_ID"])):
            return 0
        with q.locked():
            q.add(int(env["PR"]), env["HEAD_SHA"], env["FPATH"], env["RUN_ID"], int(env.get("RUN_ATTEMPT", "1")),
                  "fault", env.get("REASON", ""), batch)
    elif cmd == "ingest":
        # The input stays intact if the ledger cannot be committed.
        with q.locked():
            kept = q.ingest(args[0])
        atomic(args[0], kept)
    elif cmd == "checkpoint-push":
        q.checkpoint_push(args[0])
    elif cmd == "checkpoint-commit":
        print(q.checkpoint_commit(args[0], args[1:]))
    elif cmd == "restore":
        if len(args) > 1:
            quarantine_lines(q.path, Path(args[1]).read_bytes().splitlines(keepends=True))
        quarantine_lines(q.path, quarantine_lines(args[0]))
        restored = read_rows(args[0])
        quarantine_lines(q.path, quarantine_lines(args[0]))
        # A checkpoint predates the local claim. Even if GitHub still shows the
        # old attempt, a POST may already be in flight: never replay its intent.
        for r in restored.values():
            intent = q.clear_intent(r)
            q.clear_verdict_wait(r)
            if intent:
                r["note"] = "restored intent requires reconciliation; request may already have been sent"
                if intent == "comment":
                    r["comment"] = "uncertain"
                else:
                    r["status"] = "pending"
        with q.locked():
            q.rows = restored
    elif cmd in {"cancel", "watch", "checkpointed", "save-failed", "saved"}:
        with q.locked():
            if cmd == "watch":
                q.watch()
            elif cmd == "saved":
                for r in q.rows.values():
                    q.saved(r)
            elif args[0] in q.rows:
                if cmd == "checkpointed":
                    if q.rows[args[0]].get("intent"):
                        r = q.rows[args[0]]
                        r.pop("verdict_waiting", None)
                        # Even an unguarded, uncheckpointed rerun was open to
                        # ordinary batch selection before this publication.
                        # Preserve the guard's deadline if the next scan still
                        # finds a verdict: publication must not renew its wait.
                        r.setdefault("batch_released_since", r.get("verdict_wait_since",
                                     r.get("queued_at", r.get("pending_at", q.now))))
                        r.update(checkpointed=True, checkpoint_pending=True)
                elif cmd == "save-failed":
                    q.save_failed(q.rows[args[0]])
                else:
                    q.unposted(q.rows[args[0]])
    else:
        q.load()
        if cmd == "snapshot":
            atomic(Path(args[0]) / QUARANTINE, b"".join(quarantine_lines(q.path)))
            atomic(Path(args[0]) / q.path.name, encoded(q.rows))
        elif cmd == "checkpoint-needed":
            r = q.rows.get(args[0], {})
            return 0 if r.get("intent") and (not r.get("checkpointed") or r.get("checkpoint_pending")) else 1
        elif cmd == "run-managed":
            if quarantine_matches(quarantine_lines(q.path), run=args[0], head=args[1]):
                raise APIError("quarantined retry requires reconciliation")
            return 0 if q.managed(*args) else 1
        elif cmd == "batch-pending":
            # A cold row has no artifact/payload yet. Its exact head and check
            # time must still belong to a pending batch execution. Consuming a
            # fault advances queued_at, so older rows need not wait for that retry.
            pr, head, checked_at = int(args[0]), args[1], int(args[2])
            return 0 if any(batch_outstanding(r) and r.get("pr") == pr
                            and r["head"] == head and r.get("queued_at", checked_at + 1) <= checked_at
                            for r in q.rows.values()) else 1
        elif cmd == "artifact":
            q.artifact(*args)
        elif cmd == "discover":
            q.discover(*args)
            q.commit()
        elif cmd == "prepare":
            q.seed()
            key = q.prepare()
            committed = q.commit()
            print(key if key in committed else "")
        elif cmd == "submit":
            q.submit(args[0])
            q.commit()
        else:
            raise ValueError(cmd)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (APIError, OSError, ValueError, KeyError, AssertionError) as error:
        print(f"merger retry deferred: {error}", file=sys.stderr)
        sys.exit(2)
