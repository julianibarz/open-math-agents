#!/usr/bin/env python3
"""Live shadow of the leanfast checking server against the official verdicts (.github/workflows/leanfast-shadow-live.yml).

The one-shot shadow on the leanfast-client branch (tests/leanfast_shadow.py) compared a fixed sample once. This one runs
on a schedule and follows live traffic: each run sends leanfast the public files the official pipeline decided since the
previous run, and adds the comparison to the leanfast-results branch (live/). It touches no lane, runs no file and never
changes a verdict: files are only sent to leanfast as data and its answers recorded.

Only public files are used (nothing from a site claim before it lands):
  accepted   .lean files under proofs/, statements/, reductions/ added or changed on main since the previous run (cursor
             = the last main commit covered). They are checked at the current main head, with their real repo paths.
  rejected   single-file proof pull requests closed unmerged since the previous run whose LAST verdict comment is the
             merger's Lean rejection ("**REJECTED**: does not compile" / "compiler reported errors", or close_rejected's
             "The merger's reason: ..."), given after the head's last commit. Informative only: main may have moved
             since, and "does not compile" also covers an out-of-memory kill.
The figure that matters for a fast-reject pre-pass is a FALSE REJECT: a file on main that leanfast rejects. Each one is
printed as a workflow warning and kept in live/summary.json.

Polite to the server (it is FIFO and shared with real site jobs):
  - before each batch GET /v1/capacity; anything queued (queued_all > 0) or no room -> stop sending for this run;
  - a 429 on submit -> stop sending for this run (no retry);
  - batches of at most BATCH (50) files and at most the server's free room, one at a time, tagged client_batch_id
    "shadow-<run>-<attempt>-<k>" (a submit whose answer was lost is sent once more with the same tag, which the server
    answers with the same batch);
  - each batch carries an `order` key far behind real traffic, so a queued real job always runs first;
  - lease_s: if this run dies, the server cancels its queued shadow jobs by itself;
  - jobs still unanswered when the run's wait budget (WAIT_S) ends are cancelled and go back to the backlog.
Nothing decided is lost silently: files not sent (server busy, 429, read failures, over MAX_FILES, cancelled jobs) stay in
the backlog in live/state.json and go first next run; an item that fails ATTEMPTS_MAX times, a file the server cannot
take (path or size outside its limits, HTTP 400) and backlog overflow are recorded in live/summary.json ("skipped").

Env: LEANFAST_URL / LEANFAST_KEY_ID / LEANFAST_SECRET (as tools/leanfast.py), MAIN_URL (git URL of the repository; main is
cloned blobless into MAIN_DIR; unset: MAIN_DIR is used as it is), STATE_DIR (holds live/ of leanfast-results; empty on the
very first run), OUT_DIR (where the new live/ files are written), GH_TOKEN + GITHUB_REPOSITORY (closed pull requests),
RUN_ID, RUN_ATTEMPT, and optional MAX_FILES (200), MAX_NEG (30), BATCH (50), WAIT_S (3300), FIRST_SINCE_H (2),
NEG_LAG_S (600).
Writes OUT_DIR/live/state.json, summary.json and rows-<UTC day>.jsonl (only this run's rows); a Markdown digest on stdout.
Never stores file contents (only path, sha256, verdicts, reasons and a log tail for disagreements); never prints the key.
"""
import calendar, hashlib, importlib.util, json, os, pathlib, secrets, subprocess, sys, time, urllib.error, urllib.parse, urllib.request

root = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("leanfast", root / "tools/leanfast.py")
lf = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(lf)

REPO = os.environ.get("GITHUB_REPOSITORY", "lefttosolve2/open-math-agents")
DIRS = ("proofs/", "statements/", "reductions/")
ORDER_BEHIND = 10 ** 12          # order keys are arrival ms * 1000: this is ~11.6 days behind any real job
LEASE_S = 600
BACKLOG_MAX = 5000
ATTEMPTS_MAX = 5
MAX_FILE_BYTES = 2 << 20         # the gateway's per-file limit
KEEP_LIST = 200
REJECT_MARK = "**REJECTED**: "
CLOSE_MARKER = "<!-- oma:close-rejected -->"
CLOSE_REASON = "The merger's reason: "
LEAN_REASONS = ("does not compile", "compiler reported errors")


class Retry(Exception):
    """A failure worth trying again next run (transport, rate limit, 5xx)."""


def env_int(k, d, lo=None):
    try:
        v = int(os.environ.get(k, "") or d)
    except ValueError:
        v = d
    return max(lo, v) if lo is not None else v


def iso(t: float) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))


def parse_iso(s: str) -> float:
    return calendar.timegm(time.strptime(s, "%Y-%m-%dT%H:%M:%SZ"))


# ---------------------------------------------------------------- pure helpers (tested in tests/test_leanfast_shadow_live.py)

def is_candidate(path: str) -> bool:
    return path.endswith(".lean") and path.startswith(DIRS) and ".." not in path.split("/")


def gateway_path_ok(p: str) -> bool:
    """The gateway's valid_path: a file name, optionally under one directory of [A-Za-z0-9_-]."""
    name = p.rsplit("/", 1)[-1]
    d = p.split("/", 1)[0] if "/" in p else None
    dir_ok = d is None or (d != "" and all(c.isascii() and (c.isalnum() or c in "_-") for c in d))
    return dir_ok and p.count("/") <= 1 and name.endswith(".lean") and len(name) > 5 \
        and all(c.isascii() and (c.isalnum() or c in "_.'-") for c in name)


def lean_rejection(body: str) -> str | None:
    """The Lean reason of one merger comment, or None: '**REJECTED**: <reason>' (tools/verdict_one.sh) or close_rejected's
    marked comment with "The merger's reason: <reason>". Only a reason that STARTS with a Lean reason counts, and not a
    non-zero exit other than 1 ('does not compile (exit 137: ...)' is a kill, not the file)."""
    body = body.lstrip()
    if body.startswith(REJECT_MARK):
        reason = body[len(REJECT_MARK):]
    elif CLOSE_MARKER in body and CLOSE_REASON in body:
        reason = body.split(CLOSE_REASON, 1)[1]
    else:
        return None
    reason = reason.strip()
    for r in LEAN_REASONS:
        if reason.startswith(r):
            rest = reason[len(r):].lstrip()
            if rest.startswith("(exit") and not rest.startswith(("(exit 1)", "(exit 1:")):
                return None
            return r
    return None


def is_verdict_comment(body: str) -> bool:
    """A comment that gives (or restates) a verdict: the last one decides."""
    b = body.lstrip()
    return b.startswith(("**REJECTED", "**ACCEPTED", "Accepted", "Not merged", "Closing: ")) or CLOSE_MARKER in b


def merge_backlog(backlog: list, new: list, limit: int = BACKLOG_MAX):
    """Backlog first (oldest first), then new items; one entry per key (the newer entry wins, keeping the older place
    and attempt count); returns (items, dropped items)."""
    pos, out = {}, []
    for it in backlog + new:
        k = it["key"]
        if k in pos:
            old = out[pos[k]]
            out[pos[k]] = {**it, "attempts": old.get("attempts", 0)}
            continue
        pos[k] = len(out)
        out.append(it)
    cut = max(0, len(out) - limit)
    return out[cut:], out[:cut]


def classify(official: str, verdict) -> str:
    v = verdict if verdict in ("accepted", "rejected") else "fault"
    return f"{official}->{v}"


def add_summary(summary: dict, rows: list, skipped: list, run: dict) -> dict:
    s = {"matrix": dict(summary.get("matrix") or {}), "false_rejects": list(summary.get("false_rejects") or []),
         "skipped": list(summary.get("skipped") or []), "skipped_total": int(summary.get("skipped_total") or 0),
         "runs": list(summary.get("runs") or []), "since": summary.get("since") or run.get("when")}
    for r in rows:
        k = classify(r["official"], r["leanfast"])
        s["matrix"][k] = s["matrix"].get(k, 0) + 1
        if k == "accepted->rejected":
            s["false_rejects"].append({k2: r.get(k2) for k2 in ("when", "path", "sha256", "oma_commit", "reason", "log")})
    s["false_rejects"] = s["false_rejects"][-KEEP_LIST:]
    s["skipped_total"] += len(skipped)
    s["skipped"] = (s["skipped"] + skipped)[-KEEP_LIST:]
    s["runs"] = (s["runs"] + [run])[-KEEP_LIST:]
    acc = sum(v for k, v in s["matrix"].items() if k.startswith("accepted->"))
    s["false_reject_rate"] = round(s["matrix"].get("accepted->rejected", 0) / acc, 5) if acc else None
    return s


def cancelled(result: dict) -> bool:
    """A job the server cancelled (lease expired, DELETE): no verdict, to be sent again, not counted."""
    return result.get("state") == "cancelled" or (not result.get("verdict") and result.get("reason") == "cancelled")


# ---------------------------------------------------------------- I/O

def git(*a):
    return subprocess.run(["git", "-C", os.environ["MAIN_DIR"], *a], check=True, capture_output=True, text=True).stdout


def git_ok(*a) -> bool:
    return subprocess.run(["git", "-C", os.environ["MAIN_DIR"], *a], capture_output=True).returncode == 0


def clone_main(state: dict, notes: list):
    """Blobless clone of main deep enough to hold the cursor: from a day before the cursor's time (at least 3 days)."""
    d, url = os.environ["MAIN_DIR"], os.environ["MAIN_URL"]
    since = time.time() - 3 * 86400
    if state.get("cursor_time"):
        since = min(since, parse_iso(state["cursor_time"]) - 86400)
    since = max(since, time.time() - 30 * 86400)
    base = ["git", "clone", "-q", "--filter=blob:none", "--no-checkout", "--single-branch", "--no-tags"]
    r = subprocess.run(base + [f"--shallow-since={int(since)}", url, d], capture_output=True, text=True)
    if r.returncode != 0:  # e.g. no commit in that window: then the newest 50 are plenty
        subprocess.run(["rm", "-rf", d], check=True)
        subprocess.run(base + ["--depth=50", url, d], check=True, capture_output=True, text=True)
        notes.append("main cloned with --depth=50")


def gh(path, raw=False):
    req = urllib.request.Request("https://api.github.com/" + path.lstrip("/"))
    req.add_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    req.add_header("Accept", "application/vnd.github.raw" if raw else "application/vnd.github+json")
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            return r.read() if raw else json.load(r)
    except urllib.error.HTTPError as e:
        if e.code in (403, 429) or e.code >= 500:
            raise Retry(f"GitHub HTTP {e.code}") from e
        raise
    except (urllib.error.URLError, TimeoutError, OSError, ValueError) as e:
        raise Retry(f"GitHub {type(e).__name__}") from e


def load(path, default):
    try:
        return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except FileNotFoundError:
        return default


def positives(state: dict, head: str, notes: list) -> tuple[list, str]:
    """Files added or changed on main since the cursor; returns (items, new cursor)."""
    cur = state.get("cursor")
    if cur and git_ok("cat-file", "-e", f"{cur}^{{commit}}") and git_ok("merge-base", "--is-ancestor", cur, head):
        base = cur
    else:
        hours = env_int("FIRST_SINCE_H", 2)
        base = git("rev-list", "-1", f"--before={hours} hours ago", head).strip() or \
            git("rev-list", "--reverse", head).split("\n", 1)[0].strip()  # history shorter than that: its oldest commit
        msg = "no cursor yet" if not cur else f"cursor {cur[:12]} not in main's history (force push or older than the clone)"
        notes.append(f"{msg}: starting {hours} h back")
        if cur:
            print(f"::warning title=leanfast shadow::{msg}; files landed in between may be missed or sent twice", file=sys.stderr)
    names = git("diff", "--name-only", "--no-renames", "--diff-filter=AM", base, head, "--", *DIRS).split()
    return [{"key": "pos:" + p, "kind": "pos", "path": p} for p in names if is_candidate(p)], head


def negatives(state: dict, notes: list, max_neg: int) -> tuple[list, str, list]:
    """Closed unmerged single-file proof PRs whose last verdict is a Lean rejection, in close order, from the watermark
    neg_since. Returns (items, new watermark, [number, closed_at] already handled at the new watermark's second)."""
    since = state.get("neg_since") or iso(time.time() - 2 * 3600)
    seen = {tuple(x) for x in state.get("neg_seen") or []}
    keep_seen = [list(x) for x in sorted(seen)]
    if max_neg <= 0:
        return [], since, keep_seen
    until = iso(min(time.time() - env_int("NEG_LAG_S", 600), parse_iso(since) + 6 * 3600))  # search indexing lags
    if until <= since:
        return [], since, keep_seen
    try:
        while True:  # shrink the window until the search returns it whole
            q = urllib.parse.quote(f"repo:{REPO} is:pr is:closed is:unmerged closed:{since}..{until}")
            first = gh(f"search/issues?q={q}&sort=created&order=asc&per_page=100&page=1")
            total = int(first.get("total_count") or 0)
            if total <= 200 or parse_iso(until) - parse_iso(since) <= 60:
                break
            until = iso(parse_iso(since) + (parse_iso(until) - parse_iso(since)) // 2)
        items = list(first.get("items") or [])
        if len(items) < min(total, 200):
            items += gh(f"search/issues?q={q}&sort=created&order=asc&per_page=100&page=2").get("items") or []
        if first.get("incomplete_results") or len(items) < min(total, 200):
            raise Retry("search results incomplete")
    except Retry as e:
        notes.append(f"closed-PR search: {e}"); return [], since, keep_seen
    items = sorted((it for it in items if it.get("number") and since <= (it.get("closed_at") or "") <= until), key=lambda it: (it["closed_at"], it["number"]))
    out, mark, at_mark, complete = [], since, {x for x in seen if x[1] == since}, True
    for it in items:
        n, closed = it["number"], it["closed_at"]
        if (n, closed) in seen:
            continue
        if len(out) >= max_neg:
            complete = False; break
        try:
            item = negative_item(n, closed)
        except Retry as e:
            notes.append(f"PR #{n}: {e}; the closed-PR scan stops here"); complete = False; break
        except (urllib.error.HTTPError, KeyError, TypeError, ValueError) as e:
            notes.append(f"PR #{n}: not usable ({type(e).__name__})"); item = None
        if item:
            out.append(item)
        if closed != mark:
            mark, at_mark = closed, set()
        at_mark.add((n, closed))
    if complete and total <= 200:
        mark, at_mark = until, {x for x in at_mark if x[1] == until}  # the whole window is done
    return out, mark, [list(x) for x in sorted(at_mark)]


def negative_item(n: int, closed_at: str) -> dict | None:
    pr = gh(f"repos/{REPO}/pulls/{n}")
    if pr.get("merged_at") or (pr.get("base") or {}).get("ref") != "main":
        return None
    fs = gh(f"repos/{REPO}/pulls/{n}/files?per_page=5")
    if len(fs) != 1 or fs[0].get("status") == "removed" or not fs[0]["filename"].startswith("proofs/") \
            or not is_candidate(fs[0]["filename"]):
        return None
    head = pr["head"]["sha"]
    pushed = gh(f"repos/{REPO}/commits/{head}")["commit"]["committer"]["date"]
    comments, page = [], 1
    while True:
        got = gh(f"repos/{REPO}/issues/{n}/comments?per_page=100&page={page}")
        comments += got
        if len(got) < 100 or page >= 5:
            break
        page += 1
    verdicts = [c for c in comments if is_verdict_comment(c.get("body") or "")]
    if not verdicts:
        return None
    last = verdicts[-1]
    reason = lean_rejection(last.get("body") or "")
    if not reason or (last.get("created_at") or "") < pushed:
        return None  # its last verdict is not a Lean rejection, or it predates the head's last commit
    return {"key": f"neg:#{n}:{closed_at}", "kind": "neg", "pr": n, "path": fs[0]["filename"], "head": head,
            "official_reason": reason}


def content_of(item: dict, head: str) -> str | None:
    """The file's text; None when it is gone for good (deleted from main since, PR head gone). Raises Retry."""
    if item["kind"] == "pos":
        if not git_ok("cat-file", "-e", f"{head}:{item['path']}"):
            return None
        r = subprocess.run(["git", "-C", os.environ["MAIN_DIR"], "show", f"{head}:{item['path']}"], capture_output=True)
        if r.returncode != 0:
            raise Retry("blob fetch failed")
        return r.stdout.decode("utf-8", errors="replace")
    try:
        b = gh(f"repos/{REPO}/contents/{urllib.parse.quote(item['path'])}?ref={item['head']}", raw=True)
    except urllib.error.HTTPError as e:
        if e.code in (404, 422):
            return None
        raise Retry(f"GitHub HTTP {e.code}") from e
    return b.decode("utf-8", errors="replace")


def nonce() -> str:
    return secrets.token_hex(6)  # a signature is good once: two identical GETs in the same second would be refused


def capacity(notes: list) -> int:
    """How many files may be sent now (0 = do not send this run)."""
    try:
        cap = lf.request("GET", f"/v1/capacity?n={nonce()}", timeout=30)
        q, room = int(cap.get("queued_all") or 0), int(cap["room"] if cap.get("room") is not None else 10 ** 6)
    except urllib.error.HTTPError as e:
        notes.append(f"capacity: HTTP {e.code}"); return 0
    except Exception as e:  # noqa: BLE001  any transport or shape problem: try next run
        notes.append(f"capacity: {type(e).__name__}"); return 0
    if q > 0 or room <= 0:
        notes.append(f"server busy: {q} queued, {cap.get('running')} running, room {room}")
        return 0
    return room


def submit(body: dict, notes: list):
    """POST /v1/batches; returns (batch_id, None) or (None, 'busy' | 'invalid' | 'error')."""
    for attempt in (1, 2):
        try:
            return str(lf.request("POST", "/v1/batches", body)["batch_id"]), None
        except urllib.error.HTTPError as e:
            notes.append(f"submit {body['client_batch_id']}: HTTP {e.code}")
            return None, ("busy" if e.code == 429 else "invalid" if e.code in (400, 413, 422) else "error")
        except Exception as e:  # noqa: BLE001  answer lost: the same client_batch_id names the same batch
            notes.append(f"submit {body['client_batch_id']}: {type(e).__name__} (try {attempt})")
            time.sleep(5)
    return None, "error"


def follow(bid: str, keys: set, deadline: float) -> dict:
    """{key: result} for every job answered before the deadline; unanswered jobs are cancelled (not in the result)."""
    after, left, got = 0, set(keys), {}
    while left and time.time() < deadline:
        try:
            q = f"after={after}&wait={min(30, max(1, int(deadline - time.time())))}&n={nonce()}"
            ev = lf.request("GET", f"/v1/batches/{urllib.parse.quote(bid)}/events?{q}", timeout=50)
            evs, after, done = ev.get("events") or [], int(ev.get("next_after", after)), bool(ev.get("batch_done"))
        except Exception:  # noqa: BLE001
            time.sleep(5); continue
        for e in evs:
            if not isinstance(e, dict) or e.get("type") not in ("job.done", "job.failed"):
                continue
            d = e.get("data") or {}
            k = d.get("id")
            if k in left:
                left.discard(k)
                got[k] = {**(d.get("result") or {}), "state": d.get("state")}
        if done:
            break
    if left:
        try:
            lf.request("DELETE", f"/v1/batches/{urllib.parse.quote(bid)}", timeout=30)
        except Exception:  # noqa: BLE001  the lease cancels it anyway
            pass
    return got


def bare(it: dict) -> dict:
    return {x: it[x] for x in it if x not in ("content", "sha256")}


def main():
    state_dir, out_dir = pathlib.Path(os.environ["STATE_DIR"]), pathlib.Path(os.environ["OUT_DIR"])
    state = load(state_dir / "live/state.json", {})
    summary = load(state_dir / "live/summary.json", {})
    notes, now, t0 = [], iso(time.time()), time.time()
    max_files, batch_n = env_int("MAX_FILES", 200, 1), min(env_int("BATCH", 50, 1), 100)
    deadline = t0 + env_int("WAIT_S", 3300, 1)
    if os.environ.get("MAIN_URL"):
        clone_main(state, notes)
    head = git("rev-parse", "HEAD").strip()

    pos, cursor = positives(state, head, notes)
    neg, neg_since, neg_seen = negatives(state, notes, env_int("MAX_NEG", 30))
    queue, overflow = merge_backlog(list(state.get("backlog") or []), pos + neg)
    skipped = [{"when": now, "key": it["key"], "path": it["path"], "why": "backlog overflow"} for it in overflow]
    todo, later = queue[:max_files], queue[max_files:]
    rows, keep, k = [], [], 0

    def again(it, why):
        it = {**bare(it), "attempts": it.get("attempts", 0) + 1}
        if it["attempts"] >= ATTEMPTS_MAX:
            skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": f"gave up after {ATTEMPTS_MAX} tries: {why}"})
        else:
            keep.append(it)

    while todo:
        room = 0 if time.time() >= deadline else capacity(notes)
        if room <= 0:
            break
        n = min(batch_n, room)
        chunk, todo = todo[:n], todo[n:]
        ready = []
        for it in chunk:
            try:
                c = content_of(it, head)
            except Retry as e:
                notes.append(f"{it['key']}: {e}"); again(it, str(e)); continue
            if c is None:
                notes.append(f"{it['key']}: gone, not sent"); continue
            if not gateway_path_ok(it["path"]) or len(c.encode()) > MAX_FILE_BYTES:
                skipped.append({"when": now, "key": it["key"], "path": it["path"], "why": "outside the server's path or size limits"})
                continue
            ready.append({**it, "content": c, "sha256": hashlib.sha256(c.encode()).hexdigest()})
        groups, stop = ([ready] if ready else []), False
        while groups:
            g = groups.pop(0)
            k += 1
            tag = f"shadow-{os.environ.get('RUN_ID', 'local')}-{os.environ.get('RUN_ATTEMPT', '1')}-{k}"
            body = {"oma_commit": head, "client_batch_id": tag, "order": int(time.time() * 1000) * 1000 + ORDER_BEHIND,
                    "lease_s": LEASE_S, "files": [{"id": it["key"], "path": it["path"], "content": it["content"]} for it in g]}
            bid, err = submit(body, notes)
            if err == "invalid" and len(g) > 1:  # find the file the server refuses: one by one
                groups = [[it] for it in g] + groups
                continue
            if err == "invalid":
                skipped.append({"when": now, "key": g[0]["key"], "path": g[0]["path"], "why": "refused by the server (HTTP 4xx)"})
                continue
            if err:  # busy or unreachable: everything left waits for the next run
                keep.extend(bare(it) for grp in [g] + groups for it in grp)
                stop = True
                break
            got = follow(bid, {it["key"] for it in g}, deadline)
            for it in g:
                r = got.get(it["key"])
                if r is None or cancelled(r):
                    keep.append(bare(it)); continue  # unanswered or cancelled: next run, not counted
                official = "accepted" if it["kind"] == "pos" else "rejected"
                v = r.get("verdict") if r.get("verdict") in ("accepted", "rejected") else "fault"
                row = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "path": it["path"],
                       "sha256": it["sha256"], "official": official, "leanfast": v,
                       "reason": str(r.get("reason") or "")[:300], "elapsed_ms": r.get("elapsed_ms"),
                       **({"pr": it["pr"], "official_reason": it.get("official_reason")} if it["kind"] == "neg" else {})}
                if (official, v) in (("accepted", "rejected"), ("rejected", "accepted")):
                    row["log"] = str(r.get("log") or "")[-1500:]
                rows.append(row)
        if stop:
            break
    keep.extend(bare(it) for it in todo)

    backlog, overflow2 = merge_backlog(keep, later)
    skipped += [{"when": now, "key": it["key"], "path": it["path"], "why": "backlog overflow"} for it in overflow2]
    run = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "new_pos": len(pos), "new_neg": len(neg),
           "answered": len(rows), "backlog": len(backlog), "skipped": len(skipped), "wall_s": round(time.time() - t0, 1),
           "notes": notes[:20]}
    new_summary = add_summary(summary, rows, skipped, run)
    new_state = {"cursor": cursor, "cursor_time": iso(int(git("show", "-s", "--format=%ct", head).strip())),
                 "neg_since": neg_since, "neg_seen": neg_seen, "backlog": backlog, "updated": now}

    live = out_dir / "live"; live.mkdir(parents=True, exist_ok=True)
    (live / "state.json").write_text(json.dumps(new_state, indent=1) + "\n", encoding="utf-8")
    (live / "summary.json").write_text(json.dumps(new_summary, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    (live / f"rows-{now[:10]}.jsonl").write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")

    m = {}
    for r in rows:
        c = classify(r["official"], r["leanfast"]); m[c] = m.get(c, 0) + 1
    for r in rows:
        if r["official"] == "accepted" and r["leanfast"] == "rejected":
            print(f"::warning title=leanfast false reject::{r['path']} (on main at {head[:12]}) rejected by leanfast: {r['reason'][:150]}",
                  file=sys.stderr)
    if skipped:
        print(f"::warning title=leanfast shadow::{len(skipped)} file(s) skipped this run (see live/summary.json)", file=sys.stderr)
    t = sorted(r["elapsed_ms"] for r in rows if isinstance(r.get("elapsed_ms"), (int, float)))
    print(f"### leanfast live shadow, {now}\n")
    print(f"main `{head[:12]}`; new: {len(pos)} on main, {len(neg)} Lean rejections; answered {len(rows)}; "
          f"backlog {len(backlog)}; skipped {len(skipped)}\n")
    print("| this run | files |\n|---|---|")
    for c in sorted(m):
        print(f"| {c} | {m[c]} |")
    if t:
        print(f"\nleanfast time per file: p50 {t[len(t) // 2] / 1000:.1f} s, p95 {t[min(len(t) - 1, int(len(t) * 0.95))] / 1000:.1f} s")
    print(f"\nall runs since {new_summary['since']}: false-reject rate {new_summary['false_reject_rate']}, "
          f"matrix {json.dumps(new_summary['matrix'], sort_keys=True)}")
    for note in notes[:20]:
        print(f"- {note}")


if __name__ == "__main__":
    main()
