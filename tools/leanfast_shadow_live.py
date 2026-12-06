#!/usr/bin/env python3
"""Live shadow of the leanfast checking server against the official verdicts (.github/workflows/leanfast-shadow-live.yml).

The one-shot shadow on the leanfast-client branch (tests/leanfast_shadow.py) compared a fixed sample once. This one runs
on a schedule and follows live traffic: each run sends leanfast the public files the official pipeline decided since the
previous run, and adds the comparison to the leanfast-results branch (live/). It touches no lane, runs no file and never
changes a verdict: files are only sent to leanfast as data and its answers recorded.

Only public files are used (nothing from a site claim before it lands):
  accepted   .lean files under proofs/, statements/, reductions/ added or changed on main since the previous run (cursor
             = the last main commit covered). They are checked at the current main head, with their real repo paths.
  rejected   single-file proof pull requests closed unmerged since the previous run whose closing comment gives a Lean
             reason ("does not compile", "compiler reported errors"). Informative only: main may have moved since (a
             missing statement can land later), and "does not compile" also covers an out-of-memory kill.
The figure that matters for a fast-reject pre-pass is a FALSE REJECT: a file on main that leanfast rejects. Each one is
printed as a workflow warning and kept in live/summary.json.

Polite to the server (it is FIFO and shared with real site jobs):
  - before each batch GET /v1/capacity; anything queued (queued_all > 0) -> stop sending for this run;
  - a 429 on submit -> stop sending for this run (no retry);
  - batches of at most BATCH (50) files, one at a time, tagged client_batch_id "shadow-<run>-<attempt>-<k>";
  - each batch carries an `order` key far behind real traffic, so a queued real job always runs first;
  - lease_s: if this run dies, the server cancels its queued shadow jobs by itself;
  - jobs still unanswered when the run's wait budget (WAIT_S) ends are cancelled and reported "pending".
Files not sent (server busy, 429, over MAX_FILES) stay in a backlog in live/state.json and go first next run (at most
BACKLOG_MAX; older ones are dropped and counted).

Env: LEANFAST_URL / LEANFAST_KEY_ID / LEANFAST_SECRET (as tools/leanfast.py), MAIN_DIR (blobless clone of main with a
few days of history, no checkout), STATE_DIR (a checkout of leanfast-results, may be empty), OUT_DIR (where the new
live/ files are written), GH_TOKEN + GITHUB_REPOSITORY (closed pull requests), RUN_ID, RUN_ATTEMPT, and optional
MAX_FILES (200), MAX_NEG (30), BATCH (50), WAIT_S (3300), FIRST_SINCE_H (2).
Writes OUT_DIR/live/state.json, summary.json and rows-<UTC day>.jsonl (only the new rows); a Markdown digest on stdout.
Never stores file contents (only path, sha256, verdicts, reasons and a log tail for disagreements); never prints the key.
"""
import base64, hashlib, importlib.util, json, os, pathlib, random, subprocess, sys, time, urllib.error, urllib.parse, urllib.request

root = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("leanfast", root / "tools/leanfast.py")
lf = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(lf)

REPO = os.environ.get("GITHUB_REPOSITORY", "lefttosolve2/open-math-agents")
DIRS = ("proofs/", "statements/", "reductions/")
LEAN_REASONS = ("does not compile", "compiler reported errors")
ORDER_BEHIND = 10 ** 12          # order keys are arrival ms * 1000: this is ~11.6 days behind any real job
LEASE_S = 600
BACKLOG_MAX = 1000
KEEP_FALSE_REJECTS = 200
KEEP_RUNS = 200


def env_int(k, d):
    try:
        return int(os.environ.get(k, "") or d)
    except ValueError:
        return d


# ---------------------------------------------------------------- pure helpers (tested in tests/test_leanfast_shadow_live.py)

def is_candidate(path: str) -> bool:
    return path.endswith(".lean") and path.startswith(DIRS) and ".." not in path.split("/")


def lean_reason(comment: str) -> str | None:
    """The Lean reason of an official rejection comment, or None when the rejection is about something else."""
    low = comment.lower()
    for r in LEAN_REASONS:
        if r in low:
            return r
    return None


def merge_backlog(backlog: list, new: list, limit: int = BACKLOG_MAX):
    """Backlog first (oldest first), then new items; one entry per key; returns (items, dropped)."""
    seen, out = set(), []
    for it in backlog + new:
        k = it["key"]
        if k in seen:
            continue
        seen.add(k)
        out.append(it)
    dropped = max(0, len(out) - limit)
    return out[dropped:], dropped


def classify(official: str, verdict: str | None) -> str:
    v = verdict if verdict in ("accepted", "rejected") else ("pending" if verdict == "pending" else "fault")
    return f"{official}->{v}"


def add_summary(summary: dict, rows: list, run: dict) -> dict:
    s = {"matrix": dict(summary.get("matrix") or {}), "false_rejects": list(summary.get("false_rejects") or []),
         "runs": list(summary.get("runs") or []), "since": summary.get("since") or run.get("when")}
    for r in rows:
        if r["leanfast"] == "pending":
            continue  # pending files go back to the backlog and are counted when they get an answer
        k = classify(r["official"], r["leanfast"])
        s["matrix"][k] = s["matrix"].get(k, 0) + 1
        if k == "accepted->rejected":
            s["false_rejects"].append({k2: r.get(k2) for k2 in ("when", "path", "sha256", "oma_commit", "reason", "log")})
    s["false_rejects"] = s["false_rejects"][-KEEP_FALSE_REJECTS:]
    s["runs"] = (s["runs"] + [run])[-KEEP_RUNS:]
    acc = sum(v for k, v in s["matrix"].items() if k.startswith("accepted->"))
    s["false_reject_rate"] = round(s["matrix"].get("accepted->rejected", 0) / acc, 5) if acc else None
    return s


# ---------------------------------------------------------------- I/O

def git(*a, check=True):
    return subprocess.run(["git", "-C", os.environ["MAIN_DIR"], *a], check=check, capture_output=True, text=True).stdout


def git_ok(*a) -> bool:
    return subprocess.run(["git", "-C", os.environ["MAIN_DIR"], *a], capture_output=True).returncode == 0


def gh(path):
    req = urllib.request.Request("https://api.github.com/" + path.lstrip("/"))
    req.add_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    req.add_header("Accept", "application/vnd.github+json")
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def load(path, default):
    try:
        return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


def positives(state: dict, head: str, notes: list) -> tuple[list, str]:
    """Files added or changed on main since the cursor; returns (items, new cursor)."""
    cur = state.get("cursor")
    ok = bool(cur) and git_ok("cat-file", "-e", f"{cur}^{{commit}}") and git_ok("merge-base", "--is-ancestor", cur, head)
    if not ok:
        hours = env_int("FIRST_SINCE_H", 2)
        base = git("rev-list", "-1", f"--before={hours} hours ago", head).strip() or \
            git("rev-list", "--reverse", head).split("\n", 1)[0].strip()  # history shorter than that: its oldest commit
        notes.append(f"cursor {'missing' if not cur else 'not in history'}: starting {hours} h back")
        cur = base
    names = git("diff", "--name-only", "--no-renames", "--diff-filter=AM", cur, head, "--", *DIRS).split()
    return [{"key": "pos:" + p, "kind": "pos", "path": p} for p in names if is_candidate(p)], head


def negatives(state: dict, notes: list, max_neg: int) -> tuple[list, str]:
    """Closed unmerged single-file proof PRs since the last run, closed for a Lean reason."""
    since = state.get("neg_since") or time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 2 * 3600))
    if max_neg <= 0:
        return [], since
    q = urllib.parse.quote(f"repo:{REPO} is:pr is:closed is:unmerged closed:>={since}")
    items, page = [], 1
    while page <= 5:  # search cannot sort by close time: read up to 250, then go oldest close first
        try:
            got = gh(f"search/issues?q={q}&sort=updated&order=desc&per_page=50&page={page}").get("items", [])
        except (urllib.error.URLError, TimeoutError) as e:
            notes.append(f"closed-PR search failed: {e}"[:200]); return [], since
        items += got
        if len(got) < 50:
            break
        page += 1
    items = sorted({it["number"]: it for it in items if it.get("closed_at")}.values(), key=lambda it: it["closed_at"])
    out, newest, seen = [], since, set(state.get("neg_seen") or [])
    for it in items:
        if len(out) >= max_neg:
            break
        newest = max(newest, it["closed_at"])
        n = it["number"]
        if n in seen:  # closed:>= includes the previous run's last second
            continue
        seen.add(n)
        try:
            fs = gh(f"repos/{REPO}/pulls/{n}/files?per_page=5")
            if len(fs) != 1 or fs[0]["status"] == "removed" or not fs[0]["filename"].startswith("proofs/") \
                    or not is_candidate(fs[0]["filename"]):
                continue
            comments = gh(f"repos/{REPO}/issues/{n}/comments?per_page=50")
            why = next((c["body"] for c in reversed(comments) if lean_reason(c.get("body") or "")), "")
            if not why:
                continue
            head_sha = gh(f"repos/{REPO}/pulls/{n}")["head"]["sha"]
            out.append({"key": f"neg:#{n}", "kind": "neg", "pr": n, "path": fs[0]["filename"], "head": head_sha,
                        "official_reason": lean_reason(why)})
        except (urllib.error.URLError, TimeoutError, KeyError, ValueError):
            continue
    state["neg_seen"] = sorted(seen)[-500:]
    return out, newest


def content_of(item: dict, head: str) -> str | None:
    try:
        if item["kind"] == "pos":
            return git("show", f"{head}:{item['path']}")
        c = gh(f"repos/{REPO}/contents/{urllib.parse.quote(item['path'])}?ref={item['head']}")
        return base64.b64decode(c["content"]).decode("utf-8")
    except (subprocess.CalledProcessError, urllib.error.URLError, KeyError, ValueError, UnicodeDecodeError):
        return None


def server_busy(notes: list) -> bool:
    try:
        cap = lf.request("GET", "/v1/capacity", timeout=30)
    except urllib.error.HTTPError as e:
        notes.append(f"capacity: HTTP {e.code}"); return True
    except Exception as e:  # noqa: BLE001  any transport problem: try next run
        notes.append(f"capacity: {type(e).__name__}"); return True
    if int(cap.get("queued_all") or 0) > 0:
        notes.append(f"server busy: {cap.get('queued_all')} queued, {cap.get('running')} running")
        return True
    return False


def run_batch(chunk: list, head: str, tag: str, deadline: float, notes: list):
    """Sends one batch and follows it; returns ({key: result}, sent). sent=False: nothing was queued (try next run)."""
    body = {"oma_commit": head, "client_batch_id": tag, "order": int(time.time() * 1000) * 1000 + ORDER_BEHIND,
            "lease_s": LEASE_S, "files": [{"id": it["key"], "path": it["path"], "content": it["content"]} for it in chunk]}
    try:
        sub = lf.request("POST", "/v1/batches", body)
    except urllib.error.HTTPError as e:
        notes.append(f"submit {tag}: HTTP {e.code}" + (" (queue full)" if e.code == 429 else "")); return {}, False
    except Exception as e:  # noqa: BLE001
        notes.append(f"submit {tag}: {type(e).__name__}"); return {}, False
    bid, after, left, got = sub["batch_id"], 0, {it["key"] for it in chunk}, {}
    while left and time.time() < deadline:
        try:
            evs, after, done = lf.events(bid, after, wait=min(30, max(1, int(deadline - time.time()))))
        except Exception:  # noqa: BLE001
            time.sleep(5); continue
        for e in evs:
            r = lf._result(e)
            if r and r.get("id") in left:
                left.discard(r["id"]); got[r["id"]] = r
        if done:
            break
    if left:
        try:
            lf.request("DELETE", f"/v1/batches/{urllib.parse.quote(bid)}", timeout=30)
        except Exception:  # noqa: BLE001  the lease cancels it anyway
            pass
        for k in left:
            got[k] = {"verdict": "pending", "reason": "no answer within this run's wait budget"}
    return got, True


def main():
    head = git("rev-parse", "HEAD").strip()
    state_dir, out_dir = pathlib.Path(os.environ["STATE_DIR"]), pathlib.Path(os.environ["OUT_DIR"])
    state = load(state_dir / "live/state.json", {})
    summary = load(state_dir / "live/summary.json", {})
    notes, now = [], time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    max_files, batch_n, wait_s = env_int("MAX_FILES", 200), min(env_int("BATCH", 50), 100), env_int("WAIT_S", 3300)
    t0 = time.time(); deadline = t0 + wait_s

    pos, cursor = positives(state, head, notes)
    neg, neg_since = negatives(state, notes, env_int("MAX_NEG", 30))
    queue, dropped = merge_backlog(list(state.get("backlog") or []), pos + neg)
    todo, rest = queue[:max_files], queue[max_files:]

    rows, unsent, k = [], [], 0
    while todo:
        if time.time() >= deadline or server_busy(notes):
            unsent += todo; break
        chunk, todo = todo[:batch_n], todo[batch_n:]
        ready = []
        for it in chunk:
            c = content_of(it, head)
            if c is None:
                notes.append(f"{it['key']}: content unreadable, skipped")  # deleted from main since, or PR head gone
                continue
            ready.append({**it, "content": c, "sha256": hashlib.sha256(c.encode()).hexdigest()})
        if not ready:
            continue
        k += 1
        got, sent = run_batch(ready, head, f"shadow-{os.environ.get('RUN_ID', 'local')}-{os.environ.get('RUN_ATTEMPT', '1')}-{k}",
                              deadline, notes)
        if not sent:
            unsent += chunk + todo; break
        for it in ready:
            r = got.get(it["key"], {"verdict": "pending"})
            official = "accepted" if it["kind"] == "pos" else "rejected"
            row = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "path": it["path"],
                   "sha256": it["sha256"], "official": official, "leanfast": r.get("verdict"),
                   "reason": str(r.get("reason") or "")[:300], "elapsed_ms": r.get("elapsed_ms"),
                   **({"pr": it["pr"], "official_reason": it.get("official_reason")} if it["kind"] == "neg" else {})}
            if official == "accepted" and r.get("verdict") == "rejected" or official == "rejected" and r.get("verdict") == "accepted":
                row["log"] = str(r.get("log") or "")[-1500:]
            rows.append(row)
            if r.get("verdict") == "pending":
                unsent.append({k2: it[k2] for k2 in it if k2 not in ("content", "sha256")})

    backlog, dropped2 = merge_backlog(unsent, rest)
    run = {"when": now, "run": os.environ.get("RUN_ID"), "oma_commit": head, "new_pos": len(pos), "new_neg": len(neg),
           "sent": len(rows), "backlog": len(backlog), "dropped": dropped + dropped2, "wall_s": round(time.time() - t0, 1),
           "notes": notes[:20]}
    new_summary = add_summary(summary, rows, run)
    new_state = {"cursor": cursor, "neg_since": neg_since, "neg_seen": state.get("neg_seen") or [], "backlog": backlog,
                 "updated": now}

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
    t = sorted(r["elapsed_ms"] for r in rows if isinstance(r.get("elapsed_ms"), (int, float)))
    print(f"### leanfast live shadow, {now}\n")
    print(f"main `{head[:12]}`; new: {len(pos)} on main, {len(neg)} Lean rejections; sent {len(rows)}; backlog {len(backlog)}\n")
    print("| this run | files |\n|---|---|")
    for c in sorted(m):
        print(f"| {c} | {m[c]} |")
    if t:
        print(f"\nleanfast time per file: p50 {t[len(t) // 2] / 1000:.1f} s, p95 {t[min(len(t) - 1, int(len(t) * 0.95))] / 1000:.1f} s")
    print(f"\nall runs since {new_summary['since']}: false-reject rate {new_summary['false_reject_rate']}, "
          f"matrix {json.dumps(new_summary['matrix'], sort_keys=True)}")
    for n in notes[:20]:
        print(f"- {n}")


if __name__ == "__main__":
    main()
