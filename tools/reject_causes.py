#!/usr/bin/env python3
"""Daily count of the site queue's decisions by cause, and repeated-failure candidates for review (READ ONLY).

Why (20 Dec 2026, owner's ask in #dev Phase B): too many submissions are rejected as duplicates ("already proved") or
because a statement is wrong. This shows, per UTC day, what the site's queue decided and why, so the team can see the
duplicate share fall, and lists proofs that keep failing for many different accounts, for a human to look at the
statement (flag only: nothing here quarantines, rejects or changes anything).

Decisions, each receipt counted once by its state (sub_queue):
  landed     state 'landed', on its landed_at day
  accepted   state 'accepted' (credited at the checking server's accept, not landed yet), on its landed_at day (the accept
             sets landed_at; a later credit update moves updated_at, never landed_at)
  rejected   state 'rejected', on its updated_at day, by cause (CAUSE_CASE on the reason, with a leading
             "checking server: " (tools/accept_lane.py) taken off first):
    duplicate      already on main / already proved / not shorter (purge already_on_main, not_shorter), an earlier
                   receipt, submission, open batch or pull request has the file, identical to another receipt
    bad_statement  refused because its statement is flagged in review (rare: a flag usually HOLDS the receipt in the
                   queue, counted apart as flag_holds_now)
    ordering       filed early, a prerequisite not on main yet (lib/submitstore.ts LINT_PREREQUISITE's lint texts)
    real_failure   the file's own error: does not compile, compiler reported errors, forbidden axioms, a statement guard
                   failure, any other lint error, a replacement that drops its Credit:/Source: lines
    timeout        the check ran over Lean's time limit ("timeout: ..."; hard proofs land here, not in real_failure)
    infra          not the file's verdict: repeat timeouts answered without Lean, parity or runner faults, an exit by a
                   signal or out of memory ("does not compile (exit N)"), "the checks failed N times"
    other          anything else (the top prefixes are listed, so CAUSE_CASE can be extended)
Snapshots beside them: queued receipts held now because their statement is flagged, and quarantined receipts.

Repeated-failure candidates (for human review; a hard but valid problem shows here too, so this is NOT evidence of a
bad statement): a proof path failed with real_failure, in the last --candidate-hours, by >= --min-handles distinct
accounts ("handle": the GitHub account that signed the submission; bots or one owner's several accounts count
separately), that NO receipt ever landed or was accepted for (all history), and that main does not hold (main_files in
the index's current load_gen, only while the index is fresh: otherwise "unknown"). Problems (the id before the first
".R<n>.H<n>") are listed too when >= --problem-handles distinct accounts failed >= 3 of their paths: a mis-stated
top statement shows as many failing steps, each failed by few accounts.

Cost on D1: one scan of sub_queue (no index on updated_at/landed_at) and one scan of sub_receipts joined to it by seq,
plus primary-key reads of main_files for the candidates, once a day. SELECT statements only.
Reads D1 (oma-submissions) through tools/status_snapshot.py d1_query (CLOUDFLARE_API_TOKEN, CLOUDFLARE_ACCOUNT_ID,
D1_SUBMISSIONS_ID), or a local sqlite file with --sqlite (tests).
Output: Markdown (stdout, and $GITHUB_STEP_SUMMARY when set) and, with --json, the same numbers as JSON.
Exit: 0 written, 2 a read failed (nothing is ever reported as 0 on a failed read).
"""
import argparse, datetime as dt, json, os, re, sqlite3, sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)   # (python3 -I does not add the script's directory)

CAUSES = ("duplicate", "bad_statement", "ordering", "real_failure", "timeout", "infra", "other")
MAIN_INDEX_MAX_AGE = dt.timedelta(minutes=30)   # lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS
CANDIDATE_ROWS_MAX = 20000
PATHS_PER_PROBLEM = 5

# rr: the reason without the accept lane's "checking server: " prefix (17 characters)
RR = "(CASE WHEN q.reason LIKE 'checking server: %' THEN substr(q.reason, 18) ELSE q.reason END)"
# (SQLite LIKE is case-insensitive for ASCII; the first match wins)
CAUSE_CASE = f"""CASE
  WHEN q.reason IS NULL OR q.reason = '' THEN 'other'
  WHEN {RR} LIKE 'its statement is flagged%' OR {RR} LIKE 'a proof of a flagged statement%' OR {RR} LIKE 'flagged_in_review%'
    OR {RR} LIKE 'statement_under_review%' THEN 'bad_statement'
  WHEN {RR} LIKE 'already proved%' OR {RR} LIKE 'already on main%' OR {RR} LIKE 'already_on_main%' OR {RR} LIKE 'not_shorter%'
    OR {RR} LIKE 'an earlier receipt%' OR {RR} LIKE 'an earlier submission%' OR {RR} LIKE 'an earlier open%'
    OR {RR} LIKE 'an open batch from another author%' OR {RR} LIKE 'identical_to_%' THEN 'duplicate'
  WHEN {RR} LIKE 'filed early%' OR {RR} LIKE 'its prerequisite%' OR {RR} LIKE 'a step needs its reduction merged first%'
    OR {RR} LIKE 'lint: % is not a problem waiting for a statement%' OR {RR} LIKE 'lint: % has no Lean statement yet%'
    OR {RR} LIKE 'lint: reductions/% does not declare H%' OR {RR} LIKE 'lint: a step needs its reduction merged first%'
    OR {RR} LIKE 'lint: unknown problem or step id %' OR {RR} LIKE 'lint: unknown reduction target %' THEN 'ordering'
  WHEN {RR} LIKE 'timeout (repeat%' OR {RR} LIKE 'parity:%' OR {RR} LIKE 'the checks failed %' OR {RR} LIKE 'fault%'
    OR {RR} LIKE 'no verdict%' OR {RR} LIKE 'leanfast:%' OR {RR} LIKE 'does not compile (exit %' THEN 'infra'
  WHEN {RR} LIKE 'timeout%' THEN 'timeout'
  WHEN {RR} = 'does not compile' OR {RR} LIKE 'does not compile:%' OR {RR} LIKE 'compiler reported errors%'
    OR {RR} LIKE 'uses forbidden axioms%' OR {RR} LIKE 'the statement guard%' OR {RR} LIKE 'Lean error%'
    OR {RR} LIKE 'lint (trusted re-check):%' OR {RR} LIKE 'lint:%' OR {RR} LIKE 'replacement proof for %' THEN 'real_failure'
  ELSE 'other' END"""

# one scan of sub_queue: every decided receipt once, by its state, on its day; the prefix only for 'other'
DAILY_SQL = f"""SELECT day, cause, prefix, count(*) AS n FROM (
  SELECT CASE WHEN q.state = 'rejected' THEN substr(q.updated_at, 1, 10) ELSE substr(q.landed_at, 1, 10) END AS day,
         CASE WHEN q.state = 'rejected' THEN ({CAUSE_CASE}) ELSE q.state END AS cause,
         CASE WHEN q.state = 'rejected' AND ({CAUSE_CASE}) = 'other' THEN substr(COALESCE({RR}, ''), 1, 40) ELSE '' END AS prefix
  FROM sub_queue q WHERE q.state IN ('landed', 'accepted', 'rejected'))
WHERE day >= ?1 GROUP BY day, cause, prefix"""
SNAPSHOT_SQL = """SELECT
  (SELECT count(*) FROM sub_queue q WHERE q.state = 'queued' AND q.reason LIKE 'its statement is flagged in review%') AS flag_holds_now,
  (SELECT count(*) FROM sub_queue q WHERE q.state = 'quarantined') AS quarantined_now"""
# one scan of sub_receipts joined by seq: per proof path, the accounts that failed it in the window, and whether any
# receipt of it ever landed or was accepted
CANDIDATES_SQL = f"""SELECT path, handles, rejects, first_at, last_at FROM (
  SELECT r.path AS path,
    group_concat(DISTINCT CASE WHEN q.state = 'rejected' AND q.updated_at >= ?1 AND ({CAUSE_CASE}) = 'real_failure' THEN lower(r.handle) END) AS handles,
    sum(CASE WHEN q.state = 'rejected' AND q.updated_at >= ?1 AND ({CAUSE_CASE}) = 'real_failure' THEN 1 ELSE 0 END) AS rejects,
    min(CASE WHEN q.state = 'rejected' AND q.updated_at >= ?1 AND ({CAUSE_CASE}) = 'real_failure' THEN q.updated_at END) AS first_at,
    max(CASE WHEN q.state = 'rejected' AND q.updated_at >= ?1 AND ({CAUSE_CASE}) = 'real_failure' THEN q.updated_at END) AS last_at,
    max(CASE WHEN q.state IN ('landed', 'accepted') THEN 1 ELSE 0 END) AS ever_ok
  FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq WHERE r.path >= 'proofs/' AND r.path < 'proofs0' GROUP BY r.path)
WHERE rejects > 0 AND ever_ok = 0 ORDER BY rejects DESC LIMIT {CANDIDATE_ROWS_MAX}"""
MAIN_STATE_SQL = "SELECT commit_sha, observed_at, load_gen, pending FROM main_sync WHERE k = 1"
MAIN_FILES_SQL = "SELECT path FROM main_files WHERE load_gen = ?1 AND path IN ({})"

STEP = re.compile(r"\.R\d+\.H\d+")


class ReadError(Exception):
    pass


def problem_of(path):
    """proofs/<id>.lean -> the problem id before its first .R<n>.H<n> step."""
    stem = re.sub(r"\.lean$", "", re.sub(r"^proofs/", "", path))
    m = STEP.search(stem)
    return stem[:m.start()] if m else stem


def _select_only(sql):
    s = sql.strip()
    if not s.upper().startswith("SELECT") or ";" in s:
        raise ValueError("one SELECT statement only")


def make_query(sqlite_path):
    if sqlite_path:
        db = sqlite3.connect(f"file:{sqlite_path}?mode=ro", uri=True)
        db.row_factory = sqlite3.Row

        def q(sql, params):
            _select_only(sql)
            try:
                return [dict(r) for r in db.execute(sql, params)]
            except sqlite3.Error as e:
                raise ReadError(f"sqlite: {type(e).__name__}") from None
        return q
    import status_snapshot as ss   # noqa: E402 (D1 HTTP API; read only here)

    def q(sql, params):
        _select_only(sql)
        try:
            rows = ss.d1_query(sql, params)
        except ss.ReadError as e:
            raise ReadError(str(e)) from None
        if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
            raise ReadError("D1 rows malformed")
        return rows
    return q


def parse_ts(s):
    try:
        return dt.datetime.strptime(str(s)[:19], "%Y-%m-%dT%H:%M:%S")
    except ValueError:
        return None


def on_main(q, paths, now):
    """{path: True/False} from the index's current generation, or None when the index is absent, half-written or stale."""
    st = q(MAIN_STATE_SQL, [])
    if len(st) != 1:
        return None
    s = st[0]
    obs = parse_ts(s.get("observed_at"))
    if not s.get("commit_sha") or s.get("pending") or obs is None or not (dt.timedelta(0) <= now - obs <= MAIN_INDEX_MAX_AGE):
        return None
    out = {p: False for p in paths}
    paths = list(paths)
    for i in range(0, len(paths), 50):
        part = paths[i:i + 50]
        for r in q(MAIN_FILES_SQL.format(", ".join(f"?{k + 2}" for k in range(len(part)))), [int(s.get("load_gen") or 0), *part]):
            out[r["path"]] = True
    return out


def report(q, now, days, cand_hours, min_handles, problem_handles):
    since = (now - dt.timedelta(days=days - 1)).strftime("%Y-%m-%d")   # (days whole UTC days, today included)
    cand_since = (now - dt.timedelta(hours=cand_hours)).strftime("%Y-%m-%dT%H:%M:%S")
    by_day, other = {}, {}
    for r in q(DAILY_SQL, [since]):
        day, cause, n = r.get("day"), r.get("cause"), int(r.get("n") or 0)
        if not day:
            continue
        d = by_day.setdefault(day, {"landed": 0, "accepted": 0, **{c: 0 for c in CAUSES}})
        if cause in d:
            d[cause] += n
        if cause == "other":
            other[r.get("prefix") or "(empty)"] = other.get(r.get("prefix") or "(empty)", 0) + n
    for d in by_day.values():
        d["rejected"] = sum(d[c] for c in CAUSES)
        decided = d["rejected"] + d["landed"] + d["accepted"]
        d["duplicate_share"] = round(d["duplicate"] / decided, 3) if decided else None
    snap = q(SNAPSHOT_SQL, [])
    snap = {k: int(v) for k, v in (snap[0] if snap else {}).items()}

    rows = q(CANDIDATES_SQL, [cand_since])
    fails = [{"path": r["path"], "handles": sorted(set(filter(None, str(r.get("handles") or "").split(",")))),
              "rejects": int(r["rejects"]), "first_at": r["first_at"], "last_at": r["last_at"]} for r in rows]
    by_problem = {}
    for f in fails:
        by_problem.setdefault(problem_of(f["path"]), []).append(f)
    path_c = [f for f in fails if len(f["handles"]) >= min_handles]
    prob_c = []
    for prob, fs in by_problem.items():
        failed = [f for f in fs if f["handles"]]
        accounts = set().union(*(f["handles"] for f in failed)) if failed else set()
        if len(failed) >= 3 and len(accounts) >= problem_handles:
            prob_c.append({"problem": prob, "failing_paths": len(failed), "accounts": len(accounts),
                           "rejects": sum(f["rejects"] for f in failed)})
    prob_c.sort(key=lambda p: (-p["accounts"], -p["rejects"]))
    path_c.sort(key=lambda f: (-len(f["handles"]), -f["rejects"]))
    kept, per = [], {}
    for f in path_c:   # at most PATHS_PER_PROBLEM paths of one problem, so one big problem cannot crowd out the rest
        k = problem_of(f["path"])
        if per.get(k, 0) < PATHS_PER_PROBLEM:
            per[k] = per.get(k, 0) + 1
            kept.append(f)
    main = on_main(q, [f["path"] for f in kept], now)
    cands = []
    for f in kept:
        om = None if main is None else main.get(f["path"], False)
        if om:
            continue
        cands.append({"path": f["path"], "accounts": len(f["handles"]), "rejects": f["rejects"],
                      "first_at": f["first_at"], "last_at": f["last_at"], "on_main": "unknown" if om is None else False})
    return {"generated_at": now.strftime("%Y-%m-%dT%H:%M:%SZ"), "since_day": since, "days": dict(sorted(by_day.items())),
            "snapshot": snap, "other_prefixes": [{"prefix": k, "n": v} for k, v in sorted(other.items(), key=lambda x: -x[1])[:10]],
            "candidate_window_hours": cand_hours, "min_handles": min_handles, "problem_handles": problem_handles,
            "main_index": "fresh" if main is not None else "stale_or_absent",
            "candidates": cands, "candidate_problems": prob_c[:50],
            "candidate_rows_capped": len(rows) >= CANDIDATE_ROWS_MAX}


def markdown(rep):
    out = ["## Site queue decisions by cause (UTC days)", "",
           "| day | landed | accepted | duplicate | bad statement | ordering | real failure | timeout | infra | other | duplicate share |",
           "|---|---|---|---|---|---|---|---|---|---|---|"]
    for day, d in rep["days"].items():
        share = "" if d["duplicate_share"] is None else f"{100 * d['duplicate_share']:.0f}%"
        out.append(f"| {day} | {d['landed']} | {d['accepted']} | {d['duplicate']} | {d['bad_statement']} | {d['ordering']} | "
                   f"{d['real_failure']} | {d['timeout']} | {d['infra']} | {d['other']} | {share} |")
    s = rep["snapshot"]
    out += ["", f"Now: {s.get('flag_holds_now', '?')} receipts held because their statement is flagged; "
            f"{s.get('quarantined_now', '?')} quarantined."]
    if rep["other_prefixes"]:
        out += ["", "Top 'other' reasons (to classify): " + "; ".join(f"`{o['prefix']}` {o['n']}" for o in rep["other_prefixes"])]
    out += ["", f"## Repeated-failure candidates (review the statement; last {rep['candidate_window_hours']} h)", "",
            "Proofs failed (real failure: not timeouts, ordering or infra) by several accounts, never landed or accepted. "
            "A hard but valid problem shows here too: this is a list to look at, not evidence of a bad statement."
            + ("" if rep["main_index"] == "fresh" else " The main index was stale: 'on main' is unknown."), ""]
    if rep["candidate_problems"]:
        out += [f"Problems (>= 3 failing paths, >= {rep['problem_handles']} accounts):", "",
                "| problem | failing paths | accounts | rejects |", "|---|---|---|---|"]
        out += [f"| {p['problem']} | {p['failing_paths']} | {p['accounts']} | {p['rejects']} |" for p in rep["candidate_problems"][:30]]
        out.append("")
    if rep["candidates"]:
        out += [f"Paths (>= {rep['min_handles']} accounts):", "", "| path | accounts | rejects |", "|---|---|---|"]
        out += [f"| {c['path']} | {c['accounts']} | {c['rejects']} |" for c in rep["candidates"][:50]]
    if not rep["candidates"] and not rep["candidate_problems"]:
        out.append("None.")
    return "\n".join(out) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--days", type=int, default=14)
    ap.add_argument("--candidate-hours", type=int, default=48)
    ap.add_argument("--min-handles", type=int, default=3)
    ap.add_argument("--problem-handles", type=int, default=5)
    ap.add_argument("--sqlite", help="read this sqlite file instead of D1 (tests)")
    ap.add_argument("--json", help="also write the report as JSON here")
    ap.add_argument("--now", help="(tests) ISO UTC time taken as now")
    a = ap.parse_args(argv)
    if not (1 <= a.days <= 30 and 1 <= a.candidate_hours <= 24 * 14 and 2 <= a.min_handles <= 50 and 2 <= a.problem_handles <= 100):
        ap.error("--days 1..30, --candidate-hours 1..336, --min-handles 2..50, --problem-handles 2..100")
    now = dt.datetime.strptime(a.now, "%Y-%m-%dT%H:%M:%SZ") if a.now else dt.datetime.now(dt.timezone.utc).replace(tzinfo=None)
    try:
        rep = report(make_query(a.sqlite), now, a.days, a.candidate_hours, a.min_handles, a.problem_handles)
    except ReadError as e:
        print(f"reject causes: read failed: {e}", file=sys.stderr)
        return 2
    md = markdown(rep)
    sys.stdout.write(md)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write(md)
    if a.json:
        with open(a.json, "w") as f:
            json.dump(rep, f, indent=1, sort_keys=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
