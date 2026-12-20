#!/usr/bin/env python3
"""Daily count of the site queue's decisions by cause, and the statements whose proofs keep failing (READ ONLY).

Why (20 Dec 2026, owner's ask in #dev Phase B): too many submissions are rejected as duplicates ("already proved") or
because a statement is wrong. This shows, per UTC day, what the site's queue decided and why, so the team can see the
duplicate and bad-statement shares fall, and lists candidate bad statements for a human to review (flag only: nothing
here quarantines, rejects or changes anything).

Causes (from sub_queue.reason, CAUSE_CASE below; the same text the lanes, the purge and the checking server write):
  duplicate       the path is already proved or taken: already on main, already proved / not shorter (purge
                  already_on_main, not_shorter), an earlier receipt or open batch has the file, a replacement proof
  bad_statement   held or refused because its statement is flagged in review (content/open_review.json)
  ordering        filed early, a step whose reduction is not merged yet, an unknown reduction target
  real_failure    the proof itself failed: does not compile, timeout, lint, axioms, sorry, not a submission path
  other           anything else (the top raw prefixes are listed, so CAUSE_CASE can be extended)
Landed (sub_queue.landed_at) and accepted (state 'accepted', credited at the checking server's accept) are counted
beside them.

Candidates (bad statements): a proof path rejected as real_failure for >= --min-handles distinct handles in the last
--candidate-hours, that no receipt landed or was accepted for in that window, and that is not on main (main_files).
Grouped also by problem (the id before its first ".R<n>.H<n>" step), since a bad top statement shows as many failing
steps.

Reads D1 (oma-submissions) through the D1 HTTP API (tools/status_snapshot.py d1_query: CLOUDFLARE_API_TOKEN,
CLOUDFLARE_ACCOUNT_ID, D1_SUBMISSIONS_ID), or a local sqlite file with --sqlite (tests). SELECT statements only.
Output: Markdown (stdout, and $GITHUB_STEP_SUMMARY when set) and, with --json, the same numbers as JSON.
Exit: 0 written, 2 a read failed (nothing is ever reported as 0 on a failed read).
"""
import argparse, datetime as dt, json, os, re, sqlite3, sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)   # (python3 -I does not add the script's directory)

CAUSES = ("duplicate", "bad_statement", "ordering", "real_failure", "other")

# (SQLite LIKE is case-insensitive for ASCII; order matters: the first match wins)
CAUSE_CASE = """CASE
  WHEN q.reason IS NULL OR q.reason = '' THEN 'other'
  WHEN q.reason LIKE '%flagged%' OR q.reason LIKE '%under review%' OR q.reason LIKE 'statement_under_review%' THEN 'bad_statement'
  WHEN q.reason LIKE 'already proved%' OR q.reason LIKE 'already on main%' OR q.reason LIKE 'already_on_main%'
    OR q.reason LIKE 'not_shorter%' OR q.reason LIKE 'an earlier receipt%' OR q.reason LIKE 'an earlier submission%'
    OR q.reason LIKE 'an earlier open%' OR q.reason LIKE 'an open batch from another author%' OR q.reason LIKE 'landed earlier%'
    OR q.reason LIKE 'identical%' OR q.reason LIKE 'replacement proof for%' THEN 'duplicate'
  WHEN q.reason LIKE 'filed early%' OR q.reason LIKE '%needs its reduction%' OR q.reason LIKE 'lint: unknown reduction target%'
    OR q.reason LIKE 'its prerequisite%' THEN 'ordering'
  WHEN q.reason LIKE 'does not compile%' OR q.reason LIKE 'timeout%' OR q.reason LIKE 'lint:%' OR q.reason LIKE 'not a submission path%'
    OR q.reason LIKE '%axiom%' OR q.reason LIKE '%sorry%' OR q.reason LIKE 'kernel%' THEN 'real_failure'
  ELSE 'other' END"""

DAILY_SQL = f"""SELECT substr(q.updated_at, 1, 10) AS day, {CAUSE_CASE} AS cause, count(*) AS n
FROM sub_queue q WHERE q.state = 'rejected' AND q.updated_at >= ?1 GROUP BY day, cause"""
LANDED_SQL = """SELECT substr(q.landed_at, 1, 10) AS day, count(*) AS n FROM sub_queue q
WHERE q.landed_at IS NOT NULL AND q.landed_at >= ?1 GROUP BY day"""
ACCEPTED_SQL = """SELECT substr(q.updated_at, 1, 10) AS day, count(*) AS n FROM sub_queue q
WHERE q.state = 'accepted' AND q.updated_at >= ?1 GROUP BY day"""
OTHER_SQL = f"""SELECT substr(q.reason, 1, 40) AS prefix, count(*) AS n FROM sub_queue q
WHERE q.state = 'rejected' AND q.updated_at >= ?1 AND ({CAUSE_CASE}) = 'other' GROUP BY prefix ORDER BY n DESC LIMIT 10"""
CANDIDATES_SQL = f"""SELECT r.path AS path, count(DISTINCT lower(r.handle)) AS handles, count(*) AS rejects,
  min(q.updated_at) AS first_at, max(q.updated_at) AS last_at
FROM sub_queue q JOIN sub_receipts r ON r.seq = q.seq
WHERE q.state = 'rejected' AND q.updated_at >= ?1 AND r.path LIKE 'proofs/%' AND ({CAUSE_CASE}) = 'real_failure'
  AND NOT EXISTS (SELECT 1 FROM sub_receipts r2 JOIN sub_queue q2 ON q2.seq = r2.seq
                  WHERE r2.path = r.path AND (q2.state IN ('landed', 'accepted') OR q2.landed_at IS NOT NULL) AND q2.updated_at >= ?1)
  AND NOT EXISTS (SELECT 1 FROM main_files m WHERE m.path = r.path)
GROUP BY r.path HAVING count(DISTINCT lower(r.handle)) >= ?2 ORDER BY handles DESC, rejects DESC LIMIT 200"""

STEP = re.compile(r"\.R\d+\.H\d+")


class ReadError(Exception):
    pass


def problem_of(path):
    """proofs/<id>.lean -> the problem id before its first .R<n>.H<n> step."""
    stem = re.sub(r"^proofs/", "", path)
    stem = re.sub(r"\.lean$", "", stem)
    m = STEP.search(stem)
    return stem[:m.start()] if m else stem


def make_query(sqlite_path):
    if sqlite_path:
        db = sqlite3.connect(f"file:{sqlite_path}?mode=ro", uri=True)
        db.row_factory = sqlite3.Row

        def q(sql, params):
            if not sql.lstrip().upper().startswith("SELECT"):
                raise ValueError("SELECT only")
            try:
                return [dict(r) for r in db.execute(sql, params)]
            except sqlite3.Error as e:
                raise ReadError(f"sqlite: {type(e).__name__}") from None
        return q
    import status_snapshot as ss   # noqa: E402 (D1 HTTP API; read only here)

    def q(sql, params):
        if not sql.lstrip().upper().startswith("SELECT"):
            raise ValueError("SELECT only")
        try:
            rows = ss.d1_query(sql, params)
        except ss.ReadError as e:
            raise ReadError(str(e)) from None
        if not isinstance(rows, list):
            raise ReadError("D1 rows malformed")
        return rows
    return q


def report(q, now, days, cand_hours, min_handles):
    since = (now - dt.timedelta(days=days)).strftime("%Y-%m-%dT00:00:00")
    cand_since = (now - dt.timedelta(hours=cand_hours)).strftime("%Y-%m-%dT%H:%M:%S")
    by_day = {}

    def row(day):
        return by_day.setdefault(day, {"landed": 0, "accepted": 0, **{c: 0 for c in CAUSES}})
    for r in q(DAILY_SQL, [since]):
        if r.get("day") and r.get("cause") in CAUSES:
            row(r["day"])[r["cause"]] += int(r["n"])
    for r in q(LANDED_SQL, [since]):
        if r.get("day"):
            row(r["day"])["landed"] += int(r["n"])
    for r in q(ACCEPTED_SQL, [since]):
        if r.get("day"):
            row(r["day"])["accepted"] += int(r["n"])
    for d in by_day.values():
        rejected = sum(d[c] for c in CAUSES)
        decided = rejected + d["landed"] + d["accepted"]
        d["rejected"] = rejected
        d["duplicate_share"] = round(d["duplicate"] / decided, 3) if decided else None
    other = [{"prefix": r["prefix"], "n": int(r["n"])} for r in q(OTHER_SQL, [since])]
    cands = [{"path": r["path"], "handles": int(r["handles"]), "rejects": int(r["rejects"]),
              "first_at": r["first_at"], "last_at": r["last_at"]} for r in q(CANDIDATES_SQL, [cand_since, min_handles])]
    problems = {}
    for c in cands:
        p = problems.setdefault(problem_of(c["path"]), {"problem": problem_of(c["path"]), "paths": 0, "rejects": 0})
        p["paths"] += 1
        p["rejects"] += c["rejects"]
    return {"generated_at": now.strftime("%Y-%m-%dT%H:%M:%SZ"), "since": since, "days": dict(sorted(by_day.items())),
            "other_prefixes": other, "candidate_window_hours": cand_hours, "min_handles": min_handles,
            "candidates": cands, "candidate_problems": sorted(problems.values(), key=lambda p: -p["rejects"])}


def markdown(rep):
    out = ["## Site queue decisions by cause (UTC days)", "",
           "| day | landed | accepted | duplicate | bad statement | ordering | real failure | other | duplicate share |",
           "|---|---|---|---|---|---|---|---|---|"]
    for day, d in rep["days"].items():
        share = "" if d["duplicate_share"] is None else f"{100 * d['duplicate_share']:.0f}%"
        out.append(f"| {day} | {d['landed']} | {d['accepted']} | {d['duplicate']} | {d['bad_statement']} | {d['ordering']} | "
                   f"{d['real_failure']} | {d['other']} | {share} |")
    if rep["other_prefixes"]:
        out += ["", "Top 'other' reasons (to classify): " + "; ".join(f"`{o['prefix']}` {o['n']}" for o in rep["other_prefixes"])]
    out += ["", f"## Candidate bad statements (flag only; last {rep['candidate_window_hours']} h, "
            f">= {rep['min_handles']} handles failed, none landed, not on main)", ""]
    if not rep["candidates"]:
        out.append("None.")
    else:
        out += ["| problem | failing paths | rejects |", "|---|---|---|"]
        out += [f"| {p['problem']} | {p['paths']} | {p['rejects']} |" for p in rep["candidate_problems"][:30]]
    return "\n".join(out) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--days", type=int, default=14)
    ap.add_argument("--candidate-hours", type=int, default=48)
    ap.add_argument("--min-handles", type=int, default=3)
    ap.add_argument("--sqlite", help="read this sqlite file instead of D1 (tests)")
    ap.add_argument("--json", help="also write the report as JSON here")
    ap.add_argument("--now", help="(tests) ISO UTC time taken as now")
    a = ap.parse_args(argv)
    if not (1 <= a.days <= 60 and 1 <= a.candidate_hours <= 24 * 14 and 2 <= a.min_handles <= 50):
        ap.error("--days 1..60, --candidate-hours 1..336, --min-handles 2..50")
    now = dt.datetime.strptime(a.now, "%Y-%m-%dT%H:%M:%SZ") if a.now else dt.datetime.now(dt.timezone.utc).replace(tzinfo=None)
    try:
        rep = report(make_query(a.sqlite), now, a.days, a.candidate_hours, a.min_handles)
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
