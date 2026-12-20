#!/usr/bin/env python3
"""tools/reject_causes.py: the daily count by cause and the bad-statement candidates, on a local sqlite copy of the
tables it reads (sub_queue, sub_receipts, main_files; no network). Each reason text the lanes, the purge and the
checking server write lands in its cause; a path that landed, or is on main, is never a candidate; candidates need
distinct handles (one handle failing many times is not a bad statement); a read failure exits 2, never "0".
Run: python3 -I tests/test_reject_causes.py
"""
import contextlib, io, json, os, sqlite3, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(os.path.dirname(HERE), "tools", "reject_causes.py")
sys.path.insert(0, os.path.dirname(TOOL))
import reject_causes as rc   # noqa: E402

FAILS = []


def ok(cond, msg):
    if not cond:
        FAILS.append(msg)
        print(f"FAIL: {msg}", file=sys.stderr)


SCHEMA = [
    "CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL)",
    "CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT NOT NULL, reason TEXT, landed_at TEXT, updated_at TEXT NOT NULL)",
    "CREATE TABLE main_files (path TEXT PRIMARY KEY, blob TEXT NOT NULL)",
]
D1 = "2026-12-19T10:00:00.000Z"
D2 = "2026-12-20T10:00:00.000Z"
OLD = "2026-12-01T10:00:00.000Z"

# (seq, handle, path, state, reason, landed_at, updated_at)
ROWS = [
    (1, "a", "proofs/ex-1.lean", "rejected", "already proved: proofs/ex-1.lean is on main. A new proof ...", None, D1),
    (2, "b", "proofs/ex-2.lean", "rejected", "already on main", None, D1),
    (3, "c", "proofs/ex-3.lean", "rejected", "not_shorter", None, D2),
    (4, "d", "proofs/ex-4.lean", "rejected", "already_on_main", None, D2),
    (5, "e", "proofs/ex-5.lean", "rejected", "an earlier receipt (12) has this file", None, D2),
    (6, "f", "proofs/ex-6.lean", "rejected", "A proof of a flagged statement gets no verdict", None, D2),
    (7, "g", "proofs/ex-7.R1.H1.lean", "rejected", "filed early: received before its prerequisite reductions/ex-7.R1.lean", None, D2),
    (8, "h", "proofs/ex-8.lean", "rejected", "lint: a step needs its reduction merged first", None, D2),
    (9, "i", "proofs/ex-9.lean", "landed", None, D2, D2),
    (10, "j", "proofs/ex-10.lean", "accepted", None, None, D2),
    (11, "k", "proofs/ex-11.lean", "rejected", "something new", None, D2),
    (12, "l", "proofs/ex-12.lean", "rejected", "replacement proof for proofs/ex-12.lean must preserve -- Credit:", None, D2),
    # a bad-statement candidate: three handles fail the same path, nobody passes, not on main
    (20, "x1", "proofs/bad.R1.H1.lean", "rejected", "does not compile", None, D2),
    (21, "x2", "proofs/bad.R1.H1.lean", "rejected", "does not compile", None, D2),
    (22, "X3", "proofs/bad.R1.H1.lean", "rejected", "timeout: Lean over 1778 s", None, D2),
    (23, "x1", "proofs/bad.R1.H2.lean", "rejected", "does not compile", None, D2),
    (24, "x2", "proofs/bad.R1.H2.lean", "rejected", "does not compile", None, D2),
    (25, "x4", "proofs/bad.R1.H2.lean", "rejected", "lint: free proposition", None, D2),
    # one handle failing four times: not a candidate (and "x1" vs "X1" is one handle)
    (30, "solo", "proofs/solo.lean", "rejected", "does not compile", None, D2),
    (31, "solo", "proofs/solo.lean", "rejected", "does not compile", None, D2),
    (32, "SOLO", "proofs/solo.lean", "rejected", "does not compile", None, D2),
    (33, "solo", "proofs/solo.lean", "rejected", "does not compile", None, D2),
    # three handles fail, but one receipt landed: not a candidate
    (40, "p1", "proofs/fine.lean", "rejected", "does not compile", None, D2),
    (41, "p2", "proofs/fine.lean", "rejected", "does not compile", None, D2),
    (42, "p3", "proofs/fine.lean", "rejected", "does not compile", None, D2),
    (43, "p4", "proofs/fine.lean", "landed", None, D2, D2),
    # three handles fail, path on main: not a candidate
    (50, "q1", "proofs/onmain.lean", "rejected", "does not compile", None, D2),
    (51, "q2", "proofs/onmain.lean", "rejected", "does not compile", None, D2),
    (52, "q3", "proofs/onmain.lean", "rejected", "does not compile", None, D2),
    # outside the window: not counted
    (60, "old", "proofs/old.lean", "rejected", "already on main", None, OLD),
    # still queued: not a decision
    (70, "z", "proofs/queued.lean", "queued", None, None, D2),
]


def build(path):
    db = sqlite3.connect(path)
    for s in SCHEMA:
        db.execute(s)
    for seq, h, p, st, reason, landed, upd in ROWS:
        db.execute("INSERT INTO sub_receipts VALUES (?, ?, ?, ?)", (seq, upd, h, p))
        db.execute("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?)", (seq, st, reason, landed, upd))
    db.execute("INSERT INTO main_files VALUES ('proofs/onmain.lean', 'b0')")
    db.commit()
    db.close()


with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td, "d1.sqlite")
    build(path)
    out = os.path.join(td, "r.json")
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = rc.main(["--sqlite", path, "--json", out, "--now", "2026-12-20T12:00:00Z"])
    ok(code == 0, f"exit {code}")
    rep = json.load(open(out))
    days = rep["days"]
    ok(set(days) == {"2026-12-19", "2026-12-20"}, f"days {sorted(days)} (the Dec 1 row is outside 14 days)")
    d1, d2 = days.get("2026-12-19", {}), days.get("2026-12-20", {})
    ok(d1.get("duplicate") == 2, f"Dec 19 duplicate {d1.get('duplicate')}")
    ok(d2.get("duplicate") == 4, f"Dec 20 duplicate {d2.get('duplicate')} (not_shorter, already_on_main, earlier receipt, replacement)")
    ok(d2.get("bad_statement") == 1, f"bad_statement {d2.get('bad_statement')}")
    ok(d2.get("ordering") == 2, f"ordering {d2.get('ordering')}")
    ok(d2.get("other") == 1, f"other {d2.get('other')}")
    ok(d2.get("real_failure") == 16, f"real_failure {d2.get('real_failure')}")
    ok(d2.get("landed") == 2 and d2.get("accepted") == 1, f"landed {d2.get('landed')} accepted {d2.get('accepted')}")
    ok(abs(d2.get("duplicate_share", 0) - round(4 / (24 + 3), 3)) < 1e-9, f"share {d2.get('duplicate_share')}")
    ok([o["prefix"] for o in rep["other_prefixes"]] == ["something new"], f"other prefixes {rep['other_prefixes']}")
    paths = sorted(c["path"] for c in rep["candidates"])
    ok(paths == ["proofs/bad.R1.H1.lean", "proofs/bad.R1.H2.lean"], f"candidates {paths}")
    probs = rep["candidate_problems"]
    ok(len(probs) == 1 and probs[0]["problem"] == "bad" and probs[0]["paths"] == 2 and probs[0]["rejects"] == 6, f"problems {probs}")
    md = buf.getvalue()
    ok("| 2026-12-20 | 2 | 1 | 4 | 1 | 2 | 16 | 1 | 15% |" in md, "markdown row:\n" + md)
    ok("| bad | 2 | 6 |" in md, "markdown candidate row")

    # --min-handles 4: no candidate
    with contextlib.redirect_stdout(io.StringIO()):
        rc.main(["--sqlite", path, "--json", out, "--now", "2026-12-20T12:00:00Z", "--min-handles", "4"])
    ok(json.load(open(out))["candidates"] == [], "min-handles 4 leaves none")

    # a read failure (a database without the tables) exits 2 and prints no table
    empty = os.path.join(td, "empty.sqlite")
    sqlite3.connect(empty).close()
    p = subprocess.run([sys.executable, "-I", TOOL, "--sqlite", empty, "--now", "2026-12-20T12:00:00Z"], capture_output=True, text=True)
    ok(p.returncode == 2 and "|" not in p.stdout, f"read failure exit {p.returncode} stdout {p.stdout!r}")

    # only SELECT goes through the query function
    q = rc.make_query(path)
    try:
        q("DELETE FROM sub_queue", [])
        ok(False, "a DELETE went through")
    except ValueError:
        pass

ok(rc.problem_of("proofs/Erdos1.erdos_1.R2.H1.R1.H3.lean") == "Erdos1.erdos_1", "problem_of step")
ok(rc.problem_of("proofs/mo-12.lean") == "mo-12", "problem_of plain")

if FAILS:
    print(f"{len(FAILS)} failed", file=sys.stderr)
    sys.exit(1)
print("reject_causes: all passed")
