"""tools/cap_credit.py: credit for proofs the reduction cap left unpaid (issue 132736). Fixtures only (EXAMPLE data)."""
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock

HELPER = Path(__file__).resolve().parents[1] / "tools/cap_credit.py"
spec = importlib.util.spec_from_file_location("cap_credit", HELPER)
cap = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cap)

HEADER = "step\taccount\tpr\tmerged_at\tpoints\tmode\tdup"
LINES = [
    "Demo.R4.H1\talice\t101\t2026-11-29T01:00:00Z\t12\tpay\t",            # credited
    "Demo.R4.H2\tbob\t102\t2026-11-29T02:00:00Z\t8\thold\t",              # skip: hold refused (cap-forgotten)
    "Demo.R5.H1\tcarol\t103\t2026-11-29T03:00:00Z\t5\tpay\tg1",           # credited: the group's earliest line
    "Demo.R5.H1\tdave\t104\t2026-11-29T03:30:00Z\t5\tpay\tg1",            # held: group of 2, not the earliest
    "Demo.R6.H1\talice\t105\t2026-11-29T04:00:00Z\t7\tpay\tg2",           # credited: group resolves to one line
    "Demo.R4.H1\talice\t106\t2026-11-29T05:00:00Z\t12\tpay\t",            # skip: repeats (step, account)
    "Demo.R7.H1\terin\t101\t2026-11-29T05:30:00Z\t3\tpay\t",              # credited: shares a batch pull request
    "Demo.R8.H1\tfrank\t107\t2026-11-29T06:00:00Z\t4\tpay\t",             # skip: compensated on main
    "Demo.R9.H1\tgrace\t108\t2026-11-29T07:00:00Z\t6\tpay\t",             # skip: credited (step, account)
    "Demo.R9.H2\theidi\t109\t2026-11-29T08:00:00Z\t6\tpay\t",             # credited: its batch PR credits another step
    "Demo.R9.H3\tivan\t110\t2026-11-29\t6\tpay\t",                        # skip: bad merged_at
    "Demo.H1\tivan\t111\t2026-11-29T08:00:00Z\t6\tpay\t",                 # skip: not a step id
    "Demo.R9.H4\tivan\t112\t2026-11-29T08:00:00Z\t501\tpay\t",            # skip: over 500 points
    "Demo.R9.H4\tivan\t113\t2026-11-29T08:00:00Z\t6\tmaybe\t",            # skip: bad mode
    "Demo.R9.H4\tivan\t114\t2026-11-29T08:00:00Z\t6\tpay",                # skip: 6 fields
]


class CapCredit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "content/compensation").mkdir(parents=True)
        (self.root / "content/compensation/filed-early-example.json").write_text(json.dumps({"records": [
            {"handle": "Frank", "problem": "Demo.R8.H1", "pr": 90, "points": 1}]}))
        self.solved = self.root / "solved.json"
        self.solved.write_text(json.dumps({"count": 2, "solved": [
            {"problem_id": "Demo.R9.H1", "handle": "Grace", "pr_url": "https://github.com/o/r/pull/80", "points": 6},
            {"problem_id": "Other", "handle": "zed", "pr_url": "https://github.com/o/r/pull/109", "points": 2}]}))
        self.ledger = self.root / "ledger.jsonl"
        self.ledger.write_text(json.dumps({"pr": 101, "path": "proofs/Demo.R4.H1.lean", "kind": "new", "handle": "alice", "merged_at": "2026-11-29T01:00:00Z"}) + "\n")
        self.write(LINES)

    def write(self, lines):
        self.input = self.root / "in.tsv"
        self.input.write_text("\n".join([HEADER, *lines]) + "\n")
        self.sha = hashlib.sha256(self.input.read_bytes()).hexdigest()

    def run_tool(self, *extra, env=None):
        out = io.StringIO()
        with mock.patch.dict(os.environ, env or {}, clear=False), contextlib.redirect_stdout(out):
            if not env:
                os.environ.pop(cap.SWITCH, None)
            code = cap.main([str(self.input), "--sha256", self.sha, "--root", str(self.root),
                             "--credited", str(self.solved), "--ledger", str(self.ledger), *extra])
        return code, out.getvalue()

    def test_dry_run_prints_totals_and_every_skip_and_writes_nothing(self):
        code, out = self.run_tool()
        self.assertEqual(code, 0)
        self.assertIn("alice\t2\t19\t0\t0", out)
        self.assertIn("total: 5 credited, 33 points; 1 held, 5 points; 9 skipped (skipped: shorter 0)", out)
        for reason in ("mode hold refused for a cap-forgotten line", "dup group g1: its earliest line (line 4) pays", "repeats a (step, account)",
                       "already compensated on main", "already credited to the account (6 points)",
                       "bad merged_at", "bad step id", "bad points",
                       "bad mode", "6 fields"):
            self.assertIn(reason, out)
        self.assertIn("dry run: nothing written", out)
        self.assertEqual(sorted(p.name for p in (self.root / "content/compensation").iterdir()),
                         ["filed-early-example.json"])

    def test_apply_needs_the_switch_and_an_id(self):
        with self.assertRaises(SystemExit) as got:
            self.run_tool("--apply", "--id", "x")
        self.assertIn("OMA_CAP_CREDIT=1", str(got.exception))
        with self.assertRaises(SystemExit) as got:
            self.run_tool("--apply", env={cap.SWITCH: "1"})
        self.assertIn("--id", str(got.exception))
        with self.assertRaises(SystemExit) as got, mock.patch.dict(os.environ, {cap.SWITCH: "1"}):   # never without the site's credits
            cap.main([str(self.input), "--sha256", self.sha, "--root", str(self.root), "--apply", "--id", "x"])
        self.assertIn("--credited", str(got.exception))
        with self.assertRaises(SystemExit) as got, mock.patch.dict(os.environ, {cap.SWITCH: "1"}):   # never without the ledger
            cap.main([str(self.input), "--sha256", self.sha, "--root", str(self.root), "--credited", str(self.solved), "--apply", "--id", "x"])
        self.assertIn("--ledger", str(got.exception))
        with self.assertRaises(SystemExit):
            self.run_tool("--apply", "--id", "x", env={cap.SWITCH: "yes"})
        self.assertFalse((self.root / "content/compensation/cap-forgotten-x.json").exists())

    def test_a_list_that_is_not_the_reviewed_one_is_refused(self):
        self.sha = "0" * 64
        with self.assertRaises(SystemExit) as got:
            self.run_tool()
        self.assertIn("nothing done", str(got.exception))
        self.write(LINES)
        self.input.write_text("step\taccount\n" + "\n".join(LINES))
        self.sha = hashlib.sha256(self.input.read_bytes()).hexdigest()
        with self.assertRaises(SystemExit) as got:
            self.run_tool()
        self.assertIn("header", str(got.exception))

    def test_apply_writes_valid_additive_records_dated_at_the_merge_and_never_overwrites(self):
        code, out = self.run_tool("--apply", "--id", "2026-12-26", env={cap.SWITCH: "1"})
        self.assertEqual(code, 0)
        target = self.root / "content/compensation/cap-forgotten-2026-12-26.json"
        body = json.loads(target.read_text())
        self.assertEqual(body["kind"], "cap-forgotten")
        self.assertEqual(body["rate"], 1)
        self.assertIn("100% of the step's rule points", body["points"])
        self.assertEqual(body["source_sha256"], self.sha)
        self.assertEqual(body["decided"], "")
        self.assertEqual([(r["handle"], r["problem"], r["pr"], r["points"]) for r in body["records"]],
                         [("alice", "Demo.R4.H1", 101, 12), ("carol", "Demo.R5.H1", 103, 5), ("alice", "Demo.R6.H1", 105, 7), ("erin", "Demo.R7.H1", 101, 3),
                          ("heidi", "Demo.R9.H2", 109, 6)])
        for r in body["records"]:
            self.assertEqual((r["landed_pr"], r["kind"]), (r["pr"], "cap-forgotten"))
            self.assertRegex(r["added_on"], r"^\d{4}-\d{2}-\d{2}$")   # (dated the day it is written)
            self.assertEqual(r["at"], r["landed_at"])
        self.assertEqual(body["records"][0]["at"], "2026-11-29T01:00:00Z")
        self.assertNotIn("held", body, "held lines are listed in the dry run only, never written")
        self.assertIn("lib/compensation.ts reads it by itself", out)
        before = target.read_bytes()
        with self.assertRaises(SystemExit) as got:
            self.run_tool("--apply", "--id", "2026-12-26", env={cap.SWITCH: "1"})
        self.assertIn("exists", str(got.exception))
        self.assertEqual(target.read_bytes(), before)
        # applied again with a new id, everything already written is now skipped as compensated on main
        code, out = self.run_tool("--apply", "--id", "again", env={cap.SWITCH: "1"})
        again = json.loads((self.root / "content/compensation/cap-forgotten-again.json").read_text())
        self.assertEqual(again["records"], [])

    def test_without_a_credited_list_only_main_is_checked(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            cap.main([str(self.input), "--sha256", self.sha, "--root", str(self.root)])
        self.assertIn("total: 6 credited, 39 points; 1 held", out.getvalue())


    def test_wrongly_rejected_lines_with_filed_at_and_published_pr(self):
        header = HEADER + "\tfiled_at\tpublished_pr"
        self.input.write_text("\n".join([header,
            "Demo.R9.H1\tjudy\t70\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T20:00:00Z\t80",   # extra: grace has it
            "Demo.R9.H1\tgrace\t71\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T21:00:00Z\t80",  # skip: same pair
            "Demo.R10.H1\tkim\t120\t2026-11-29T09:00:00Z\t4\tpay\t\t\t",                     # plain cap-forgotten
            "Demo.R10.H2\tkim\t121\t2026-11-29T09:00:00Z\t4\tpay\t\t2026-11-30T00:00:00Z\t",   # skip: filed after merge
            "Demo.R10.H3\tkim\t122\t2026-11-29T09:00:00Z\t4\tpay\t\t\t100",                  # skip: published earlier
            "Demo.R10.H4\tkim\t123\t2099-01-01T00:00:00Z\t4\tpay\t\t\t",                     # skip: future
        ]) + "\n")
        self.sha = hashlib.sha256(self.input.read_bytes()).hexdigest()
        code, out = self.run_tool()
        self.assertIn("additive to another account's credit of the same step: 1 lines, 6 extra points", out)
        self.assertIn("also line 2: #70 Demo.R9.H1 judy: 6 points", out)
        for reason in ("already credited to the account (6 points)", "bad filed_at", "bad published_pr", "bad merged_at"):
            self.assertIn(reason, out)
        # an earlier filer's record is dated when it was filed (a week already shown): never written in a cap-forgotten file
        with self.assertRaises(SystemExit) as got:
            self.run_tool("--apply", "--id", "rejected", env={cap.SWITCH: "1"})
        self.assertIn("cap-forgotten records only", str(got.exception))
        self.assertFalse((self.root / "content/compensation/cap-forgotten-rejected.json").exists())

    def test_ledger_checks_receipts_times_and_wrong_files(self):
        L = lambda *es: self.ledger.write_text("\n".join(json.dumps(e) for e in es) + "\n")
        e = lambda pr, h, at, kind="proof": {"pr": pr, "path": "proofs/Demo.R4.H1.lean", "kind": kind, "handle": h, "merged_at": at}
        row = lambda pr, acct, at: dict(step="Demo.R4.H1", account=acct, pr=pr, at=cap.parse_time(at), published=None)
        L(e(100, "ann", "2026-11-29T01:00:00Z"))
        idx = cap.ledger_index(str(self.ledger))
        self.assertIsNotNone(cap.shorter(row("receipt:4512", "bob", "2026-11-29T02:00:00Z"), idx), "a receipt after another account's first proof")
        L(e(100, "ann", "2026-11-29T01:00:00Z"))
        idx = cap.ledger_index(str(self.ledger))
        self.assertIsNotNone(cap.shorter(row(101, "bob", "2026-11-29T01:00:00.500Z"), idx), "half a second later, other format")
        self.assertIsNotNone(cap.shorter(row(101, "bob", "2026-11-29T01:00:00Z"), idx), "same second, higher pull request")
        self.assertIsNone(cap.shorter(row(99, "bob", "2026-11-29T01:00:00Z"), idx), "same second, lower pull request: first")
        self.ledger.write_text(json.dumps({"count": 1, "solved": [{"problem_id": "Demo.R4.H1"}]}))
        with self.assertRaises(SystemExit):
            cap.ledger_index(str(self.ledger))

    def test_a_group_with_a_line_already_credited_is_paid_once(self):
        rows = [dict(line=2, step="Demo.R5.H1", account="ann", pr=10, at=cap.parse_time("2026-11-29T01:00:00Z"), published=None, mode="pay", dup="D0001", points=5),
                dict(line=3, step="Demo.R6.H1", account="bob", pr=11, at=cap.parse_time("2026-11-29T02:00:00Z"), published=None, mode="pay", dup="D0001", points=5)]
        pay, held, skips = cap.plan(rows, ({}, {}), ({("Demo.R6.H1", "bob"): 5}, {}))
        self.assertEqual(pay, [])
        self.assertEqual([r["line"] for r, _ in held], [2])

    def test_a_group_whose_credited_line_is_skipped_for_another_reason_is_still_paid_once(self):
        rows = [dict(line=2, step="Demo.R5.H1", account="ann", pr=10, at=cap.parse_time("2026-11-29T01:00:00Z"), published=None, mode="pay", dup="D0001", points=5),
                dict(line=3, step="Demo.R6.H1", account="bob", pr=11, at=cap.parse_time("2026-11-29T02:00:00Z"), published=None, mode="pay", dup="D0001", points=5)]
        ledger = {"proofs/Demo.R6.H1.lean": [(cap.parse_time("2026-11-29T00:30:00Z"), 9, "carol", "proof")]}
        pay, held, skips = cap.plan(rows, ({}, {}), ({("Demo.R6.H1", "carol"): 5}, {}), ledger=ledger)
        self.assertEqual(pay, [])
        self.assertEqual([r["line"] for r, _ in held], [2])

    def test_a_held_line_added_later_once_released_is_written_once(self):
        # first run: bob's line is on hold (its tree open), left out; alice's is paid
        self.write(["Demo.R4.H1\talice\t101\t2026-11-29T01:00:00Z\t12\tpay\t",
                    "Demo.R4.H2\tbob\t102\t2026-11-29T02:00:00Z\t8\thold\t"])
        self.run_tool("--apply", "--id", "first", env={cap.SWITCH: "1"})
        first = json.loads((self.root / "content/compensation/cap-forgotten-first.json").read_text())["records"]
        self.assertEqual([(r["problem"], r["handle"]) for r in first], [("Demo.R4.H1", "alice")])
        # later: the tree is released, the same list again with bob's line as pay: only bob's line is written
        self.write(["Demo.R4.H1\talice\t101\t2026-11-29T01:00:00Z\t12\tpay\t",
                    "Demo.R4.H2\tbob\t102\t2026-11-29T02:00:00Z\t8\tpay\t"])
        code, out = self.run_tool("--apply", "--id", "later", env={cap.SWITCH: "1"})
        self.assertIn("already compensated on main", out)
        later = json.loads((self.root / "content/compensation/cap-forgotten-later.json").read_text())["records"]
        self.assertEqual([(r["problem"], r["handle"]) for r in later], [("Demo.R4.H2", "bob")])
        # a third run writes nothing new for either
        code, out = self.run_tool()
        self.assertIn("total: 0 credited", out)

    def test_fails_closed_on_a_wrong_root_or_a_file_that_is_not_utf8(self):
        with self.assertRaises(SystemExit) as got:
            cap.main([str(self.input), "--sha256", self.sha, "--root", str(self.root / "nowhere")])
        self.assertIn("wrong --root", str(got.exception))
        self.input.write_bytes(HEADER.encode() + b"\n\xff\xfe\n")
        self.sha = hashlib.sha256(self.input.read_bytes()).hexdigest()
        with self.assertRaises(SystemExit) as got:
            self.run_tool()
        self.assertIn("not UTF-8", str(got.exception))

    def test_never_writes_through_a_link(self):
        target = self.root / "content/compensation/cap-forgotten-x.json"
        target.symlink_to(self.root / "elsewhere.json")   # dangling
        with self.assertRaises(SystemExit):
            self.run_tool("--apply", "--id", "x", env={cap.SWITCH: "1"})
        self.assertFalse((self.root / "elsewhere.json").exists())

    def test_a_dup_group_with_a_skipped_or_malformed_member_stays_held(self):
        self.write(["Demo.R8.H1\tcarol\t103\t2026-11-29T03:00:00Z\t5\tpay\tg1",     # skipped: compensated on main
                    "Demo.R8.H1\tdave\t104\t2026-11-29T03:30:00Z\t5\tpay\tg1",
                    "Demo.R5.H1\terin\t105\t2026-11-29\t5\tpay\tg2",                # malformed
                    "Demo.R5.H1\tfay\t106\t2026-11-29T03:30:00Z\t5\tpay\tg2"])
        (self.root / "content/compensation/filed-early-example.json").write_text(json.dumps({"records": [
            {"handle": "carol", "problem": "Demo.R8.H1", "pr": 103, "points": 5}]}))
        code, out = self.run_tool()
        self.assertIn("total: 0 credited, 0 points; 2 held", out)

    def test_a_cap_forgotten_line_for_a_step_the_site_credits_is_skipped(self):
        # the step is registered (the site credits it to grace): another account's line without published_pr is not
        # a proof the cap left unpaid
        self.write(["Demo.R9.H1\tjudy\t130\t2026-11-29T07:00:00Z\t6\tpay\t"])
        code, out = self.run_tool()
        self.assertIn("step credited on the site (registered)", out)
        self.assertIn("total: 0 credited", out)

    def test_receipts_and_shared_batch_pull_requests_are_keyed_by_step_and_account(self):
        # 26 Dec (Guillaume): 57 lines named receipt:<n> (site-lane landings, no pull request) and 62 shared one batch PR
        self.write(["Demo.R4.H1\talice\treceipt:4512\t2026-11-29T01:00:00Z\t5\tpay\t",
                    "Demo.R4.H2\talice\treceipt:4513\t2026-11-29T01:00:00Z\t5\tpay\t",
                    "Demo.R4.H1\talice\treceipt:4514\t2026-11-29T01:00:00Z\t5\tpay\t",     # skip: same (step, account)
                    "Demo.R5.H1\tbob\t300\t2026-11-29T02:00:00Z\t4\tpay\t",
                    "Demo.R5.H2\tbob\t300\t2026-11-29T02:00:00Z\t4\tpay\t",                # same batch PR, another step
                    "Demo.R5.H3\tcarl\t300\t2026-11-29T02:00:00Z\t4\tpay\t",               # same batch PR, another account
                    "Demo.R5.H4\tcarl\treceipt:0\t2026-11-29T02:00:00Z\t4\tpay\t",         # skip: not a receipt
                    "Demo.R5.H4\tcarl\treceipt:7x\t2026-11-29T02:00:00Z\t4\tpay\t"])       # skip: not a receipt
        code, out = self.run_tool("--apply", "--id", "receipts", env={cap.SWITCH: "1"})
        self.assertIn("total: 5 credited, 22 points; 0 held, 0 points; 3 skipped", out)
        self.assertIn("skip line 4: receipt:4514 Demo.R4.H1 alice: repeats a (step, account)", out)
        self.assertIn("bad pull request (a number, or receipt:<seq>)", out)
        body = json.loads((self.root / "content/compensation/cap-forgotten-receipts.json").read_text())
        self.assertEqual([(r["handle"], r["problem"], r["pr"], r["landed_pr"]) for r in body["records"]], [
            ("alice", "Demo.R4.H1", "receipt:4512", "receipt:4512"), ("alice", "Demo.R4.H2", "receipt:4513", "receipt:4513"),
            ("bob", "Demo.R5.H1", 300, 300), ("bob", "Demo.R5.H2", 300, 300), ("carl", "Demo.R5.H3", 300, 300)])
        # applied again: every (step, account) is now compensated on main, the shared pull request is no reason by itself
        code, out = self.run_tool("--id", "x")
        self.assertIn("total: 0 credited", out)
        self.assertEqual(out.count("already compensated on main"), 6)   # (the repeated (step, account) too)

    def test_an_earlier_filers_line_still_counts_once_per_pull_request(self):
        (self.root / "content/compensation/cap-forgotten-old.json").write_text(json.dumps({"records": [
            {"handle": "lee", "problem": "Demo.R11.H1", "pr": 300, "landed_pr": 300, "points": 3, "kind": "cap-forgotten"}]}))
        header = HEADER + "\tfiled_at\tpublished_pr"
        self.input.write_text("\n".join([header,
            "Demo.R12.H1\tmia\t90\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T20:00:00Z\t95",    # skip: #90 compensated on main
            "Demo.R12.H2\tmia\t109\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T20:00:00Z\t150",  # skip: #109 credited
            "Demo.R12.H3\tmia\t130\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T20:00:00Z\t150",  # credited
            "Demo.R12.H4\tnia\t130\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T20:00:00Z\t150",  # skip: repeats #130
            "Demo.R12.H5\tmia\t300\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T20:00:00Z\t310",  # credited: #300 is cap-forgotten only
            "Demo.R11.H2\tlee\t300\t2026-11-29T07:00:00Z\t3\tpay\t\t\t",                       # credited: another step of #300
            "Demo.R12.H6\tmia\treceipt:77\t2026-11-29T07:00:00Z\t6\tpay\t\t2026-11-28T20:00:00Z\t150",  # skip: receipt + published
        ]) + "\n")
        self.sha = hashlib.sha256(self.input.read_bytes()).hexdigest()
        code, out = self.run_tool()
        self.assertIn("total: 3 credited, 15 points; 0 held, 0 points; 4 skipped", out)
        for reason in ("already compensated on main", "pull request already credited (2 points)", "repeats the pull request",
                       "a wrongly rejected proof names its own pull request (a number)"):
            self.assertIn(reason, out)


if __name__ == "__main__":
    unittest.main()


class Checks2(unittest.TestCase):
    """The independent check of 26 Dec: replacements, another account's first proof, identical groups."""
    setUp, write, run_tool = CapCredit.setUp, CapCredit.write, CapCredit.run_tool

    def test_shorter_and_another_accounts_first_proof_are_skipped_and_counted(self):
        self.ledger.write_text("\n".join(json.dumps(e) for e in [
            {"pr": 201, "path": "proofs/Demo.R5.H2.lean", "kind": "shorter", "handle": "kim", "merged_at": "2026-11-29T09:00:00Z"},
            {"pr": 150, "path": "proofs/Demo.R5.H3.lean", "kind": "new", "handle": "lee", "merged_at": "2026-11-29T01:00:00Z"},
            {"pr": 202, "path": "proofs/Demo.R5.H3.lean", "kind": "new", "handle": "kim", "merged_at": "2026-11-29T09:30:00Z"},
            {"pr": 203, "path": "proofs/Demo.R5.H4.lean", "kind": "new", "handle": "kim", "merged_at": "2026-11-29T09:40:00Z"}]) + "\n")
        self.write(["Demo.R5.H2\tkim\t201\t2026-11-29T09:00:00Z\t5\tpay\t",     # a replacement
                    "Demo.R5.H3\tkim\t202\t2026-11-29T09:30:00Z\t5\tpay\t",     # lee proved it first
                    "Demo.R5.H4\tkim\t203\t2026-11-29T09:40:00Z\t5\tpay\t"])    # kim's own first proof
        code, out = self.run_tool()
        self.assertIn("total: 1 credited, 5 points; 0 held, 0 points; 2 skipped (skipped: shorter 2)", out)
        self.assertIn("ledger kind shorter", out)
        self.assertIn("first proof is another account's (#150)", out)

    def test_c_groups_are_skipped_and_d_groups_pay_their_earliest_line(self):
        self.write(["Demo.R5.H2\tkim\t301\t2026-11-29T09:00:00Z\t5\tpay\tC001",
                    "Demo.R5.H3\tlee\t303\t2026-11-29T10:00:00Z\t4\tpay\tD001",
                    "Demo.R6.H3\tmay\t302\t2026-11-29T08:00:00Z\t4\tpay\tD001",
                    "Demo.R7.H3\tned\t304\t2026-11-29T11:00:00Z\t4\tpay\tD001"])
        code, out = self.run_tool()
        self.assertIn("total: 1 credited, 4 points; 2 held, 8 points; 1 skipped", out)
        self.assertIn("may\t1\t4\t0\t0", out)
        self.assertIn("an identical step is already credited", out)
