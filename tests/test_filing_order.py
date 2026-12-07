"""Filing order in the merger (tools/filing_order.py, tools/verdict_one.sh): an accepted single-file pull request waits
while an earlier open pull request or batch from another author has the same file (issue #219053: fresh pull requests
that checked quickly were merged ahead of earlier submissions still waiting, and took the first solve).

Unit tests of refresh/check, then verdict_one.sh end to end with the harness of test_site_receipt_yield.py (gh stubbed;
the contents read says whether the earlier head has the file)."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
TOOL = REPO / "tools/filing_order.py"
spec = importlib.util.spec_from_file_location("site_yield_harness", REPO / "tests/test_site_receipt_yield.py")
harness = importlib.util.module_from_spec(spec)
spec.loader.exec_module(harness)

H = lambda i: f"{i:040x}"   # a head
T0 = int(__import__("time").time()) // 60 * 60   # a listing time (unix): now, so the 120-hour bound is not passed


def iso(t):
    return subprocess.check_output(["date", "-u", "-d", f"@{t}", "+%Y-%m-%dT%H:%M:%SZ"], text=True).strip()


def pr(n, by, title, head, created):
    return {"number": n, "title": title, "head": head, "by": by, "created_at": iso(created)}


class Filing:
    """A filing directory and the listings fed to refresh."""

    def __init__(self, root):
        self.dir = root / "filing"
        self.work = root / "listing"
        self.work.mkdir(parents=True, exist_ok=True)

    def refresh(self, rows, at, rejected=(), batches=None):
        (self.work / "open_all.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
        (self.work / "st_rejected.json").write_text(json.dumps({str(n): True for n in rejected}))
        q = "-"
        if batches is not None:   # {number: [paths]}: list_open_batches' output
            q = str(self.work / "batches.txt")
            Path(q).write_text("".join(f"{n} someone 2026-12-01T00:00:00Z\n" for n in batches))
            Path(q + ".paths").write_text("".join(f"{n}\t{p}\n" for n, ps in batches.items() for p in ps))
        subprocess.run([sys.executable, "-I", TOOL, "refresh", self.dir, self.work / "open_all.jsonl",
                        self.work / "st_rejected.json", str(at), q], check=True, capture_output=True)

    def check(self, path, author, n, head, now, env=None):
        r = subprocess.run([sys.executable, "-I", TOOL, "check", self.dir, path, author, str(n), head, str(now)],
                           check=True, capture_output=True, text=True, env={**os.environ, **(env or {})})
        return r.stdout.splitlines()

    def open(self):
        return json.loads((self.dir / "open.json").read_text())


class FilingOrderUnit(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.f = Filing(Path(t.name))

    def test_earlier_single_from_another_author_holds(self):
        rows = [pr(10, "bob", "proof: mo-9", H(10), T0 - 9000), pr(20, "alice", "mo-9", H(20), T0 - 600)]
        self.f.refresh(rows, T0, batches={})
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60),
                         [f"earlier 10 {H(10)} {iso(T0 - 9000)} single"])
        # the earlier one is not held by the later one, nor by itself
        self.assertEqual(self.f.check("proofs/mo-9.lean", "bob", 10, H(10), T0 + 60), ["clear"])
        # the same author: no wait (the author's own business); another file: no wait; case of the id ignored
        self.assertEqual(self.f.check("proofs/mo-9.lean", "BOB", 20, H(20), T0 + 60), ["clear"])
        self.assertEqual(self.f.check("proofs/mo-8.lean", "alice", 20, H(20), T0 + 60), ["clear"])
        rows[0]["title"] = "Proof: MO-9"
        self.f.refresh(rows, T0, batches={})
        self.assertEqual(len(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60)), 1)

    def test_rejected_or_closed_earlier_lets_go(self):
        rows = [pr(10, "bob", "mo-9", H(10), T0 - 9000), pr(20, "alice", "mo-9", H(20), T0 - 600)]
        self.f.refresh(rows, T0, rejected=[10], batches={})
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60), ["clear"])
        self.f.refresh(rows[1:], T0 + 900, batches={})   # closed or merged: no longer listed
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 960), ["clear"])

    def test_earlier_batch_listing_the_file_holds(self):
        rows = [pr(10, "bob", "[batch] 3 files: a, b", H(10), T0 - 90000), pr(20, "alice", "mo-9", H(20), T0 - 600)]
        self.f.refresh(rows, T0, batches={10: ["proofs/mo-9.lean", "proofs/mo-1.lean"]})
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60),
                         [f"earlier 10 {H(10)} {iso(T0 - 90000)} batch"])
        self.assertEqual(self.f.check("proofs/mo-2.lean", "alice", 20, H(20), T0 + 60), ["clear"])
        # the batch list cannot be read next time: the batches keep their files, batches_asof stays
        self.f.refresh(rows, T0 + 900)
        self.assertEqual(self.f.open()["batches_asof"], T0)
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 960)[0].split()[:2], ["earlier", "10"])

    def test_force_push_onto_an_old_pull_request_is_a_new_filing(self):
        # bob's old pull request #10 gets new content after alice filed #20: #20 was filed first
        self.f.refresh([pr(10, "bob", "mo-9", H(10), T0 - 90000)], T0 - 900, batches={})
        rows = [pr(10, "bob", "mo-9", H(11), T0 - 90000), pr(20, "alice", "mo-9", H(20), T0 - 600)]
        self.f.refresh(rows, T0, batches={})
        o = self.f.open()["prs"]
        self.assertEqual(o["10"]["filed"], T0)          # a head pushed since the last listing: this listing
        self.assertEqual(o["20"]["filed"], T0 - 600)    # opened since the last listing: its opening time
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60), ["clear"])
        self.assertEqual(self.f.check("proofs/mo-9.lean", "bob", 10, H(11), T0 + 60),
                         [f"earlier 20 {H(20)} {iso(T0 - 600)} single"])
        # a head seen before keeps its first sighting across listings
        self.f.refresh(rows, T0 + 900, batches={})
        self.assertEqual(self.f.open()["prs"]["10"]["filed"], T0)

    def test_no_saved_state_gives_the_benefit_of_the_doubt(self):
        rows = [pr(10, "bob", "mo-9", H(11), T0 - 90000)]
        self.f.refresh(rows, T0, batches={})
        self.assertEqual(self.f.open()["prs"]["10"]["filed"], T0 - 90000)

    def test_unlisted_head_or_old_listing_waits_then_goes(self):
        self.f.refresh([pr(10, "bob", "mo-9", H(10), T0 - 9000)], T0, batches={})
        # this pull request's head is not in the listing yet: wait for the next one
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60)[0].split()[0], "stale")
        # the listings have failed for two hours: go ahead (logged)
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 7201)[0].split()[0], "late")
        # no listing at all yet: wait
        self.assertEqual(Filing(self.f.dir.parent / "other").check("proofs/mo-9.lean", "a", 1, H(1), T0)[0].split()[0], "stale")

    def test_batches_never_listed_or_older_than_the_head(self):
        rows = [pr(20, "alice", "mo-9", H(20), T0 - 600)]
        self.f.refresh(rows, T0)                          # batch list never read
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60)[0].split()[0], "stale")
        self.f.refresh(rows, T0, batches={})
        self.f.refresh(rows + [pr(30, "carol", "mo-7", H(30), T0 + 100)], T0 + 900)   # batches still as of T0
        self.assertEqual(self.f.check("proofs/mo-7.lean", "carol", 30, H(30), T0 + 960)[0].split()[0], "stale")
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 960), ["clear"])

    def test_hold_is_bounded(self):
        rows = [pr(10, "bob", "mo-9", H(10), T0 - 121 * 3600), pr(20, "alice", "mo-9", H(20), T0 - 600)]
        self.f.refresh(rows, T0, batches={})
        self.assertEqual(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60), ["clear"])
        self.assertEqual(len(self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60, {"OMA_FILING_HOLD_HOURS": "200"})), 1)

    def test_oldest_first_and_same_time_by_number(self):
        rows = [pr(10, "bob", "mo-9", H(10), T0 - 500), pr(11, "carol", "[batch] 1 files", H(11), T0 - 900),
                pr(20, "alice", "mo-9", H(20), T0 - 500)]
        self.f.refresh(rows, T0, batches={11: ["proofs/mo-9.lean"]})
        out = [l.split()[1] for l in self.f.check("proofs/mo-9.lean", "alice", 20, H(20), T0 + 60)]
        self.assertEqual(out, ["11", "10"])   # 10 and 20 filed in the same second: the lower number first


class FilingOrderVerdict(unittest.TestCase):
    setUp_site = harness.SiteReceiptYieldTest.setUp
    git = harness.SiteReceiptYieldTest.git
    run_verdict = harness.SiteReceiptYieldTest.run_verdict
    assert_merged = harness.SiteReceiptYieldTest.assert_merged

    def setUp(self):
        self.setUp_site()
        gh = (self.bin / "gh").read_text().replace(
            '  *) exit 1 ;;',
            '  "api repos/example/test/contents/"*) h=${*##*ref=}; h=${h%% *}\n'
            '    if grep -qx "$h" "$HAS_FILE" 2>/dev/null; then echo file\n'
            '    elif grep -qx "$h" "$NO_FILE" 2>/dev/null; then echo "gh: Not Found (HTTP 404)" >&2; exit 1\n'
            '    else echo "gh: Server Error (HTTP 502)" >&2; exit 1; fi ;;\n'
            '  *) exit 1 ;;')
        (self.bin / "gh").write_text(gh)
        (self.source / ".github").mkdir()
        (self.source / ".github/merger-filing-order").write_text("on\n")
        self.git("add", ".")
        self.git("commit", "-qm", "filing order on")
        self.filing = Filing(self.root)
        (self.root / "has").write_text("")
        (self.root / "nofile").write_text("")

    def verdict(self, rows_before=(), batches=None, switch="on", has=(), nofile=(), list_me=True, rejected=()):
        # a first run builds the pull request (its head); the listing is then written; the second run decides
        self.run_verdict(switch=None, extra_env={"OMA_FILING_DIR": None})
        self.assert_merged()
        (self.slot / "base/tools/filing_order.py").write_text(TOOL.read_text())   # main's copy (the slot's checkout)
        rows = list(rows_before)
        if list_me:
            rows.append(pr(7, "alice", "proof: mo-9", self.head, T0 - 600))
        now = int(subprocess.check_output(["date", "+%s"], text=True))
        self.filing.refresh(rows, now - 60, rejected=rejected, batches={} if batches is None else batches)
        (self.root / "has").write_text("".join(h + "\n" for h in has))
        (self.root / "nofile").write_text("".join(h + "\n" for h in nofile))
        (self.slot / "base/.github/merger-filing-order").write_text(switch + "\n")
        return self.run_verdict(switch=None, fresh=False, extra_env={
            "OMA_FILING_DIR": str(self.filing.dir), "HAS_FILE": str(self.root / "has"), "NO_FILE": str(self.root / "nofile")})

    def assert_held(self, pattern, comment):
        self.assertTrue((self.slot / "order_hold.flag").exists(), self.out)
        self.assertNotIn("/merge", self.calls)
        self.assertNotIn("state=closed", self.calls)
        self.assertFalse((self.slot / "reason.txt").exists())
        self.assertRegex(self.out, r"(?m)^held: filing order")   # merger_loop.sh filing_hold_save keys on this
        self.assertRegex(self.out, pattern)
        self.assertEqual("/comments -f body=Waiting: an earlier open" in self.calls, comment, self.calls)

    def test_held_for_an_earlier_single_with_the_file(self):
        bob = pr(5, "bob", "proof: mo-9", H(5), T0 - 90000)
        self.verdict([bob], has=[H(5)])
        self.assert_held(r"earlier #5 \(single", comment=True)
        self.assertIn(f"contents/proofs/mo-9.lean?ref={H(5)}", self.calls)
        # asked again: still held, the comment is not repeated, the contents answer is kept (no second read)
        self.run_verdict(switch=None, fresh=False, extra_env={
            "OMA_FILING_DIR": str(self.filing.dir), "HAS_FILE": str(self.root / "has"), "NO_FILE": str(self.root / "nofile")})
        self.assert_held(r"earlier #5", comment=False)
        self.assertNotIn("contents/", self.calls)

    def test_earlier_head_without_the_file_holds_nothing(self):
        self.verdict([pr(5, "bob", "proof: mo-9", H(5), T0 - 90000)], nofile=[H(5)])
        self.assert_merged()

    def test_earlier_head_unreadable_holds_as_busy(self):
        self.verdict([pr(5, "bob", "proof: mo-9", H(5), T0 - 90000)])
        self.assert_held(r"could not be read", comment=False)

    def test_held_for_an_earlier_batch(self):
        self.verdict([pr(5, "bob", "[batch] 2 files: mo-9, mo-1", H(5), T0 - 90000)], batches={5: ["proofs/mo-9.lean"]}, has=[H(5)])
        self.assert_held(r"earlier #5 \(batch", comment=True)
        self.assertIn("an earlier open batch from another author (#5", self.calls)

    def test_rejected_earlier_or_later_or_own_lets_go(self):
        self.verdict([pr(5, "bob", "proof: mo-9", H(5), T0 - 90000)], has=[H(5)], rejected=[5])
        self.assert_merged()
        self.verdict([pr(9, "bob", "proof: mo-9", H(9), T0)], has=[H(9)])
        self.assert_merged()
        self.verdict([pr(5, "Alice", "proof: mo-9", H(5), T0 - 90000)], has=[H(5)])
        self.assert_merged()

    def test_head_not_listed_yet_waits(self):
        self.verdict([pr(5, "bob", "proof: mo-9", H(5), T0 - 90000)], has=[H(5)], list_me=False)
        self.assert_held(r"not known yet", comment=False)

    def test_switch_off_or_no_filing_dir(self):
        for switch in ("off", "", "on 1000000000"):
            with self.subTest(switch=switch):
                self.verdict([pr(5, "bob", "proof: mo-9", H(5), T0 - 90000)], has=[H(5)], switch=switch)
                self.assert_merged()
        self.verdict([pr(5, "bob", "proof: mo-9", H(5), T0 - 90000)], has=[H(5)])
        self.run_verdict(switch=None, fresh=False, extra_env={"OMA_FILING_DIR": None})
        self.assert_merged()

    def test_switch_file_on_main(self):
        self.assertEqual((REPO / ".github/merger-filing-order").read_text().split(), ["on"])


if __name__ == "__main__":
    unittest.main()
