"""tools/escrow_store_frozen.py: the frozen list is the store's reductions minus the ledger's; fails closed; the plan
check accepts only a primary-key index scan of oma_reductions under a Limit. Data are EXAMPLES.
Run: python3 -m unittest tests/test_escrow_store_frozen.py"""
import json, os, sys, tempfile, unittest
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
import escrow_store_frozen as T  # noqa: E402


def write(d, name, text):
    p = os.path.join(d, name)
    with open(p, "w") as f:
        f.write(text)
    return p


class Frozen(unittest.TestCase):
    def test_make(self):
        with tempfile.TemporaryDirectory() as d:
            reg = write(d, "r.csv", "id,n_total\nDemo.R1,3\nDemo.R2,3\nDemo.R1.H2.R1,3\n")
            led = write(d, "l.jsonl", json.dumps({"path": "reductions/Demo.R1.lean"}) + "\n" + json.dumps({"path": "proofs/Demo.R1.H1.lean"}) + "\n")
            out = T.frozen(T.load_registered(reg), T.load_ledger(led), "2026-12-28T00:00:00Z")
            self.assertEqual(out, {"from": "2026-12-28T00:00:00Z", "ids": ["Demo.R1.H2.R1", "Demo.R2"]})
            shard = write(d, "s.json", json.dumps({"v": "x", "list": [{"path": "reductions/Demo.R2.lean"}]}))
            self.assertEqual(T.load_ledger(shard), {"Demo.R2"})

    def test_fails_closed(self):
        with tempfile.TemporaryDirectory() as d:
            led_empty = write(d, "e.jsonl", json.dumps({"path": "proofs/X.lean"}) + "\n")
            with self.assertRaises(T.ScanError) as c: T.load_ledger(led_empty)
            self.assertEqual(c.exception.code, "ledger_unreadable")
            with self.assertRaises(T.ScanError) as c: T.frozen({"A.R1"}, {"A.R1"}, "2026-12-28")
            self.assertEqual(c.exception.code, "list_empty")
            with self.assertRaises(T.ScanError) as c: T.frozen({"A.R1"}, set(), "soon")
            self.assertEqual(c.exception.code, "from_invalid")
            cut = write(d, "c.csv", "id,n_total\nA.R1,2\n")
            with self.assertRaises(T.ScanError) as c: T.load_registered(cut)
            self.assertEqual(c.exception.code, "registered_partial")

    def test_sql_read_only_bounded(self):
        self.assertTrue(T.SQL.startswith("SET TRANSACTION READ ONLY;"))
        self.assertIn("ORDER BY r.id LIMIT", T.SQL)
        self.assertNotRegex(T.SQL.upper(), r"\b(INSERT|UPDATE|DELETE|CREATE|ALTER|DROP)\b")

    def test_plan(self):
        good = [{"Plan": {"Node Type": "Limit", "Plans": [{"Node Type": "WindowAgg", "Plans": [
            {"Node Type": "Index Only Scan", "Relation Name": "oma_reductions", "Index Name": "oma_reductions_pkey"}]}]}}]
        self.assertEqual(T.check_plan(good), ["Limit", "WindowAgg", "Index Only Scan"])
        seq = [{"Plan": {"Node Type": "Limit", "Plans": [{"Node Type": "Sort", "Plans": [{"Node Type": "Seq Scan", "Relation Name": "oma_reductions"}]}]}}]
        nolimit = [{"Plan": {"Node Type": "Index Only Scan", "Relation Name": "oma_reductions", "Index Name": "oma_reductions_pkey"}}]
        for bad in (seq, nolimit, {"x": 1}):
            with self.assertRaises(T.ScanError):
                T.check_plan(bad)


if __name__ == "__main__":
    unittest.main()
