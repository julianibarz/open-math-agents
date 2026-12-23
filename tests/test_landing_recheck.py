"""Exact-parent mirror rechecks, without sockets, checkout, or Lean compilation."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BASE = ("tools/lint.py", "tools/landing_recheck.py", "tools/prooflen.py", "data/problem_twins.json")


class LandingRecheck(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name, "repo")
        self.repo.mkdir()
        self.env = {**os.environ, "GIT_AUTHOR_NAME": "test", "GIT_AUTHOR_EMAIL": "test@example.test",
                    "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@example.test"}
        self.git("init", "-q", "--bare")
        self.files = {path: (ROOT / path).read_bytes() for path in BASE}
        self.base = self.commit()

    def git(self, *args, data=None):
        return subprocess.check_output(["git", "-C", str(self.repo), *args], input=data, env=self.env).decode().strip()

    def blob(self, data):
        return self.git("hash-object", "-w", "--stdin", data=data)

    def commit(self, parent=None):
        # Construct a small fixture tree by plumbing; never touch the user's index.
        tree = {}
        for path, data in self.files.items():
            node = tree
            *parts, name = path.split("/")
            for part in parts:
                node = node.setdefault(part, {})
            mode = "100755" if path in BASE and (ROOT / path).stat().st_mode & 0o111 else "100644"
            node[name] = (mode, self.blob(data))

        def write(node):
            lines = []
            for name, value in node.items():
                kind, oid = ("040000 tree", write(value)) if isinstance(value, dict) else (value[0] + " blob", value[1])
                lines.append(f"{kind} {oid}\t{name}\n")
            return self.git("mktree", data="".join(lines).encode())

        return self.git("commit-tree", write(tree), *(["-p", parent] if parent else []), data=b"fixture\n")

    def check(self, main, path, source=b"candidate"):
        rows = Path(self.tmp.name, "rows.json")
        rows.write_text(json.dumps([{"index": 0, "path": path, "blob": self.blob(source)}]))
        return subprocess.run([sys.executable, "-I", str(ROOT / "tools/landing_recheck.py"),
                               str(self.repo), main, str(rows)], capture_output=True, text=True)

    def reason(self, main, path, source=b"candidate"):
        result = self.check(main, path, source)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)[0]["reason"]

    def test_twin_reduction_and_proof_rechecked_on_exact_new_parent(self):
        for path, proof in (("proofs/oeis-a212210.lean", "proofs/oeis-a212211.lean"),
                            ("reductions/demo.R1.lean", "proofs/demo.lean"),
                            ("proofs/demo.lean", "proofs/demo.lean"),
                            ("proofs/demo.R1.H1.lean", "proofs/demo.lean")):
            with self.subTest(path=path):
                self.assertIsNone(self.reason(self.base, path))
                self.files[proof] = b"short"
                live = self.commit(self.base)
                self.assertTrue(self.reason(live, path).startswith("already_proved:"))
                # HEAD and a prior check are irrelevant: the exact parent determines the result.
                self.git("update-ref", "refs/heads/main", live)
                self.assertIsNone(self.reason(self.base, path))
                del self.files[proof]

    def test_same_shortest_proof_rule_including_comments_and_unused_code(self):
        self.files["proofs/demo.lean"] = b"theorem OMA.solution : True := by exact True.intro\n"
        live = self.commit(self.base)
        noisy = b"-- longer comment\n" + self.files["proofs/demo.lean"]
        self.assertIn("not at least 5% and 20 characters shorter", self.reason(live, "proofs/demo.lean", noisy))
        self.files["proofs/demo.lean"] = b"theorem OMA.solution : True := by " + b"exact " * 20 + b"True.intro"
        live = self.commit(live)
        self.assertIsNone(self.reason(live, "proofs/demo.lean", b"theorem OMA.solution : True := by trivial"))

    def test_exact_main_rules_and_twin_data_are_used(self):
        self.files["data/problem_twins.json"] = b'[["alpha", "beta"]]'
        self.files["proofs/beta.lean"] = b"short"
        live = self.commit(self.base)
        self.assertEqual(self.reason(live, "proofs/alpha.lean"), "already_proved:twin beta is on main")
        # Even the normalization code must be from main, not the runner's checkout.
        self.files["tools/prooflen.py"] = b"def canonicalize(x): return x\ndef shorter(old, new): return False\n"
        self.files["proofs/demo.lean"] = b"x" * 500
        live = self.commit(live)
        self.assertIn("already_proved:", self.reason(live, "proofs/demo.lean", b"x"))

    def test_missing_or_unreadable_base_fails_closed(self):
        for path in BASE:
            with self.subTest(path=path):
                saved = self.files.pop(path)
                result = self.check(self.commit(self.base), "proofs/demo.lean")
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.files[path] = saved

    def test_changed_parent_replans_then_requeues_the_acceptance_without_landing(self):
        self.files["proofs/oeis-a212211.lean"] = b"short"
        live = self.commit(self.base)
        blob = self.blob(b"candidate")
        source = (ROOT / "tools/accept_mirror.sh").read_text()

        def function(name):
            start = source.index(name + "() {")
            return source[start:source.index("\n}", start) + 2] + "\n"

        helpers = source[source.index("declare -A ACCEPTANCE=()"):source.index("# One round's rows:")]
        script = 'set -euo pipefail\n' + helpers + function("recheck_on_live") + function("plan_on_live") + r'''
G=(git -C "$WS"); SEQ=(40); PATHS=(proofs/oeis-a212210.lean); BLOB=("$BLOB_ID")
declare -A RECOVERED=() RECOVERY_UNKNOWN=()
BOT_NAME=test; BOT_EMAIL=test@example.test
ACCEPTANCE[40]='{"seq":40,"claim":"claim0001","hzKeyId":"production","hzSeq":1712,"acceptedAt":"now"}'
log() { :; }
recover_landings() { :; }
basis_on_live() { :; }
basis_batch() { :; }
message() { echo '[site] fixture'; }
queue_api() { echo "$1" >> "$BC/reports"; }
REPORT_FAILED=0
touch "$BC/mirror.skip"
LIVE=$BASE
plan_on_live
[[ ${ADD[*]} == 0 && -n $C ]]
LIVE=$NEW_MAIN
plan_on_live
[[ ${#ADD[@]} == 0 && ${HELD[*]} == 0 && -z $C ]]
reason=$(skip_reason 40 "$BLOB_ID")
[[ $reason == already_proved:* ]]
requeue_note 40 "$reason"
report_requeued
'''
        result = subprocess.run(["bash"], input=script, capture_output=True, text=True, env={
            **self.env, "ROOT": str(ROOT), "BC": self.tmp.name, "WS": str(self.repo),
            "BLOB_ID": blob, "BASE": self.base, "NEW_MAIN": live})
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(Path(self.tmp.name, "reports").read_text())
        self.assertEqual(report["seqs"], [40])
        self.assertEqual(report["acceptances"][0]["hzSeq"], 1712)
        self.assertEqual(report["reason"], "already_proved:twin oeis-a212211 is on main")


if __name__ == "__main__":
    unittest.main()
