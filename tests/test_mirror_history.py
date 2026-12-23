"""Bounded first-parent metadata parsing, without network or Git history fetches."""

import copy
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
LIVE, PARENT, BRANCH, ROOT_SHA = (c * 40 for c in "abcd")


def commit(key, parents=(), message="fixture", date="2026-12-23T00:00:00Z"):
    return {"sha": key, "parents": [{"sha": p} for p in parents],
            "commit": {"message": message, "committer": {"date": date}}}


class MirrorHistory(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.input = Path(self.tmp.name, "page.json")

    def run_helper(self, page, live=LIVE, raw=False):
        self.input.write_text(page if raw else json.dumps(page), encoding="utf-8")
        return subprocess.run([sys.executable, "-I", str(ROOT / "tools/mirror_history.py"), live,
                               str(self.input)], capture_output=True, text=True)

    def parsed(self, page, live=LIVE):
        result = self.run_helper(page, live)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def test_first_parent_order_ignores_merge_branch_order(self):
        page = [commit(BRANCH, [ROOT_SHA], "Prove something (#91)"),
                commit(LIVE, [PARENT], "[site] 1 files (claim m1)\n\nMirrored: 1 proofs/demo.lean abc"),
                commit(ROOT_SHA), commit(PARENT, [ROOT_SHA, BRANCH], "Merge something (#77)")]
        result = self.parsed(page)
        self.assertTrue(result["complete"])
        self.assertEqual([c["sha"] for c in result["commits"]], [LIVE, PARENT, ROOT_SHA])
        self.assertEqual(result["commits"][1]["parents"], [ROOT_SHA, BRANCH])
        self.assertEqual(result["commits"][0]["message"], page[1]["commit"]["message"])
        self.assertEqual(result["commits"][0]["time"], 1797984000)

    def test_page_boundary_is_not_proof_of_absence(self):
        result = self.parsed([commit(LIVE, [PARENT]), commit(BRANCH)])
        self.assertFalse(result["complete"])
        self.assertEqual([c["sha"] for c in result["commits"]], [LIVE])

    def cadence(self, parsed, *, now=1797984000, yielding=600, waits=0):
        history = Path(self.tmp.name, "mirror.history", LIVE + ".json")
        history.parent.mkdir(exist_ok=True)
        history.write_text(json.dumps(parsed))
        script = (ROOT / "tools/accept_mirror.sh").read_text()
        functions = script[script.index("merger_group() {"):script.index("# A lost push")]
        cap = next(line for line in script.splitlines() if line.startswith("yield_capped()"))
        return subprocess.run(["bash", "-c", '''
source "$1/tools/batch_lib.sh"
BC=$2; LIVE=$3; HISTORY_FILE=$BC/mirror.history/$LIVE.json
BATCH_PUSH_GAP=10; BATCH_MERGER_YIELD=$5; BATCH_MERGER_IDLE=1800
waits=$6; yield_t0=0; YCAP=600; now=$4
date() { echo "$now"; }
''' + cap + "\n" + functions + "\nmerger_history_ok", "cadence", str(ROOT),
                               self.tmp.name, LIVE, str(now), str(yielding), str(waits)],
                              capture_output=True, text=True)

    def test_branch_crowded_full_page_ages_out_for_cadence_only(self):
        # Ninety-eight side-branch commits displace main's older first parents.
        branches = [f"{i:040x}" for i in range(1, 99)]
        page = [commit(LIVE, [PARENT, branches[0]], "[batch] 98 files"),
                commit(PARENT, [ROOT_SHA])]
        page += [commit(key) for key in branches]
        parsed = self.parsed(page)
        self.assertEqual(len(parsed["commits"]), 2)
        self.assertFalse(parsed["complete"])
        self.assertEqual(self.cadence(parsed).returncode, 1)
        self.assertEqual(self.cadence(parsed, now=1797985799).returncode, 1)
        self.assertEqual(self.cadence(parsed, now=1797985800).returncode, 0)
        # Cadence expiry never turns the partial walk into recovery/absence evidence.
        self.assertFalse(parsed["complete"])
        self.assertNotIn(ROOT_SHA, [c["sha"] for c in parsed["commits"]])
        self.assertEqual(self.cadence(parsed, yielding=0).returncode, 0)
        self.assertEqual(self.cadence(parsed, waits=90).returncode, 0)

    def test_cadence_accepts_complete_walk_or_found_merger(self):
        complete = self.parsed([commit(LIVE)])
        self.assertEqual(self.cadence(complete).returncode, 0)
        partial = self.parsed([commit(LIVE, [PARENT, BRANCH], "Prove something (#91)")])
        self.assertFalse(partial["complete"])
        self.assertEqual(self.cadence(partial).returncode, 0)

    def test_maximum_page_can_end_at_a_boundary(self):
        keys = [f"{i:040x}" for i in range(1, 102)]
        page = [commit(keys[i], [keys[i + 1]]) for i in range(100)]
        result = self.parsed(page, keys[0])
        self.assertEqual(len(result["commits"]), 100)
        self.assertFalse(result["complete"])
        page.append(commit(keys[-1]))
        self.assertNotEqual(self.run_helper(page, keys[0]).returncode, 0)

    def test_timezone_offsets_are_normalized(self):
        result = self.parsed([commit(LIVE, date="2026-12-22T16:00:00-08:00")])
        self.assertEqual(result["commits"][0]["time"], 1797984000)

    def test_empty_commit_message_is_valid(self):
        self.assertEqual(self.parsed([commit(LIVE, message="")])["commits"][0]["message"], "")

    def test_bad_pages_fail_without_partial_output(self):
        valid = commit(LIVE, [PARENT])
        cases = [None, {}, [], [commit(PARENT)], [None], [valid, valid],
                 [commit(LIVE, [LIVE])], [commit(LIVE, [PARENT]), commit(PARENT, [LIVE])],
                 [commit("A" * 40)], [commit(LIVE, ["bad"])],
                 [commit(LIVE, message=None)], [commit(LIVE, message="bad\0message")],
                 [commit(LIVE, date="2026-12-23")], [commit(LIVE, date="2026-99-99T00:00:00Z")],
                 [commit(LIVE, date="2026-12-23T00:00:00")]]
        for field, value in (("commit", None), ("parents", None), ("parents", [None]),
                             ("parents", [{"sha": None}])):
            item = copy.deepcopy(valid)
            item[field] = value
            cases.append([item])
        for page in cases:
            with self.subTest(page=page):
                result = self.run_helper(page)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.assertIn("mirror history:", result.stderr)

    def test_invalid_json_and_live_fail_without_partial_output(self):
        for raw in ("<html>unavailable</html>", "[]\n{}", "{bad}"):
            result = self.run_helper(raw, raw=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
        result = self.run_helper([commit(LIVE)], live="not-a-sha")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")


class MirrorCreditRecovery(unittest.TestCase):
    """Production recovery/report functions against local Git, without sockets."""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.repo = self.base / "repo"
        self.repo.mkdir()
        self.env = {**os.environ, "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
                    "GIT_AUTHOR_NAME": "github-actions[bot]", "GIT_COMMITTER_NAME": "github-actions[bot]",
                    "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
                    "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com"}
        self.git("init", "-q")
        self.path = "proofs/example.lean"
        (self.repo / "proofs").mkdir()
        (self.repo / "base").write_text("base")
        self.git("add", "-A")
        self.git("commit", "-qm", "base")
        self.env_commit = self.git("rev-parse", "HEAD")
        self.content = "fixture signed bytes"
        self.sha = hashlib.sha256(self.content.encode()).hexdigest()
        self.blob = self.git("hash-object", "--stdin", input=self.content)
        self.source = (ROOT / "tools/accept_mirror.sh").read_text()
        self.identity = dict(seq=1, claim="claim0001", hzKeyId="production", hzSeq=1712, acceptedAt="2026-12-23T00:00:00Z")

    def git(self, *args, input=None):
        return subprocess.check_output(["git", "-C", str(self.repo), *args], env=self.env,
                                       input=input, text=True).strip()

    def make_landing(self, *, bot=True, change=True):
        (self.repo / self.path).write_text(self.content)
        self.git("add", "-A")
        if not change:
            self.git("commit", "-qm", "ordinary copy")
        message = f"[site] 1 files (claim m123)\n\nMirrored: 1 {self.path} {self.sha}\nLand-audit: leanfast {self.path} {self.env_commit}"
        env = self.env if bot else {**self.env, "GIT_AUTHOR_NAME": "contributor"}
        subprocess.run(["git", "-C", str(self.repo), "commit", "--allow-empty", "-qm", message],
                       env=env, check=True)
        return self.git("rev-parse", "HEAD")

    def history(self, *, complete=True, only_tip=False):
        commits = []
        for sha in self.git("rev-list", "--first-parent", "HEAD").splitlines():
            commits.append(dict(sha=sha, parents=self.git("show", "-s", "--format=%P", sha).split(),
                                message=self.git("show", "-s", "--format=%B", sha), time=1797984000))
        (self.base / "history.json").write_text(json.dumps(dict(complete=complete, commits=commits[:1] if only_tip else commits)))

    def run_shell(self, source, tail=""):
        q = shlex.quote
        header = f"""set -euo pipefail
WS={q(str(self.repo))}; BC={q(str(self.base))}; LIVE={q(self.git('rev-parse', 'HEAD'))}; G=(git -C {q(str(self.repo))})
BOT_NAME='github-actions[bot]'; BOT_EMAIL='41898282+github-actions[bot]@users.noreply.github.com'
SEQ=(1); PATHS=({q(self.path)}); SHA=({q(self.sha)}); BLOB=({q(self.blob)}); SENV=({q(self.env_commit)})
ENV=({q(self.env_commit)}); ACC=(1797984000); ACCEPTANCE=({q(json.dumps(self.identity))})
HISTORY_FILE=$BC/history.json
mirror_history() {{ return 0; }}
basis_recover() {{ GIT_NO_LAZY_FETCH=1 git -C {q(str(self.repo))} cat-file -e "$1^{{tree}}"; }}
log() {{ :; }}
"""
        return subprocess.run(["bash"], input=header + source + "\n" + tail, text=True,
                              capture_output=True, env=self.env)

    def recovered(self):
        source = self.source[self.source.index("declare -A RECOVERED="):self.source.index("# The files in ADD")]
        result = self.run_shell(source, 'recover_landings; printf "%s|%s" "${RECOVERED[0]:-}" "${RECOVERY_UNKNOWN[0]:-}"')
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def test_original_landing_survives_replacement_and_deletion(self):
        landing = self.make_landing()
        for deleted in (False, True):
            if deleted:
                (self.repo / self.path).unlink()
            else:
                (self.repo / self.path).write_text("later shorter bytes")
            (self.repo / "base").write_text("changed basis")
            self.git("add", "-A"); self.git("commit", "-qm", "later change")
            self.history()
            self.assertEqual(self.recovered(), landing + "|")

    def test_identical_copy_forged_identity_and_noop_trailer_are_not_landings(self):
        for mode in ("copy", "wrong_bot", "noop"):
            with self.subTest(mode=mode):
                self.git("reset", "--hard", self.env_commit)
                (self.repo / "proofs").mkdir(exist_ok=True)
                if mode == "copy":
                    (self.repo / self.path).write_text(self.content)
                    self.git("add", "-A"); self.git("commit", "-qm", "ordinary copy")
                else:
                    self.make_landing(bot=mode != "wrong_bot", change=mode != "noop")
                self.history()
                self.assertEqual(self.recovered(), "|")

    def test_incomplete_history_preserves_uncertainty_after_deletion(self):
        self.make_landing()
        (self.repo / self.path).unlink()
        self.git("add", "-A"); self.git("commit", "-qm", "removed later")
        self.history(complete=False, only_tip=True)
        self.assertEqual(self.recovered(), "|1")

    def test_saved_report_binds_2000_identities_without_one_large_argument(self):
        source = self.source[self.source.index("report_mirrored() {"):self.source.index("# the merger's turn, all of its waits")]
        tail = """
lag_of() { echo '{}'; }; save_cursor() { :; }; killed() { :; }
queue_api() { printf '%s' "$1" > "$BC/report.json"; return 1; }
REPORT_FAILED=0; KILL_STOP=0; CURSOR=99
indexes=(); for ((i=0; i<2000; i++)); do SEQ[$i]=$((i+1)); ACCEPTANCE[$i]='{"seq":1,"claim":"claim0001","hzKeyId":"production","hzSeq":1712,"acceptedAt":"2026-12-23T00:00:00.000Z"}'; indexes+=("$i"); done
report_mirrored aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa false "${indexes[@]}"
[[ $REPORT_FAILED == 1 && $CURSOR == 0 && -s $BC/mirror.report-pending.json ]]
"""
        result = self.run_shell(source, tail)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads((self.base / "report.json").read_text())
        self.assertEqual(len(report["acceptances"]), 2000)
        self.assertEqual(report["seqs"], list(range(1, 2001)))
        self.assertEqual(json.loads((self.base / "mirror.report-pending.json").read_text()), report)

    def test_skip_cache_is_bound_to_acceptance(self):
        source = self.source[self.source.index("declare -A SKIP_ID="):self.source.index("# One round's rows:")]
        result = self.run_shell(source, """
touch "$BC/mirror.skip"; SKIP_ID[1]=acceptance_a
skip_note 1 blob basis_changed
[[ $(skip_reason 1 blob) == basis_changed ]]
SKIP_ID[1]=acceptance_b
[[ -z $(skip_reason 1 blob) ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_independent_hz1_counter_requires_persisted_claim_binding(self):
        record = dict(seq=1712, client_batch_id="claim0001-r2-p3", key_id="production", path=self.path,
                      verdict="accepted", sha256=self.sha, git_blob=self.blob, env_commit=self.env_commit,
                      prereqs=[])
        row = dict(seq=1, path=self.path, sha256=self.sha, gitBlob=self.blob, content=self.content,
                   acceptedAt=self.identity["acceptedAt"], acceptance=self.identity,
                   receipt=dict(record=json.dumps(record), sig="signature", key_id="production"))
        source = self.source[self.source.index("round_rows() {"):self.source.index("# Recover reports across")]
        for batch, expected in (("claim0001-r2-p3", "mirrored"), ("otherclaim-p3", "receipt_mismatch")):
            with self.subTest(batch=batch):
                record["client_batch_id"] = batch
                row["receipt"]["record"] = json.dumps(record)
                (self.base / "mirror.rows").write_text(json.dumps(row) + "\n")
                result = self.run_shell(source, """
GOT=1; MORE=0; REPORT_FAILED=0; KILL_STOP=0; SUB_RE='^(proofs|reductions|statements)/[A-Za-z0-9_.-]+[.]lean$'
SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); SENV=(); PREREQS=(); ACC=(); ACCEPTANCE=(); HELD=()
declare -A SKIP_ID=()
sig_ok() { return 0; }; mirror() { echo mirrored; }
report_requeue_identity() { echo "$5"; }
round_rows
""")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), expected)

    def test_planning_requeues_identical_pending_duplicate(self):
        source = self.source[self.source.index("plan_on_live() {"):self.source.index("# Return only the observed acceptance")]
        cache = self.source[self.source.index("declare -A SKIP_ID="):self.source.index("# One round's rows:")]
        result = self.run_shell(cache + source, """
SEQ+=(2); PATHS+=("${PATHS[0]}"); BLOB+=("${BLOB[0]}"); SHA+=("${SHA[0]}")
declare -A RECOVERED=() RECOVERY_UNKNOWN=()
KILL_STOP=0; REPORT_FAILED=0
SKIP_ID[1]=identity_a; SKIP_ID[2]=identity_b; touch "$BC/mirror.skip"
recover_landings() { :; }; basis_on_live() { :; }; recheck_on_live() { :; }; basis_batch() { :; }
message() { echo '[site] 1 files (claim m1)'; }
plan_on_live
[[ ${#ADD[@]} == 1 && ${ADD[0]} == 0 && ${#HELD[@]} == 1 && ${HELD[0]} == 1 && ${#ALREADY[@]} == 0 ]]
[[ $(skip_reason 2 "${BLOB[1]}") == pending_conflict ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_recheck_report_kill_stops_plan_before_other_rows_are_classified(self):
        plan = self.source[self.source.index("plan_on_live() {"):self.source.index("# Return only the observed acceptance")]
        reports = self.source[self.source.index("report_already_proved() {"):self.source.index("# The signed env_commit")]
        cache = self.source[self.source.index("declare -A SKIP_ID="):self.source.index("# One round's rows:")]
        (self.base / "recheck-fixture.json").write_text(json.dumps([
            dict(index=0, held_by=None, reason="already_proved:fixture"),
            dict(index=1, held_by=None, reason=None)]))
        result = self.run_shell(cache + plan + reports, """
SEQ+=(2); PATHS+=(statements/other.lean); BLOB+=("${BLOB[0]}"); SHA+=("${SHA[0]}")
declare -A RECOVERED=() RECOVERY_UNKNOWN=() REQUEUED=()
SKIP_ID[1]=identity_a; SKIP_ID[2]=identity_b; touch "$BC/mirror.skip"
REPORT_FAILED=0; KILL_STOP=0; CURSOR=99; ROOT=unused
recover_landings() { :; }; basis_on_live() { :; }; basis_hold() { :; }
basis_batch() { echo wrong > "$BC/classified"; }
timeout() { cat "$BC/recheck-fixture.json"; }
queue_api() { printf '%s' "$1" > "$BC/requeue.json"; return 4; }
save_cursor() { :; }; killed() { echo accept_killed; }
plan_on_live
[[ $KILL_STOP == 1 && $REPORT_FAILED == 1 && -z $C && ! -e $BC/classified && ${#CONFLICT[@]} == 0 && ${#ADD[@]} == 0 ]]
""")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads((self.base / "requeue.json").read_text())["acceptances"], [self.identity])

    def test_report_only_drain_retries_exact_report_without_new_rows(self):
        start = self.source.index('REPORT_FAILED=0; PUSHED=""; KILL_STOP=0; C=""')
        end = self.source.index('log "rounds of at most', start)
        block = self.source[start:end]
        saved = self.base / "mirror.report-pending.json"
        report = dict(action="mirrored", seqs=[1], acceptances=[self.identity], mirror_sha="a" * 40)
        for code in (1, 0):
            with self.subTest(code=code):
                saved.write_text(json.dumps(report))
                result = self.run_shell("", f"""
ACCEPT_MIRROR_REPORT_ONLY=1; CURSOR=99
save_cursor() {{ :; }}
queue_api() {{ printf '%s' "$1" > "$BC/drained.json"; return {code}; }}
""" + block)
                self.assertEqual(result.returncode, 5 if code else 0, result.stderr)
                self.assertEqual(saved.exists(), bool(code))
                self.assertEqual(json.loads((self.base / "drained.json").read_text()), report)


if __name__ == "__main__":
    unittest.main()
