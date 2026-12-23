"""Accept-client contract checks without sockets or a checking server."""
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("accept_lane", ROOT / "tools/accept_lane.py")
lane = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lane)


class Counter:
    def count(self, *_):
        return 0

    def add(self, *_):
        pass


class AcceptClientFinal(unittest.TestCase):
    def test_mock_mirror_probe_without_limit_reaches_auth(self):
        with tempfile.TemporaryDirectory() as tmp, \
             patch.dict(os.environ, {"MOCK_SITE": tmp, "MOCK_SITE_LANE_TOKEN": "test-lane-key"}), \
             patch("sys.argv", ["mock_site.py", "0"]), \
             patch("http.server.HTTPServer"), patch("http.server.ThreadingHTTPServer"):
            spec = importlib.util.spec_from_file_location("mock_site", ROOT / "tests/mock_site.py")
            site = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(site)
            for body, authorization, expected in (
                ({"action": "mirror_pending"}, "Bearer test-lane-key", 403),
                ({"action": "mirror_pending", "oidc": "test-oidc"}, None, 200),
            ):
                with self.subTest(authorization=authorization):
                    raw = json.dumps(body).encode()
                    handler = site.H.__new__(site.H)
                    handler.path = "/api/queue"
                    handler.headers = {"Content-Length": str(len(raw)), "Authorization": authorization}
                    handler.rfile = io.BytesIO(raw)
                    replies = []
                    handler.send = lambda status, result: replies.append((status, result))
                    handler.do_POST()
                    self.assertEqual(replies[0][0], expected)
            requests = [json.loads(line) for line in Path(tmp, "requests.log").read_text().splitlines()]
            self.assertEqual([request["limit"] for request in requests], [None, None])
            def post(body):
                raw = json.dumps({"oidc": "test-oidc", **body}).encode()
                handler = site.H.__new__(site.H)
                handler.path = "/api/queue"
                handler.headers = {"Content-Length": str(len(raw))}
                handler.rfile = io.BytesIO(raw)
                replies = []
                handler.send = lambda status, result: replies.append((status, result))
                handler.do_POST()
                return replies[0]
            a = dict(seq=40, claim="claim0001", hzKeyId="production", hzSeq=1712, acceptedAt="now")
            b = {**a, "claim": "claim0002", "hzSeq": 1713}
            pending_file = Path(tmp, "mirror_pending.json")
            pending_file.write_text(json.dumps([{"seq": 40, "acceptance": a}]))
            report = dict(action="mirror_requeue", seqs=[40], acceptances=[a], reason="basis_changed")
            for invalid in ({"acceptances": []}, {"acceptances": [{**a, "seq": 41}]},
                            {"acceptances": [{**a, "hzSeq": "1712"}]}, {"reason": " "}):
                self.assertEqual(post({**report, **invalid})[0], 400)
            self.assertEqual(post(report), (200, {"ok": True, "updated": 1}))
            pending_file.write_text(json.dumps([{"seq": 40, "acceptance": b}]))
            self.assertEqual(post(report), (200, {"ok": True, "updated": 0}))
            self.assertEqual(post({**report, "action": "mirrored", "mirror_sha": "a"*40}), (200, {"ok": True, "updated": 0}))
            self.assertEqual(post({"action": "mirror_pending"})[1]["files"][0]["acceptance"], b)
            self.assertEqual(post({**report, "action": "mirrored", "acceptances": [b], "mirror_sha": "b"*40}), (200, {"ok": True, "updated": 1}))

    def test_workflow_turnover_drains_saved_report_without_yaml_or_sockets(self):
        text = (ROOT / ".github/workflows/batch-pr.yml").read_text()
        step = text.split("      - name: Mirror the accepted files\n", 1)[1].split("      - name:", 1)[0]
        body = step.split("        run: |\n", 1)[1]
        body = "\n".join(line[10:] for line in body.splitlines())
        clock = 'clock=1000000000; date() { echo "$clock"; }; sleep() { echo sleep >> "$WFLOG"; clock=$((clock+$1)); }\n'
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "tools").mkdir()
            (work / "tools/accept_mirror.sh").write_text('echo "call:${ACCEPT_MIRROR_REPORT_ONLY:-0}" >> "$WFLOG"; exit 5\n')
            pending = work / "rt/mirror/bc/mirror.report-pending.json"
            pending.parent.mkdir(parents=True)
            pending.write_text("{}")
            log = work / "log"
            result = subprocess.run(["bash", "-eo", "pipefail"], input=clock + body, text=True,
                                    capture_output=True, cwd=work, env={**os.environ, "WFLOG": str(log),
                                    "MIRROR_T0": "1000000000", "RUNNER_TEMP": str(work / "rt")})
            self.assertEqual(result.returncode, 0, result.stderr)
            lines = log.read_text().splitlines()
            self.assertEqual(lines[-1], "call:1")
            self.assertEqual(lines.count("call:0"), lines.count("sleep"))


    def run_claim(self, result, shadow=False):
        lane.STOP.clear()
        cfg = SimpleNamespace(max_checks=3, shadow_max_checks=1, max_syncs=3,
                              checks=Counter(), syncs=Counter(), try_timeout=30,
                              lease=300, renew_s=60, wait_max=5, keys={}, reject="auto",
                              accept_chunk=10000, status_file=None, retry_s=60)
        calls = []

        class Site:
            def post(self, body, **_):
                calls.append(body)
                if body["action"] == "accept":
                    return 200, {"shadow": shadow, "results": [{"seq": 1, "wouldCredit": True, **result}]}
                return 200, {"results": [{"seq": x["seq"], "ok": True} for x in body["results"]]}

        def call(method, _path, *_args, **_kwargs):
            if method == "POST":
                return {"status": 202, "body": {"batch_id": "batch-1"}}
            return {"status": 200, "body": {"events": [{"id": "s1", "verdict": "accepted"}], "batch_done": True}}

        lf = SimpleNamespace(call=call, _result=lambda x: x)
        stats = {"accepted": 0, "given_back": 0, "rejected": 0}
        output = io.StringIO()
        files = [{"seq": 1, "path": "statements/example.lean", "content": "test", "gitBlob": lane.git_blob(b"test")}]
        with patch.object(lane, "LF", lf, create=True), \
             patch.object(lane, "verify_receipt", return_value=(True, "", {})), \
             patch("sys.stdout", output):
            lane.check_claim(cfg, Site(), 1, "claim-1", "a" * 40, files, stats, "shadow" if shadow else "live")
        return calls, stats, output.getvalue()

    def test_pending_accept_is_kept_for_mirror_without_credit(self):
        calls, stats, log = self.run_claim({"accepted": True, "credited": False})
        self.assertEqual([x["action"] for x in calls], ["accept"])
        self.assertEqual(stats["accepted"], 1)
        self.assertEqual(stats["given_back"], 0)
        self.assertNotIn("credited", stats)
        self.assertNotIn("credited", log)
        self.assertIn("accepted for mirroring", log)

    def test_shadow_returns_file_without_counting_an_accept(self):
        calls, stats, _ = self.run_claim({"credited": False}, shadow=True)
        self.assertEqual([x["action"] for x in calls], ["accept", "report"])
        self.assertEqual(calls[1]["results"][0]["outcome"], "defer")
        self.assertEqual(stats["accepted"], 0)
        self.assertEqual(stats["given_back"], 1)

    def test_old_site_response_still_releases_client_ownership(self):
        calls, stats, _ = self.run_claim({"credited": True})
        self.assertEqual([x["action"] for x in calls], ["accept"])
        self.assertEqual(stats["accepted"], 1)

    def test_oidc_client_hands_pending_accept_to_mirror(self):
        source = (ROOT / "tools/site_batch.sh").read_text()
        start = source.index("accept_send() {\n")
        fn = source[start:source.index("\n}", start) + 2]
        script = fn + r'''
log() { echo "$*" >&2; }
curl() {
  local target
  while (( $# )); do
    if [[ $1 == -o ]]; then target=$2; shift; fi
    shift
  done
  cat >/dev/null
  printf '%s' "$MOCK_RESPONSE" > "$target"
  printf 200
}
oidc=test; CLAIM=claim; SITE=https://site.invalid
files='[{"seq":1},{"seq":2}]'; ks=(0 1); SEQ=(1 2)
PATHS=(proofs/a.lean proofs/b.lean); VERDICT=(accepted accepted)
REASON=('' ''); REPORTED=(0 0)
accept_send 1
printf '%s|%s|%s\n' "${VERDICT[0]}" "${REASON[0]}" "${REPORTED[0]}"
printf '%s|%s\n' "${VERDICT[1]}" "${REPORTED[1]}"
'''
        response = {"results": [{"seq": 1, "accepted": True, "credited": False, "wouldCredit": True},
                                 {"seq": 2, "credited": False, "wouldCredit": False}]}
        with tempfile.TemporaryDirectory() as tmp:
            result = subprocess.run(["bash"], input=script, text=True, capture_output=True,
                                    env={**os.environ, "BC": tmp, "MOCK_RESPONSE": json.dumps(response)}, check=True)
        self.assertEqual(result.stdout.splitlines(), ["mirror_pending|checked, waiting to land|1", "accepted|0"])
        self.assertNotIn("credited", result.stderr)

    def test_mirror_handoff_counts_as_split_progress(self):
        source = (ROOT / "tools/site_split.sh").read_text()
        start = source.index("split_progress() {\n")
        fn = source[start:source.index("\n}", start) + 2]
        script = fn + r'''
split_out() { echo "$*"; }
N=1; declare -A RBAT=([0]=batch) SPLIT_HERE=() LANDED_AT=()
VERDICT=(mirror_pending)
split_progress
VERDICT=(defer)
split_progress
'''
        result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True)
        self.assertEqual(result.stdout, "progress=1\n")

    def test_final_mirror_sweep_does_not_treat_a_later_tip_as_replacement(self):
        source = (ROOT / "tools/site_batch.sh").read_text()
        start = source.index("    if [[ $qs == accepted ]]; then")
        branch = source[start:source.index("    # (a landing commit not on main", start)]
        script = r'''
main_contains() { return 0; }
on_tree() { echo 'unexpected parent lookup' >&2; return 0; }
credit_one() { printf '%s' "$4"; }
G=(main_contains); seq=1; p=proofs/a.lean; c=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa; qs=accepted
for _ in once; do
''' + branch + '\ndone\ncat "$BC/credits"\n'
        with tempfile.TemporaryDirectory() as tmp:
            result = subprocess.run(["bash"], input=script, text=True, capture_output=True,
                                    env={**os.environ, "BC": tmp}, check=True)
        self.assertEqual(result.stdout, "1 added\n")
        self.assertEqual(result.stderr, "")

    def test_mirror_requeues_only_skip_listed_holds(self):
        source = (ROOT / "tools/accept_mirror.sh").read_text()
        helpers = source[source.index("skip_reason() {"):source.index("# One round's rows:")]
        start = source.index("mirror() {\n")
        mirror = source[start:source.index("\n}\n", start) + 2]
        script = "set -uo pipefail\ndeclare -A ACCEPTANCE=([1]='{\"seq\":1}' [2]='{\"seq\":2}' [3]='{\"seq\":3}')\n" + helpers + mirror + r'''
log() { echo "$*" >&2; }
time_left() { return 0; }
fetch_main() { LIVE=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa; }
switches_ok() { return 0; }
plan_on_live() { HELD=(0 1 2); }
drop_done() { :; }
save_cursor() { echo "$CURSOR" > "$BC/mirror.cursor"; }
queue_api() { echo "$1" >> "$BC/reports"; return "$REPORT_RC"; }
SEQ=(1 2 3); BLOB=(blob1 blob2 blob3)
CONFLICT=(); ADD=(); ALREADY=(); REPORT_FAILED=0; KILL_STOP=0; C=""; CURSOR=7
rc=0; mirror || rc=$?
printf '%s|%s|%s\n' "$rc" "$REPORT_FAILED" "$CURSOR"
'''
        skips = '2\tblob2\t{"seq":2}\tbasis_changed\n3\tblob3\t{"seq":3}\tbasis_changed\n'
        for skip_list, report_rc in (("", 0), (skips, 0), (skips, 1)):
            with self.subTest(skip_list=bool(skip_list), report_rc=report_rc), tempfile.TemporaryDirectory() as tmp:
                Path(tmp, "mirror.skip").write_text(skip_list)
                result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True,
                                        env={**os.environ, "BC": tmp, "REPORT_RC": str(report_rc)})
                reports = Path(tmp, "reports")
                calls = [json.loads(line) for line in reports.read_text().splitlines()] if reports.exists() else []
                if not skip_list:
                    self.assertEqual(calls, [])
                elif report_rc == 0:
                    self.assertEqual(calls, [
                        {"action": "mirror_requeue", "seqs": [2, 3], "acceptances": [{"seq": 2}, {"seq": 3}], "reason": "basis_changed"},
                    ])
                else:
                    self.assertEqual(len(calls), 1)
                    self.assertEqual(calls[0]["seqs"], [2, 3])
                    self.assertEqual(Path(tmp, "mirror.cursor").read_text(), "0\n")
                self.assertEqual(result.stdout, "1|1|0\n" if report_rc else "0|0|7\n")


    def shell_function(self, file, name):
        source = (ROOT / file).read_text()
        start = source.index(name + "() {")
        return source[start:source.index("\n}", start) + 2] + "\n"

    def test_pending_batch_and_single_pr_wait_without_credit_wording(self):
        source = (ROOT / "tools/batch_pr.sh").read_text()
        start = source.index('    if [[ $r_seq =~ ^[0-9]+$ ]]; then')
        branch = source[start:source.index("    read -r r_seq r_at", start)]
        script = 'i=0; r_seq=40; VERDICT=(); REASON=(); for _ in once; do\n' + branch + '\ndone\nprintf "%s|%s" "${VERDICT[0]}" "${REASON[0]}"'
        result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True)
        self.assertTrue(result.stdout.startswith("defer|"))
        self.assertIn("checked, waiting to land", result.stdout)
        self.assertNotRegex(result.stdout, r"credited|final")
        for file, start_text, end_text in (
            ("tools/batch_pr.sh", "    elif (( PUSH_FAILED && RESERVE_HELD )); then", "    elif (( PUSH_FAILED )); then"),
            ("tools/verdict_one.sh", "      elif [[ $SITE_RECEIPT == accepted", "      elif [[ $SITE_RECEIPT == earlier"),
        ):
            source = (ROOT / file).read_text()
            branch = source[source.index(start_text):source.index(end_text, source.index(start_text))]
            self.assertIn("checked, waiting to land", branch)
            self.assertNotRegex(branch, r"credited|final")

    def test_independent_receipt_counter_uses_persisted_claim_batch(self):
        source = (ROOT / "tools/accept_mirror.sh").read_text()
        helpers = source[source.index("declare -A ACCEPTANCE=()"):source.index("# One round's rows:")]
        rows_fn = self.shell_function("tools/accept_mirror.sh", "round_rows")
        import hashlib
        body = "example"
        blob = hashlib.sha1(b"blob 7\0" + body.encode()).hexdigest()
        sha = hashlib.sha256(body.encode()).hexdigest()
        for batch, hzseq, want in (("claim0001-r2-p3", 1712, "40"), ("claim0001-p2", 1712, "40"),
                                   ("claim0002-p2", 1712, ""), ("claim0001-p2-extra", 1712, ""),
                                   ("claim0001-p2", 999, "")):
            record = dict(seq=1712, client_batch_id=batch, key_id="production", path="proofs/a.lean", verdict="accepted",
                          sha256=sha, git_blob=blob, env_commit="a"*40, prereqs=[])
            row = dict(seq=40, path=record["path"], content=body, sha256=sha, gitBlob=blob,
                       acceptedAt="2026-12-19T00:00:00.000Z", receipt=dict(record=json.dumps(record), key_id="production"),
                       acceptance=dict(seq=40, claim="claim0001", hzSeq=hzseq, hzKeyId="production", acceptedAt="2026-12-19T00:00:00.000Z"))
            with self.subTest(batch=batch, hzseq=hzseq), tempfile.TemporaryDirectory() as tmp:
                subprocess.run(["git", "init", "-q", tmp], check=True)
                Path(tmp, "mirror.rows").write_text(json.dumps(row) + "\n")
                Path(tmp, "mirror.skip").touch()
                script = 'set -uo pipefail\n' + helpers + rows_fn + r'''
G=(git -C "$BC"); GOT=1; MORE=0; REPORT_FAILED=0; KILL_STOP=0
SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); SENV=(); PREREQS=(); ACC=()
SUB_RE='^(proofs|statements|reductions)/[A-Za-z0-9_.-]+\.lean$'
sig_ok() { return 0; }
log() { echo "$*" >&2; }
queue_api() { echo "$1" >> "$BC/reports"; }
mirror() { printf '%s' "${SEQ[*]}"; }
round_rows
'''
                result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True,
                                        env={**os.environ, "BC": tmp})
                self.assertEqual(result.stdout, want, result.stderr)
                if not want:
                    report = json.loads(Path(tmp, "reports").read_text())
                    self.assertEqual(report["acceptances"], [row["acceptance"]])

    def test_landing_recovery_and_duplicate_planning_from_git_history(self):
        import hashlib
        source = (ROOT / "tools/accept_mirror.sh").read_text()
        recovery = source[source.index("mirror_history() {"):source.index("# the files whose indexes are in ADD")]
        plan = self.shell_function("tools/accept_mirror.sh", "plan_on_live")
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp, "repo"); repo.mkdir()
            bot = {**os.environ, "GIT_AUTHOR_NAME": "mirror-bot", "GIT_AUTHOR_EMAIL": "bot@example.test",
                   "GIT_COMMITTER_NAME": "mirror-bot", "GIT_COMMITTER_EMAIL": "bot@example.test"}
            def git(*args):
                return subprocess.check_output(["git", "-C", str(repo), *args], text=True, env=bot).strip()
            git("init", "-q", "-b", "main")
            Path(repo, "base").write_text("base")
            git("add", "."); git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            Path(repo, "proofs").mkdir(); Path(repo, "proofs/a.lean").write_text("original")
            sha = hashlib.sha256(b"original").hexdigest()
            git("add", "."); git("commit", "-qm", f"[site] 1 files (claim m123)\n\nMirrored: 40 proofs/a.lean {sha}")
            landing = git("rev-parse", "HEAD"); blob = git("rev-parse", "HEAD:proofs/a.lean")
            # Lost all local state, then main's watched basis AND the proof changed.
            Path(repo, "proofs/a.lean").write_text("shorter")
            Path(repo, "tools").mkdir(); Path(repo, "tools/lint.py").write_text("changed")
            git("add", "."); git("commit", "-qm", "later changes")
            live = git("rev-parse", "HEAD")
            common = r'''
G=(git -C "$REPO"); BOT_NAME=mirror-bot; BOT_EMAIL=bot@example.test
SEQ=(40); PATHS=(proofs/a.lean); SHA=("$HASH"); BLOB=("$BLOB_ID"); SENV=("$BASE")
ENV=("$BASE"); PREREQS=(''); ACC=(0); LIVE=$TIP
log() { :; }
skip_reason() { :; }
skip_note() { echo "$3" >> "$BC/skips"; }
basis_on_live() { :; }
recheck_on_live() { :; }
basis_batch() { :; }
message() { echo '[site] test'; }
'''
            env = {**bot, "BC": tmp, "REPO": str(repo), "HASH": sha, "BLOB_ID": blob, "BASE": base, "TIP": live}
            script = 'set -euo pipefail\n' + recovery + plan + common + r'''
plan_on_live
printf '%s|%s|%s\n' "${RECOVERED[0]}" "${ALREADY[*]}" "${CONFLICT[*]}"
# A different receipt for the same bytes is not a historical landing, even with an identical current blob.
SEQ=(41); LIVE=$LANDING
plan_on_live
printf '%s|%s|%s\n' "${ALREADY[*]}" "${CONFLICT[*]}" "${ADD[*]}"
# Two pending identical rows: only one planned addition.
SEQ=(41 42); PATHS=(proofs/new.lean proofs/new.lean); SHA=("$HASH" "$HASH"); BLOB=("$BLOB_ID" "$BLOB_ID")
SENV=("$BASE" "$BASE"); ENV=("$BASE" "$BASE")
plan_on_live
printf '%s|%s\n' "${ADD[*]}" "${HELD[*]}"
'''
            result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True, env={**env, "LANDING": landing})
            self.assertEqual(result.stdout.splitlines(), [f"{landing}|0|", "|0|", "0|1"], result.stderr)
            self.assertEqual(Path(tmp, "skips").read_text(), "pending_conflict\n")
            # Message text cannot forge the metadata header of an otherwise unrelated commit.
            forged = f"unrelated\n\n@{landing}\t{base}\tmirror-bot\tbot@example.test\tmirror-bot\tbot@example.test\t[site] 1 files (claim m789)\nMirrored: 99 proofs/a.lean {sha}"
            git("commit", "--allow-empty", "-qm", forged)
            script = recovery + common + '\nSEQ=(99); recover_landings; printf "%s" "${RECOVERED[0]:-none}"\n'
            checked = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True, env={**env, "TIP": git("rev-parse", "HEAD")})
            self.assertEqual(checked.stdout, "none")
            # Same-submission prerequisite exemption verifies the mirror identity and SHA, without crediting it again.
            helper = self.shell_function("tools/site_batch.sh", "mirror_prereq_same")
            script = helper + common + '\nGROUP=(" 40 "); mirror_prereq_same 0 proofs/a.lean "$LANDING"; echo $?\nGROUP=(" 41 "); mirror_prereq_same 0 proofs/a.lean "$LANDING"; echo $?\n'
            result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True, env={**env, "LANDING": landing})
            self.assertEqual(result.stdout.splitlines(), ["0", "1"])
            # A matching trailer on a side branch merged into main is never a first-parent mirror landing.
            git("checkout", "-qb", "side", base)
            Path(repo, "proofs").mkdir(exist_ok=True); Path(repo, "proofs/a.lean").write_text("original")
            git("add", "."); git("commit", "-qm", f"[site] 1 files (claim m456)\n\nMirrored: 99 proofs/a.lean {sha}")
            git("checkout", "-q", "main"); git("merge", "-q", "-s", "ours", "--no-ff", "side", "-m", "merge side")
            script = recovery + common + '\nSEQ=(99); recover_landings; printf "%s" "${RECOVERED[0]:-none}"\n'
            result = subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True, env={**env, "TIP": git("rev-parse", "HEAD")})
            self.assertEqual(result.stdout, "none")

    def test_full_mirror_page_keeps_acceptance_identities_out_of_process_arguments(self):
        source = (ROOT / "tools/accept_mirror.sh").read_text()
        helpers = source[source.index("declare -A ACCEPTANCE=()"):source.index("# One round's rows:")]
        report = self.shell_function("tools/accept_mirror.sh", "report_mirrored")
        with tempfile.TemporaryDirectory() as tmp:
            script = 'set -euo pipefail\n' + helpers + report + r'''
log() { :; }
lag_of() { echo '{}'; }
queue_api() { printf '%s' "$1" > "$BC/report.json"; }
SEQ=(); indexes=(); REPORT_FAILED=0
for (( i=0; i<2000; i++ )); do
  seq=$((i+1)); SEQ+=("$seq"); indexes+=("$i")
  printf -v identity '{"seq":%d,"claim":"c2026121900000001234567890","hzKeyId":"0123456789abcdef","hzSeq":%d,"acceptedAt":"2026-12-19T00:00:00.000Z"}' "$seq" "$((seq+10000))"
  ACCEPTANCE[$seq]=$identity
done
report_mirrored aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa false "${indexes[@]}"
'''
            subprocess.run(["bash"], input=script, text=True, capture_output=True, check=True, env={**os.environ, "BC": tmp})
            data = json.loads(Path(tmp, "report.json").read_text())
            self.assertGreater(Path(tmp, "mirror.identities.json").stat().st_size, 131072)
            self.assertEqual(data["seqs"], list(range(1, 2001)))
            self.assertEqual([x["hzSeq"] for x in data["acceptances"]], list(range(10001, 12001)))

    def test_mirror_dispatch_startup_failure_is_retried_without_sockets(self):
        with tempfile.TemporaryDirectory() as tmp:
            gh = Path(tmp, "gh")
            gh.write_text('#!/bin/bash\nif [[ $1 == run ]]; then printf "1\\tcompleted\\tstartup_failure\\tbatch-pr site lane mirror\\n"; else echo "$*" > "$DISPATCH_LOG"; fi\n')
            gh.chmod(0o755)
            import time
            subprocess.run(["bash", str(ROOT / "tools/lane_dispatch.sh"), "check", "mirror", str(int(time.time())), "-f", "lane=mirror"],
                           check=True, capture_output=True, text=True, env={**os.environ, "PATH": tmp + os.pathsep + os.environ["PATH"],
                           "REPO": "o/r", "LANE_DISPATCH_CHECK_SECONDS": "0", "DISPATCH_LOG": str(Path(tmp, "dispatch"))})
            self.assertIn("--ref main -f lane=mirror", Path(tmp, "dispatch").read_text())


if __name__ == "__main__":
    unittest.main()
