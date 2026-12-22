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
        script = "set -uo pipefail\n" + helpers + mirror + r'''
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
        skips = "2\tblob2\tbasis_changed\n3\tblob3\tbasis_inconclusive_limit:budget\n"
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
                        {"action": "mirror_requeue", "seqs": [2], "reason": "basis_changed"},
                        {"action": "mirror_requeue", "seqs": [3], "reason": "basis_inconclusive_limit:budget"},
                    ])
                else:
                    self.assertEqual(len(calls), 1)
                    self.assertEqual(calls[0]["seqs"], [2])
                    self.assertEqual(Path(tmp, "mirror.cursor").read_text(), "0\n")
                self.assertEqual(result.stdout, "1|1|0\n" if report_rc else "0|0|7\n")


if __name__ == "__main__":
    unittest.main()
