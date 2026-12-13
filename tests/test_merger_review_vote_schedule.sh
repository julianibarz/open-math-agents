#!/usr/bin/env bash
# tools/merger_loop.sh review_vote_schedule (.github/merger-review-vote) and the job's bounded last drain (13 Dec).
set -u
cd "$(dirname "$0")/.."
fail=0
eval "$(sed -n '/^review_vote_schedule() {/,/^}/p' tools/merger_loop.sh)"
ROOT=$(mktemp -d); trap 'rm -rf "$ROOT"' EXIT; mkdir -p "$ROOT/base/.github"
check() {  # $1 control content ('' = absent), $2 expected
  if [[ -z $1 ]]; then rm -f "$ROOT/base/.github/merger-review-vote"; else printf '%s\n' "$1" > "$ROOT/base/.github/merger-review-vote"; fi
  local got; got=$(review_vote_schedule)
  if [[ $got == "$2" ]]; then echo "ok: '$1' -> $got"; else echo "FAIL: '$1' -> '$got', expected '$2'"; fail=1; fi
}
check '' '1800 1200'
check 'every 3600 600' '3600 600'
check $'# comment\nevery 3600 600' '3600 600'
check 'off' '0 0'
check 'off 5' '1800 1200'
check 'every 300 600' '1800 1200'
check 'every 3600 5000' '1800 1200'
check 'every 3600 600 x' '1800 1200'
check 'every 03600 0600' '1800 1200'
check 'every 86400 60' '86400 60'
check 'every abc 600' '1800 1200'
# the job's last drain is bounded and never waits on a bare wait_slots first
tail_block=$(sed -n '/^stop_pollers$/,/time is up/p' tools/merger_loop.sh)
if grep -q 'restart_drain "$(( $(date -u +%s) + ${MERGER_FINAL_DRAIN:-600} ))"' <<< "$tail_block" &&
   [[ $(grep -n 'restart_drain' <<< "$tail_block" | head -1 | cut -d: -f1) -lt $(grep -n '^wait_slots' <<< "$tail_block" | head -1 | cut -d: -f1) ]]; then
  echo "ok: last drain bounded before wait_slots"
else echo "FAIL: last drain not bounded"; fail=1; fi
grep -q 'timeout -k "${MERGER_WORKER_KILL_GRACE:-30}" 1200 bash "$B/tools/verdict_one.sh"' tools/merger_loop.sh &&
  echo "ok: worker timeout has -k" || { echo "FAIL: worker timeout without -k"; fail=1; }
source tools/merger_backoff.sh
grep -qE "$GH_BACKOFF_ERRORS" <<< 'gh: gitmon refuses to schedule us: fail-fast:network' &&
  echo "ok: back-off counts gitmon refusals" || { echo "FAIL: back-off misses gitmon"; fail=1; }
# back-off records: git failures in git_merge.log beside the log, and exit 124, count as failed reads
eval "$(sed -n '/^github_backoff_on() {/,/^}/p' tools/merger_backoff.sh)"
printf 'use %s\n' $(( $(date -u +%s) + 3600 )) > "$ROOT/base/.github/merger-github-backoff"
W=$ROOT/w; mkdir -p "$W"; : > "$W/log.txt"; : > "$ROOT/gh-health.tsv"
printf 'group: durable group publication not confirmed\n' > "$W/git_merge.log"; github_backoff_record 3 "$W/log.txt"
: > "$W/git_merge.log"; github_backoff_record 124 "$W/log.txt"
github_backoff_record 2 "$W/log.txt"   # no known error: not counted
github_backoff_record 0 "$W/log.txt"
got=$(awk '{printf "%s", $2}' "$ROOT/gh-health.tsv")
[[ $got == FFS ]] && echo "ok: back-off marks $got" || { echo "FAIL: back-off marks '$got', expected FFS"; fail=1; }
# writer receipts recovery polls only while the switch is live or expired less than a day ago
eval "$(sed -n '/^writer_receipts_recent() {/,/^}/p' tools/merger_loop.sh)"
now=$(date -u +%s)
for c in "use $(( now - 86400 * 14 )):1" "use $(( now - 3600 )):0" "use $(( now + 3600 )):0" "off:1" ":1"; do
  if [[ -n ${c%:*} ]]; then printf '%s\n' "${c%:*}" > "$ROOT/base/.github/merger-writer-receipts"; else rm -f "$ROOT/base/.github/merger-writer-receipts"; fi
  writer_receipts_recent "$now"; rc=$?
  [[ $rc == "${c##*:}" ]] && echo "ok: receipts '${c%:*}' -> $rc" || { echo "FAIL: receipts '${c%:*}' -> $rc"; fail=1; }
done
# review_vote: the already-recorded pre-checks read main's checkout, never the API; a 429 stops the pass
python3 -I - <<'PY' || fail=1
import os, sys, json, tempfile, importlib.util
os.environ["REPO"] = "x/y"
sys.path.insert(0, "tools")
spec = importlib.util.spec_from_file_location("rv", "tools/review_vote.py"); rv = importlib.util.module_from_spec(spec); spec.loader.exec_module(rv)
d = tempfile.mkdtemp(); rv.ROOT = d
os.makedirs(os.path.join(d, "content")); json.dump({"checked": {"A": 1}}, open(os.path.join(d, rv.CR_PATH), "w"))
calls = []
rv.api = lambda *a, **k: calls.append(a) or (_ for _ in ()).throw(RuntimeError("HTTP 429: gitmon refuses"))
assert rv.get_file(rv.CR_PATH, local=True) == ({"checked": {"A": 1}}, None)
assert rv.get_file(rv.SE_PATH, local=True) == ({}, None)
os.makedirs(os.path.join(d, "proofs")); open(os.path.join(d, "proofs", "P1.lean"), "w").close()
assert rv.exists_on_main("proofs/P1.lean") is True
assert calls == [], calls
assert rv.THROTTLED.search("GET x: gh: gitmon refuses to schedule us: fail-fast:network") and rv.THROTTLED.search("HTTP 429")
assert not rv.THROTTLED.search("HTTP 404: Not Found")
print("ok: review_vote local reads, throttle stop pattern")
PY
(( fail == 0 )) && echo "review vote schedule: all checks passed"
exit $fail
