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
(( fail == 0 )) && echo "review vote schedule: all checks passed"
exit $fail
