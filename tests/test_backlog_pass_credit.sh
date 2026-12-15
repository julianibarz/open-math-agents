#!/usr/bin/env bash
# C1e round 3: the backlog pass (tools/backlog_pass.sh) merged through the API, commented, removed the label and only
# then ran credit.sh, whose retry trap is set only once it starts: a kill in that window (a restart's stop, the
# shutdown, `timeout 3000`) left the proof on main with no credit and no retry record (no later pass looks at a closed
# pull request; verdict.yml skips bot merges). Now the pass records the credit in the merger's retry inbox before the
# merge and settles it once credit.sh answered. Here, with the REAL backlog_pass.sh, credit.sh and credit_retries.py
# (GitHub and the site stubbed):
#   1. a hard kill between the merge and the credit leaves the record, and the retry path credits it exactly once;
#   2. a record for a merge that did not happen is harmless: the retry sends nothing for an unmerged pull request;
#   3. (round 4) a refused merge leaves its record (no "done": one would also drop the record of a later merge), and a
#      later merge of the same pull request whose first credit fails is retried and credited once;
#   4. a stop asked for while a pull request is in progress lets it finish (merged, credited once, settled) and the pass
#      ends before the next one;
#   5. (round 4) a merge that landed while the API answered 502, the next try refused before any request (75): the
#      record stays and the retry credits it once;
#   6. (round 4) a merge that landed while the API answered an error, then a stale merged:false read: the record stays;
#   7. (round 4) aging: a pass's record over 72 hours old for a pull request GitHub says is unmerged is dropped (one
#      read), a merged one is kept, a newer record or a trap record of the same number brings it back.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
cleanup() {
  [[ -n ${PASS_PID:-} ]] && kill -KILL -- "-$PASS_PID" 2>/dev/null || :
  kill -KILL "${WD:-0}" 2>/dev/null || :; rm -rf "$scratch"
}
trap cleanup EXIT
( sleep 180; echo "backlog pass credit test: hung" >&2; kill -KILL $$ ) & WD=$!; disown "$WD"
export REPO=test/backlog GH_TOKEN=offline OMA_SITE=http://site.invalid FIX="$scratch/state"
unset GITHUB_WORKSPACE OMA_WRITER_SPACING ACTIONS_ID_TOKEN_REQUEST_URL LEDGER_FILE OMA_CREDIT_BATCH MERGER_V2 MERGER_V3 || :
mkdir -p "$scratch/bin" "$scratch/fastbin" "$FIX"
export PATH="$scratch/bin:$PATH"

# GitHub: pull requests in $FIX/<n>.merged once merged; $FIX/hang-comment makes the comment wait for $FIX/release.
cat > "$scratch/bin/gh" <<'SH'
#!/usr/bin/env bash
set -eu
H=$(printf 'a%.0s' {1..40}); B=$(printf 'b%.0s' {1..40})
pr_json() {
  local n=$1 merged=false state=open sha=null
  if [[ -e $FIX/$n.merged && ! -e $FIX/stale ]]; then merged=true state=closed sha="\"$(printf '%040d' "$n")\""; fi
  [[ -e $FIX/$n.closed ]] && state=closed
  printf '{"number":%s,"state":"%s","merged":%s,"merge_commit_sha":%s,"title":"proof","draft":false,"base":{"ref":"main"},"head":{"sha":"%s"},"user":{"login":"author"},"html_url":"https://github.com/test/backlog/pull/%s","created_at":"2026-12-01T00:00:00Z","merged_at":null,"body":"","labels":[{"name":"needs-human-review"}],"changed_files":1}\n' \
    "$n" "$state" "$merged" "$sha" "$H" "$n"
}
echo "$*" >> "$FIX/gh.log"
case "$*" in
  'api --paginate repos/test/backlog/issues?'*) cat "$FIX/list" ;;
  'api repos/test/backlog/pulls/'*'/files') echo "[{\"status\":\"added\",\"filename\":\"proofs/p$(cut -d/ -f5 <<< "$2").lean\"}]" ;;
  'api repos/test/backlog/pulls/'*' --jq '*) pr_json "${2##*/}" | jq -r "$4" ;;
  'api repos/test/backlog/pulls/'*) pr_json "${2##*/}" ;;
  'api repos/test/backlog/commits/'*)
    sha=${2##*/}; n=$((10#$sha))
    printf '{"sha":"%s","parents":[{"sha":"%s"}],"commit":{"message":"proof (#%s)"},"files":[]}\n' "$sha" "$B" "$n" ;;
  'api repos/test/backlog/compare/'*' --jq .status') echo diverged ;;
  'api repos/test/backlog/actions/runs?head_sha='*) echo 123 ;;
  'run download 123 --repo test/backlog -n verdict -D art') mkdir -p art; echo '{"verdict":"accepted"}' > art/verdict.json ;;
  'api -H Accept: application/vnd.github.raw+json repos/test/backlog/contents/'*'?ref=main') echo 'gh: Not Found (HTTP 404)' >&2; exit 1 ;;
  'api repos/test/backlog/contents/'*) printf 'theorem t : True := trivial\n' | base64 ;;
  'pr merge '*)
    [[ -e $FIX/refuse-merge ]] && { echo 'GraphQL: Required status check is expected'; exit 1; }
    if [[ -e $FIX/merge-75 ]]; then echo 'merge API refused before any request'; exit 75; fi
    if [[ -e $FIX/merge-502 ]]; then   # lands, answers 502; the next try is refused (75, or "not mergeable")
      touch "$FIX/$3.merged"; rm -f "$FIX/merge-502"; touch "$FIX/${NEXT_MERGE:-merge-75}"
      echo 'HTTP 502: Bad Gateway'; exit 1
    fi
    [[ -e $FIX/already-merged ]] && { echo 'Pull Request has already been merged (HTTP 405)'; exit 1; }
    touch "$FIX/$3.merged" ;;
  'pr comment '*)
    echo "$3" >> "$FIX/commenting"
    if [[ -e $FIX/hang-comment ]]; then while [[ ! -e $FIX/release ]]; do sleep 0.1; done; fi ;;
  'pr edit '*|'pr ready '*) : ;;
  *) echo "unexpected GitHub call: $*" >&2; exit 1 ;;
esac
SH
# The site: each credit sent is one line in $FIX/posts.
cat > "$scratch/bin/curl" <<'SH'
#!/usr/bin/env bash
if [[ -e $FIX/site-down-once ]]; then rm -f "$FIX/site-down-once"; echo '{"error":"database_busy"}'; exit 0; fi
for a; do [[ $a == @* ]] && jq -r .pr "${a#@}" >> "$FIX/posts"; done
echo '{"ok":true}'
SH
printf '#!/bin/sh\nexit 0\n' > "$scratch/fastbin/sleep"    # credit.sh's waits for GitHub's merged flag
chmod +x "$scratch/bin/gh" "$scratch/bin/curl" "$scratch/fastbin/sleep"

# The merger's run directory: base/ (main's tools), the retry inbox and its journal next to it.
RUN="$scratch/run"
mkdir -p "$RUN/base/tools" "$RUN/base/data"
cp "$repo"/tools/{backlog_pass.sh,flagged_hold.sh,merger_spacing.sh,credit.sh,credit_retries.py} "$RUN/base/tools/"
echo '{}' > "$RUN/base/data/catalog.json"
printf 'print(%s)\n' "'{\"type\":\"proof\",\"kind\":\"open\"}'" > "$RUN/base/tools/lint.py"
export CREDIT_RETRY_FILE="$RUN/credit_retry.txt"; : > "$CREDIT_RETRY_FILE"
JOURNAL="$RUN/credit_attempts.log"
start_pass() {  # a backlog pass as the merger starts it (its own process group, so a kill takes all of it)
  rm -rf "$RUN/pass"; mkdir -p "$RUN/pass"; cp -a "$RUN/base" "$RUN/pass/base"
  ( cd "$RUN/pass" && exec setsid env LANES=1 BACKLOG_REUSE_BASE=1 BACKLOG_STOP_FILE="$RUN/backlog.stop" \
      bash base/tools/backlog_pass.sh > "$RUN/pass.log" 2>&1 ) & PASS_PID=$!
}
waitfor() { local _; for _ in $(seq 300); do [[ -s $1 ]] && return 0; sleep 0.05; done; echo "no $1" >&2; return 1; }
pending() { (cd "$RUN" && python3 -I base/tools/credit_retries.py snapshot); }
retry() { (cd "$RUN" && PATH="$scratch/fastbin:$PATH" python3 -I base/tools/credit_retries.py retry); }
posts() { touch "$FIX/posts"; grep -cx "$1" "$FIX/posts" || :; }

# 1. A hard kill while the pass comments on a pull request it has just merged (before credit.sh).
echo 101 > "$FIX/list"; touch "$FIX/hang-comment"
start_pass
waitfor "$FIX/commenting"
[[ -e $FIX/101.merged ]]
sleep 0.3; kill -KILL -- "-$PASS_PID"; wait "$PASS_PID" 2>/dev/null || :; PASS_PID=""
[[ $(posts 101) == 0 ]]
[[ $(pending) == 101 ]] || { echo "the credit of the merged #101 was lost by the kill" >&2; exit 1; }
retry
[[ $(posts 101) == 1 ]] || { echo "#101 credited $(posts 101) times by the retry" >&2; exit 1; }
grep -qx 'done 101' "$JOURNAL"
[[ -z $(pending) ]]
retry                                   # nothing left: no second credit
[[ $(posts 101) == 1 ]]

# 2. A record for a merge that did not happen (the kill came before the merge): the retry sends nothing, open or closed.
printf '102\n' >> "$CREDIT_RETRY_FILE"
retry; [[ $(posts 102) == 0 ]]
touch "$FIX/102.closed"; retry; [[ $(posts 102) == 0 ]]
[[ $(pending) == 102 ]]                 # (it only stays on the list)

# 3. A merge GitHub refuses (and says unmerged): the record stays, with no "done" (round 3 wrote one, which also dropped
#    every later record of #103). A later pass merges #103 and its first credit fails: the retry credits it, once.
rm -f "$FIX/hang-comment" "$FIX/commenting"; touch "$FIX/refuse-merge"; echo 103 > "$FIX/list"
start_pass; wait "$PASS_PID" || :; PASS_PID=""
grep -q '#103 merge attempt 1' "$RUN/pass.log"
! grep -qx 'done 103' "$JOURNAL" || { echo "a refused merge wrote done 103" >&2; exit 1; }
[[ $(pending | sort) == $'102\n103' && $(posts 103) == 0 ]]
grep -q '^owed 103 [0-9]*$' "$RUN/credit_owed.txt"
rm -f "$FIX/refuse-merge"
touch "$FIX/site-down-once"
start_pass; wait "$PASS_PID"; PASS_PID=""
[[ -e $FIX/103.merged ]] && grep -q '#103: merged' "$RUN/pass.log" && grep -q '#103: credit will be retried' "$RUN/pass.log"
[[ $(posts 103) == 0 ]]
pending | grep -qx 103 || { echo "the credit of #103 merged after a refused merge was lost" >&2; exit 1; }
retry
[[ $(posts 103) == 1 ]] || { echo "#103 credited $(posts 103) times" >&2; exit 1; }
[[ $(pending) == 102 ]]
retry; [[ $(posts 103) == 1 ]]

# 4. The graceful stop: asked for while #201 is in progress; #201 finishes (merged, credited once, settled), #202 is
#    not looked at.
printf '201\n202\n' > "$FIX/list"; touch "$FIX/hang-comment"; rm -f "$FIX/release" "$FIX/commenting"
start_pass
waitfor "$FIX/commenting"
: > "$RUN/backlog.stop"; touch "$FIX/release"
wait "$PASS_PID"; PASS_PID=""
[[ -e $FIX/201.merged && ! -e $FIX/202.merged ]]
grep -q '#201: merged' "$RUN/pass.log"
grep -q 'stop requested: ending this pass (lane 0) before #202' "$RUN/pass.log"
! grep -q 'pulls/202' "$FIX/gh.log" || exit 1   # (a bare '! cmd' never stops a set -e script)
[[ $(posts 201) == 1 ]] && grep -qx 'done 201' "$JOURNAL"
[[ $(pending) == 102 ]]
retry; [[ $(posts 201) == 1 ]]
# A stop asked for before a merge starts: the pass ends without merging.
rm -f "$FIX/hang-comment" "$FIX/commenting"; echo 301 > "$FIX/list"
start_pass; wait "$PASS_PID"; PASS_PID=""
[[ ! -e $FIX/301.merged ]] && grep -q 'before #301' "$RUN/pass.log"
rm -f "$RUN/backlog.stop"

# 5. Try 1 lands but answers 502; try 2 is refused before any request (75, e.g. the shared clock moved ahead). Round 3
#    read 75 as "nothing merged" and wrote done: the credit was lost. Now the record stays and the retry credits it.
echo 501 > "$FIX/list"; touch "$FIX/merge-502"
start_pass; wait "$PASS_PID" || :; PASS_PID=""
[[ -e $FIX/501.merged ]] && grep -q '#501 merge attempt 1: HTTP 502' "$RUN/pass.log"
rm -f "$FIX/merge-75"
! grep -qx 'done 501' "$JOURNAL" || { echo "a merge that landed behind a 502 and a 75 was settled" >&2; exit 1; }
[[ $(posts 501) == 0 ]]
pending | grep -qx 501
retry; [[ $(posts 501) == 1 ]] || { echo "#501 credited $(posts 501) times" >&2; exit 1; }
grep -qx 'done 501' "$JOURNAL"; [[ $(pending) == 102 ]]

# 6. Try 1 lands but answers 502, try 2 answers "already merged" (no retry for that), and GitHub's REST read still says
#    merged:false (it lags a merge): the record stays; once the read catches up the retry credits it, once.
echo 601 > "$FIX/list"; touch "$FIX/merge-502" "$FIX/stale"
NEXT_MERGE=already-merged start_pass; wait "$PASS_PID" || :; PASS_PID=""
rm -f "$FIX/already-merged"
[[ -e $FIX/601.merged ]] && grep -q '#601 merge attempt 2: Pull Request has already been merged' "$RUN/pass.log"
! grep -qx 'done 601' "$JOURNAL" || { echo "a stale merged:false read settled a landed merge" >&2; exit 1; }
pending | grep -qx 601
rm -f "$FIX/stale"
retry; [[ $(posts 601) == 1 ]] && [[ $(pending) == 102 ]]

# 7. Aging. #102's record (case 2) is a pass's record of an unmerged pull request: give it an old "owed" line. #701 is
#    a pass's record over 72 hours old of a merged pull request (its credit kept failing), #702 a recent one.
old=$(( $(date +%s) - 73 * 3600 ))
printf '701\n702\n' >> "$CREDIT_RETRY_FILE"
printf 'owed 102 %s\nowed 701 %s\nowed 702 %s\n' "$old" "$old" "$(date +%s)" >> "$RUN/credit_owed.txt"
touch "$FIX/701.merged"
: > "$FIX/gh.log"
(cd "$RUN" && python3 -I - <<'PY'
import sys; sys.path.insert(0, "base/tools")
import os, pathlib, credit_retries as c
root = pathlib.Path(".")
counts = {}
waiting = c.pending(root, counts)
assert set(waiting) == {b"102", b"701", b"702"}, waiting
c.age_out(root, waiting, counts)
assert set(waiting) == {b"701", b"702"}, waiting
PY
)
[[ $(grep -c 'pulls/' "$FIX/gh.log") == 2 ]]          # one read each for #102 and #701, none for the recent #702
grep -qx "expired 102 $old $(grep -cx 102 "$CREDIT_RETRY_FILE")" "$RUN/credit_owed.txt" && grep -qx 'merged 701' "$RUN/credit_owed.txt"
[[ $(pending) == $'701\n702' ]] || { echo "aging: $(pending | tr '\n' ' ')" >&2; exit 1; }
# the snapshot carries the waiting records' lines, not the expired one
(cd "$RUN" && python3 -I base/tools/credit_retries.py snapshot "$scratch/tries" "$scratch/owed" > /dev/null)
[[ $(sort "$scratch/owed") == $(printf 'merged 701\nowed 702 %s' "$(awk '$2 == 702 {print $3}' "$RUN/credit_owed.txt")") ]]
: > "$FIX/gh.log"; (cd "$RUN" && PATH="$scratch/fastbin:$PATH" python3 -I base/tools/credit_retries.py retry)
! grep -q 'pulls/102' "$FIX/gh.log"                  || exit 1  # expired: neither read again nor retried
[[ $(posts 701) == 1 && $(posts 102) == 0 ]]          # (the merged one is credited by the retry)
# A new trap record of #102 (credit.sh after a merge by another path) brings it back; so would a newer "owed" line.
echo 102 >> "$CREDIT_RETRY_FILE"
pending | grep -qx 102 || { echo "a later record of an aged-out number was dropped" >&2; exit 1; }
printf 'expired 102 %s %s\n' "$old" "$(grep -cx 102 "$CREDIT_RETRY_FILE")" >> "$RUN/credit_owed.txt"
! pending | grep -qx 102                            || exit 1  # (expired again at the new count)
printf 'owed 102 %s\n' "$(( old + 60 ))" >> "$RUN/credit_owed.txt"
pending | grep -qx 102                              # a newer pre-merge record
echo "backlog pass credit: owed before the merge, credited once after a kill, harmless unmerged, graceful stop, no done before a credit, aging: passed."
