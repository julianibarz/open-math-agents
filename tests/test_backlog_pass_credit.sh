#!/usr/bin/env bash
# C1e round 3: the backlog pass (tools/backlog_pass.sh) merged through the API, commented, removed the label and only
# then ran credit.sh, whose retry trap is set only once it starts: a kill in that window (a restart's stop, the
# shutdown, `timeout 3000`) left the proof on main with no credit and no retry record (no later pass looks at a closed
# pull request; verdict.yml skips bot merges). Now the pass records the credit in the merger's retry inbox before the
# merge and settles it once credit.sh answered. Here, with the REAL backlog_pass.sh, credit.sh and credit_retries.py
# (GitHub and the site stubbed):
#   1. a hard kill between the merge and the credit leaves the record, and the retry path credits it exactly once;
#   2. a record for a merge that did not happen is harmless: the retry sends nothing for an unmerged pull request;
#   3. a failed merge that GitHub confirms unmerged settles its record;
#   4. a stop asked for while a pull request is in progress lets it finish (merged, credited once, settled) and the pass
#      ends before the next one.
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
  if [[ -e $FIX/$n.merged ]]; then merged=true state=closed sha="\"$(printf '%040d' "$n")\""; fi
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

# 3. A merge GitHub refuses, and confirms unmerged: the record is settled, nothing is sent.
rm -f "$FIX/hang-comment" "$FIX/commenting"; touch "$FIX/refuse-merge"; echo 103 > "$FIX/list"
start_pass; wait "$PASS_PID" || :; PASS_PID=""
grep -q '#103 merge attempt 1' "$RUN/pass.log"
grep -qx 'done 103' "$JOURNAL"
[[ $(pending) == 102 && $(posts 103) == 0 ]]
rm -f "$FIX/refuse-merge"

# 4. The graceful stop: asked for while #201 is in progress; #201 finishes (merged, credited once, settled), #202 is
#    not looked at.
printf '201\n202\n' > "$FIX/list"; touch "$FIX/hang-comment"; rm -f "$FIX/release"
start_pass
waitfor "$FIX/commenting"
: > "$RUN/backlog.stop"; touch "$FIX/release"
wait "$PASS_PID"; PASS_PID=""
[[ -e $FIX/201.merged && ! -e $FIX/202.merged ]]
grep -q '#201: merged' "$RUN/pass.log"
grep -q 'stop requested: ending this pass (lane 0) before #202' "$RUN/pass.log"
! grep -q 'pulls/202' "$FIX/gh.log"
[[ $(posts 201) == 1 ]] && grep -qx 'done 201' "$JOURNAL"
[[ $(pending) == 102 ]]
retry; [[ $(posts 201) == 1 ]]
# A stop asked for before a merge starts: the pass ends without merging.
rm -f "$FIX/hang-comment" "$FIX/commenting"; echo 301 > "$FIX/list"
start_pass; wait "$PASS_PID"; PASS_PID=""
[[ ! -e $FIX/301.merged ]] && grep -q 'before #301' "$RUN/pass.log"
echo "backlog pass credit: owed before the merge, credited once after a kill, harmless unmerged, graceful stop: passed."
