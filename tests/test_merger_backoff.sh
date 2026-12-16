#!/usr/bin/env bash
# The dispatcher's GitHub back-off (tools/merger_backoff.sh): what is recorded, when the cap halves and pauses,
# how it recovers, the switch, and that merger_loop.sh calls it where admissions happen.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); export ROOT
trap 'rm -rf "$ROOT"' EXIT
mkdir -p "$ROOT/base/.github"
source "$repo/tools/merger_backoff.sh"
now=$(date -u +%s); control="$ROOT/base/.github/merger-github-backoff"
fail() { echo "FAIL: $*" >&2; exit 1; }

# Off without the switch, with a malformed or expired one: nothing recorded, no cap.
printf 'gh: HTTP 503\n' > "$ROOT/log.txt"
github_backoff_record 1 "$ROOT/log.txt"; [[ ! -e $ROOT/gh-health.tsv ]] || fail "recorded without the switch"
for config in "use" "use 12" "other $(( now + 600 ))" "use $(( now + 600 )) extra" "use $(( now - 1 ))"; do
  echo "$config" > "$control"
  github_backoff_on "$now" && fail "switch '$config' is on"
done
echo "use $(( now + 3600 ))" > "$control"; github_backoff_on "$now" || fail "valid switch is off"

# Recording: a GitHub server error is F, exit 0 is S, any other failure is not counted.
for msg in 'gh: HTTP 503' 'gh: The request could not be processed because too many files changed (HTTP 422)' \
           'gh: haproxy queue timeout' 'GitHub read failed or timed out: repos/x/pulls/1' 'heavy server load (HTTP 429)'; do
  printf '%s\n' "$msg" > "$ROOT/log.txt"; github_backoff_record 1 "$ROOT/log.txt"
done
github_backoff_record 0 "$ROOT/log.txt"
printf 'lint: unknown id\n' > "$ROOT/log.txt"; github_backoff_record 1 "$ROOT/log.txt"
[[ $(grep -c ' F$' "$ROOT/gh-health.tsv") == 5 && $(grep -c ' S$' "$ROOT/gh-health.tsv") == 1 ]] || fail "recording: $(cat "$ROOT/gh-health.tsv")"

# Too few outcomes: nothing changes.
: > "$ROOT/gh-health.tsv"; for _ in 1 2 3 4 5; do echo "$now F" >> "$ROOT/gh-health.tsv"; done
GH_BACKOFF_LAST=0; github_backoff_update "$now" 54
(( GH_BACKOFF_CAP == 0 && GH_BACKOFF_UNTIL == 0 )) || fail "acted on 5 outcomes"

# Mostly failing: the cap halves and admissions pause, 30 s then doubling; never below 4, pause at most 300 s.
for _ in 1 2 3 4 5 6 7; do echo "$now F" >> "$ROOT/gh-health.tsv"; done; echo "$now S" >> "$ROOT/gh-health.tsv"
GH_BACKOFF_LAST=0; github_backoff_update "$now" 54
(( GH_BACKOFF_CAP == 27 && GH_BACKOFF_PAUSE == 30 && GH_BACKOFF_UNTIL == now + 30 )) || fail "first step: $GH_BACKOFF_CAP $GH_BACKOFF_PAUSE"
RUNNING_REVIEWS=0
github_backoff_admits "$now" && fail "admitted during the pause"
github_backoff_admits $(( now + 30 )) || fail "not admitted after the pause"
RUNNING_REVIEWS=27; github_backoff_admits $(( now + 30 )) && fail "admitted at the cap"
RUNNING_REVIEWS=0
github_backoff_update $(( now + 30 )) 54   # less than a minute later: no change
(( GH_BACKOFF_CAP == 27 )) || fail "updated twice within a minute"
t=$now
for want in "13 60" "6 120" "4 240" "4 300" "4 300"; do
  t=$(( t + 60 )); for _ in 1 2 3 4 5 6 7 8; do echo "$t F" >> "$ROOT/gh-health.tsv"; done
  github_backoff_update "$t" 54
  [[ "$GH_BACKOFF_CAP $GH_BACKOFF_PAUSE" == "$want" ]] || fail "at +$(( t - now )) s: got $GH_BACKOFF_CAP $GH_BACKOFF_PAUSE, want $want"
done
grep -qE 'github backoff: [0-9]+ of [0-9]+ worker reads failed in 3 min; cap 4, admissions paused 300s' "$ROOT/merger_out.txt" || fail "no log line"

# Outcomes older than three minutes are not counted; mostly successes raise the cap by 8, then lift it.
t=$(( t + 400 )); for _ in 1 2 3 4; do echo "$t S" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$t" 20
(( GH_BACKOFF_CAP == 12 && GH_BACKOFF_PAUSE == 0 )) || fail "recovery step: $GH_BACKOFF_CAP $GH_BACKOFF_PAUSE"
t=$(( t + 60 )); echo "$t S" >> "$ROOT/gh-health.tsv"; github_backoff_update "$t" 20
(( GH_BACKOFF_CAP == 0 )) || fail "cap not lifted: $GH_BACKOFF_CAP"
grep -q 'github backoff: lifted' "$ROOT/merger_out.txt" || fail "no lift line"

# A middling failure rate changes nothing.
GH_BACKOFF_CAP=10; t=$(( t + 400 ))
for m in F F S S S S S; do echo "$t $m" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$t" 54; (( GH_BACKOFF_CAP == 10 )) || fail "middle rate changed the cap"

# Recovery during a pause ends the pause at once (the old deadline must not keep blocking admissions).
t=$(( t + 400 )); GH_BACKOFF_CAP=4; GH_BACKOFF_PAUSE=240; GH_BACKOFF_UNTIL=$(( t + 240 ))
for _ in 1 2 3 4; do echo "$t S" >> "$ROOT/gh-health.tsv"; done
github_backoff_update "$t" 54
(( GH_BACKOFF_CAP == 12 && GH_BACKOFF_PAUSE == 0 && GH_BACKOFF_UNTIL == 0 )) || fail "pause kept on recovery: $GH_BACKOFF_UNTIL"
RUNNING_REVIEWS=0; github_backoff_admits "$t" || fail "recovery still blocks admissions"

# Sparse outcomes from a capped pool of slow workers: one success and no failure still recovers;
# a failure among fewer than four outcomes holds.
t=$(( t + 400 )); GH_BACKOFF_CAP=4; echo "$t S" >> "$ROOT/gh-health.tsv"
github_backoff_update "$t" 54; (( GH_BACKOFF_CAP == 12 )) || fail "sparse success did not recover: $GH_BACKOFF_CAP"
t=$(( t + 400 )); GH_BACKOFF_CAP=4; printf '%s F\n%s S\n%s S\n' "$t" "$t" "$t" >> "$ROOT/gh-health.tsv"
github_backoff_update "$t" 54; (( GH_BACKOFF_CAP == 4 )) || fail "sparse outcomes with a failure changed the cap"

# Turning the switch off clears the cap and the pause at once.
GH_BACKOFF_UNTIL=$(( t + 999 )); rm -f "$control"; github_backoff_update "$t" 54
(( GH_BACKOFF_CAP == 0 && GH_BACKOFF_UNTIL == 0 )) || fail "switch off kept the back-off"
github_backoff_admits "$t" || fail "switch off still blocks"

# The file is trimmed when it grows.
echo "use $(( now + 3600 ))" > "$control"
for _ in $(seq 1 2100); do echo "$t S"; done >> "$ROOT/gh-health.tsv"
GH_BACKOFF_LAST=0; github_backoff_update "$t" 54
(( $(wc -l < "$ROOT/gh-health.tsv") == 400 )) || fail "not trimmed"


# 16 Dec: a gitmon fail-fast refusal pauses admissions at the next update (20 s, doubling while refusals continue,
# at most 240 s; a quiet minute resets), without changing the cap; 'head: unread' counts as a failed read.
echo "use $(( now + 86400 ))" > "$control"
: > "$ROOT/gh-health.tsv"; GH_BACKOFF_CAP=0; GH_BACKOFF_UNTIL=0; GH_BACKOFF_PAUSE=0; GH_BACKOFF_SINCE=0; GH_FF_PAUSE=0; GH_FF_SINCE=0
W1=$(mktemp -d); echo "fatal: remote error: gitmon refuses to schedule us: fail-fast:network" > "$W1/log.txt"
github_backoff_record 1 "$W1/log.txt"
grep -q ' G$' "$ROOT/gh-health.tsv" || fail "fail-fast not marked"
t=$(( t + 1000 )); sed -i "s/^[0-9]* /$t /" "$ROOT/gh-health.tsv"; GH_BACKOFF_LAST=0
github_backoff_update "$t" 54
(( GH_FF_PAUSE == 20 && GH_BACKOFF_UNTIL == t + 20 && GH_BACKOFF_CAP == 0 )) || fail "fail-fast pause: $GH_FF_PAUSE $GH_BACKOFF_UNTIL $GH_BACKOFF_CAP"
RUNNING_REVIEWS=0; ! github_backoff_admits "$t" || fail "fail-fast pause admits"
github_backoff_admits "$(( t + 20 ))" || fail "fail-fast pause outlives 20 s"
t2=$(( t + 60 )); echo "$t2 G" >> "$ROOT/gh-health.tsv"; GH_BACKOFF_LAST=0; github_backoff_update "$t2" 54
(( GH_FF_PAUSE == 40 )) || fail "repeat refusal did not double: $GH_FF_PAUSE"
GH_BACKOFF_LAST=0; github_backoff_update "$(( t2 + 61 ))" 54; (( GH_FF_PAUSE == 40 )) || fail "a refusal counted twice"
for i in 1 2 3 4 5; do t2=$(( t2 + 70 )); echo "$t2 G" >> "$ROOT/gh-health.tsv"; GH_BACKOFF_LAST=0; github_backoff_update "$t2" 54; done
(( GH_FF_PAUSE == 240 )) || fail "fail-fast pause not capped at 240: $GH_FF_PAUSE"
t2=$(( t2 + 400 )); echo "$t2 G" >> "$ROOT/gh-health.tsv"; GH_BACKOFF_LAST=0; github_backoff_update "$t2" 54
(( GH_FF_PAUSE == 20 )) || fail "quiet spell did not reset: $GH_FF_PAUSE"
mkdir -p "$ROOT/base/.github"; echo off > "$ROOT/base/.github/merger-git-backoff"
t2=$(( t2 + 400 )); echo "$t2 G" >> "$ROOT/gh-health.tsv"; GH_BACKOFF_LAST=0; GH_BACKOFF_UNTIL=0; github_backoff_update "$t2" 54
(( GH_BACKOFF_UNTIL == 0 )) || fail "switch off still pauses on fail-fast"
: > "$ROOT/gh-health.tsv"; github_backoff_record 1 "$W1/log.txt"; ! grep -q ' G$' "$ROOT/gh-health.tsv" || fail "switch off still marks"
rm -f "$ROOT/base/.github/merger-git-backoff"
echo "git_merge: the pull request's head moved (refs/pull/291423/head: unread, checked abc)" > "$W1/log.txt"
: > "$ROOT/gh-health.tsv"; github_backoff_record 1 "$W1/log.txt"; grep -q ' F$' "$ROOT/gh-health.tsv" || fail "head unread not counted"
echo "the pull request's head moved (refs/pull/12/head: 0123abc, checked abc)" > "$W1/log.txt"
: > "$ROOT/gh-health.tsv"; github_backoff_record 1 "$W1/log.txt"; [[ ! -s $ROOT/gh-health.tsv ]] || fail "a real head move counted"
rm -rf "$W1"

# merger_loop.sh loads it, records each worker and checks it at admission.
loop="$repo/tools/merger_loop.sh"
grep -q 'source "$ROOT/base/tools/merger_backoff.sh"' "$loop" || fail "not sourced"
sed -n '/^verdict() {/,/^}/p' "$loop" | grep -q 'github_backoff_record "$RC" "$W/log.txt"' || fail "verdict does not record"
admit=$(sed -n '/^  # every free slot takes/,/^  sleep 1/p' "$loop")
grep -q 'github_backoff_update "$NOW" "$TARGET_SLOTS"' <<< "$admit" || fail "dispatcher does not update"
grep -q 'github_backoff_admits "$NOW"' <<< "$admit" || fail "admission does not check"
echo "merger back-off: all checks passed"
