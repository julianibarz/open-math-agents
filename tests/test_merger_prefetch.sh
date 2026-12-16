#!/usr/bin/env bash
# tools/merger_prefetch.sh (16 Dec): the dispatcher fetches the next queued heads per chunk into write-once stages;
# a review takes its exact head from there (files.json, the head's objects in its slot) or keeps today's path.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fails=0; ok() { echo "ok: $1"; }; bad() { echo "FAIL: $1"; fails=$((fails + 1)); }
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=protocol.file.allow GIT_CONFIG_VALUE_0=always
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_NOSYSTEM=1
# origin: main with a few statements and proofs, and three pull requests adding one proof each (one gone later)
O=$T/origin.git; git init -q --bare -b main "$O"
git -C "$O" config uploadpack.allowFilter true; git -C "$O" config uploadpack.allowAnySHA1InWant true
S=$T/src; git init -q -b main "$S"
mkdir -p "$S/proofs" "$S/statements" "$S/tools"
for i in 1 2 3 4 5; do echo "theorem s$i : True := trivial" > "$S/statements/S$i.lean"; done
echo "x" > "$S/proofs/Old.lean"
git -C "$S" add -A && git -C "$S" commit -qm base && git -C "$S" push -q "$O" main
BASE_SHA=$(git -C "$S" rev-parse HEAD)
declare -A HEADS=()
for n in 101 102 103; do
  git -C "$S" checkout -q -b "pr$n" "$BASE_SHA"
  echo "proof $n" > "$S/proofs/P$n.lean"; git -C "$S" add -A; git -C "$S" commit -qm "p$n"
  HEADS[$n]=$(git -C "$S" rev-parse HEAD); git -C "$S" push -q "$O" "HEAD:refs/pull/$n/head"
done
git -C "$S" checkout -q main; echo "m2" > "$S/statements/S6.lean"; git -C "$S" add -A; git -C "$S" commit -qm m2; git -C "$S" push -q "$O" main
MAIN2=$(git -C "$S" rev-parse HEAD)
# the runner: ROOT with base (a clone with the trusted tools), queue rows, the switch
ROOT=$T/ws; mkdir -p "$ROOT/done"; git clone -q --depth 1 "file://$O" "$ROOT/base"
mkdir -p "$ROOT/base/tools" "$ROOT/base/.github"; cp "$repo"/tools/merger_prefetch.sh "$repo"/tools/batch_heads.py "$ROOT/base/tools/"
echo use > "$ROOT/base/.github/merger-wave-prefetch"
row() { printf 'r%s\t%s\t1\turl\tupd\tsuccess\tAdd proof #%s\tordinary\n' "$1" "$2" "$1"; }
{ row 101 "${HEADS[101]}"; row 102 "${HEADS[102]}"; row 103 0123456789012345678901234567890123456789
  printf 'r9\t%s\t1\turl\tupd\tsuccess\tno number here\tordinary\n' "${HEADS[101]}"; } > "$ROOT/queue.tsv"
export ROOT
source "$ROOT/base/tools/merger_prefetch.sh"
( cd "$ROOT"; prefetch_pass "$(date +%s)" ) > "$T/pass.out" 2>&1
cat "$T/pass.out"
[[ $(wc -l < "$ROOT/heads/index.tsv") == 2 ]] && grep -q "^101 ${HEADS[101]} " "$ROOT/heads/index.tsv" &&
  grep -q "^102 ${HEADS[102]} " "$ROOT/heads/index.tsv" && ok "advertised heads indexed, moved head (103) dropped, chunk survives" ||
  bad "index: $(cat "$ROOT/heads/index.tsv" 2>/dev/null)"
grep -q '3 asked, 2 advertised, 2 ready' "$T/pass.out" && ok "one log line per chunk" || bad "log line"
stage=$(awk '$1 == 101 {print $3}' "$ROOT/heads/index.tsv")
git --no-lazy-fetch --git-dir="$stage" cat-file -e "$(git -C "$S" rev-parse "${HEADS[101]}:proofs/P101.lean")" &&
  ok "the added blob is in the stage" || bad "blob missing from stage"
nb=$(git --git-dir="$stage" cat-file --batch-all-objects --batch-check='%(objecttype)' | grep -c '^blob$')
(( nb == 2 )) && ok "only the 2 added blobs fetched" || bad "stage holds $nb blobs"
[[ $(git --git-dir="$stage" rev-parse refs/m) == "$MAIN2" ]] && ok "main fetched in the same chunk" || bad "main"
# a second pass asks nothing new
( cd "$ROOT"; prefetch_pass "$(date +%s)" ) > "$T/pass2.out" 2>&1
[[ $(wc -l < "$ROOT/heads/index.tsv") == 2 ]] && ! grep -q 'asked' "$T/pass2.out" && ok "indexed heads not fetched again" || bad "refetch: $(cat "$T/pass2.out")"
# the review side: a slot repository (a shallow clone of main) gets the head without asking origin
W=$ROOT/work_1; mkdir -p "$W"; git clone -q --depth 1 "file://$O" "$W/base"; mv "$O" "$O.away"
mkdir -p "$W/base/tools"; cp "$repo/tools/batch_heads.py" "$W/base/tools/"   # origin unreachable now
main_graph() { HEAD_GRAPH=$T/graph.git; [[ -d $HEAD_GRAPH ]] || { git clone -q --bare "$S" "$HEAD_GRAPH"; }; }
( cd "$W"; export GITHUB_WORKSPACE=$ROOT PR=101 HEAD_SHA=${HEADS[101]}; prefetched_head; echo "rc=$?" ) > "$T/r1" 2>&1
grep -q 'rc=0' "$T/r1" && grep -q '"proofs/P101.lean"' "$W/files.json" && [[ $(cat "$W/mergebase.txt") == "$MAIN2" ]] &&
  [[ $(git -C "$W/base" cat-file blob "${HEADS[101]}:proofs/P101.lean") == "proof 101" ]] &&
  ok "review: files.json, merge base and the head's file in the slot, no origin" || bad "review: $(cat "$T/r1") $(cat "$W/files.json" 2>/dev/null)"
[[ -z $(git -C "$W/base" for-each-ref --contains "${HEADS[101]}" 2>/dev/null) ]] && ok "no ref left on the head" || bad "ref left"
loose=$(git -C "$W/base" count-objects | cut -d' ' -f1)
(( loose == 4 )) && ok "slot got the head's 4 new objects only (commit, 2 trees, blob)" || bad "slot got $loose objects"
# misses: other head, stale row, switch off
( cd "$W"; export GITHUB_WORKSPACE=$ROOT PR=101 HEAD_SHA=${HEADS[102]}; prefetched_head; echo "rc=$?" ) > "$T/r2" 2>&1
grep -q 'rc=1' "$T/r2" && ok "another head: today's path" || bad "wrong head used"
( cd "$W"; export GITHUB_WORKSPACE=$ROOT PR=102 HEAD_SHA=${HEADS[102]} MERGER_PREFETCH_AGE=-1; prefetched_head; echo "rc=$?" ) > "$T/r3" 2>&1
grep -q 'rc=1' "$T/r3" && ok "too old: today's path" || bad "stale stage used"
echo off > "$ROOT/base/.github/merger-wave-prefetch"
( cd "$W"; export GITHUB_WORKSPACE=$ROOT PR=102 HEAD_SHA=${HEADS[102]}; prefetched_head; echo "rc=$?" ) > "$T/r4" 2>&1
grep -q 'rc=1' "$T/r4" && ok "switch off: today's path" || bad "switch off ignored"
# a failed fetch (origin gone) leaves no stage and no index row
echo use > "$ROOT/base/.github/merger-wave-prefetch"; row 104 "${HEADS[101]}" >> "$ROOT/queue.tsv"
( cd "$ROOT"; prefetch_pass "$(date +%s)" ) > "$T/pass3.out" 2>&1
grep -q 'ls-remote of [0-9]* heads failed' "$T/pass3.out" && [[ $(wc -l < "$ROOT/heads/index.tsv") == 2 ]] &&
  ok "unreachable origin: logged, nothing indexed" || bad "failed pass: $(cat "$T/pass3.out")"
# old stages and their rows are deleted
( cd "$ROOT"; MERGER_PREFETCH_KEEP=-1 prefetch_pass "$(date +%s)" ) > /dev/null 2>&1
[[ ! -s $ROOT/heads/index.tsv ]] && ! ls -d "$ROOT"/heads/s.* >/dev/null 2>&1 && ok "old stages removed" || bad "cleanup"
# wiring
grep -q 'source "$ROOT/base/tools/merger_prefetch.sh"' "$repo/tools/merger_loop.sh" &&
  grep -q 'prefetch_maybe_start "$NOW"' "$repo/tools/merger_loop.sh" &&
  grep -q 'source base/tools/merger_prefetch.sh' "$repo/tools/verdict_one.sh" &&
  grep -q 'if prefetched_head 2>/dev/null; then' "$repo/tools/verdict_one.sh" && ok "wired" || bad "wiring"
[[ $(cat "$repo/.github/merger-wave-prefetch") == off ]] && ok "ships off" || bad "ships on"
(( fails == 0 )) && echo "merger prefetch: all checks passed" || { echo "merger prefetch: $fails failed"; exit 1; }
