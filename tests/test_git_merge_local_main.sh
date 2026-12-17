#!/usr/bin/env bash
# The leader copies the live-confirmed main from the runner base or a worker slot (copy_local_main, 17 Dec) instead of
# fetching it from GitHub, and confirm_paced_refs reads refs through the API first when merger-api-refs is on.
set -euo pipefail
unset OMA_LOCAL_MAIN_COPY OMA_LOCAL_MAIN_TIMEOUT OMA_PACED_API_FIRST OMA_SLOT_BATCH_FASTPACK OMA_SLOT_BATCH_FASTPACK_MIN_MB
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
eval "$(sed -n '/^slot_batch_limit() {/,/^}/p;/^fetch_slot_batch() (/,/^)/p;/^local_main_limit() {/,/^}/p;/^copy_local_main() {/,/^}/p;/^confirm_paced_refs() {/,/^}/p' "$ROOT/tools/git_merge.sh")"
for f in slot_batch_limit fetch_slot_batch local_main_limit copy_local_main confirm_paced_refs; do declare -F "$f" >/dev/null; done
gm_tick() { echo "$1" >> "$W/ticks"; }
# limit clamps
[[ $(local_main_limit) == 20 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=3 local_main_limit) == 5 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=99 local_main_limit) == 30 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=abc local_main_limit) == 20 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=007 local_main_limit) == 20 ]]
[[ $(OMA_LOCAL_MAIN_TIMEOUT=08 local_main_limit) == 8 ]]
# the wait budgets count it
[[ $(grep -c '+ 120 + $(local_main_limit) < 1200' "$ROOT/tools/git_merge.sh") == 2 ]]
# runner layout: an upstream, a shallow leader slot on an older main, the runner base and a worker slot on newer mains
cd "$W"
git init -q -b main up && ( cd up && mkdir proofs && echo a > proofs/a.lean && git add -A && git commit -qm m1 )
export GITHUB_WORKSPACE=$W/ws; mkdir -p "$GITHUB_WORKSPACE"
git clone -q --bare --depth 1 "file://$W/up" "$GITHUB_WORKSPACE/base_1/.git"
( cd up && echo b > proofs/b.lean && git add -A && git commit -qm m2 )
m2=$(git -C up rev-parse HEAD)
git clone -q "$W/up" "$GITHUB_WORKSPACE/base"
( cd up && echo c > proofs/c.lean && git add -A && git commit -qm m3 )
m3=$(git -C up rev-parse HEAD)
git clone -q --bare "$W/up" "$GITHUB_WORKSPACE/base_2/.git"
MYREPO=$GITHUB_WORKSPACE/base_1/.git; G="git --git-dir=$MYREPO"
! $G --no-lazy-fetch cat-file -e "$m2^{commit}" 2>/dev/null
# switch off: nothing copied
! OMA_LOCAL_MAIN_COPY=0 copy_local_main "$m2"
! $G --no-lazy-fetch cat-file -e "$m2^{commit}" 2>/dev/null
# from the runner base
: > ticks; copy_local_main "$m2"
$G --no-lazy-fetch cat-file -e "$m2^{commit}"
[[ $(cat ticks) == gmmainlocal ]]
# from a worker slot (the base does not have it)
: > ticks; copy_local_main "$m3"
$G --no-lazy-fetch cat-file -e "$m3^{commit}"
$G --no-lazy-fetch cat-file -e "$m3:proofs/c.lean"
[[ $(cat ticks) == gmmainlocal ]]
# a slot with alternates is never a source; an unknown commit is not found (no tick, no GitHub-free claim)
( cd up && echo d > proofs/d.lean && git add -A && git commit -qm m4 )
m4=$(git -C up rev-parse HEAD)
git clone -q --bare "$W/up" "$GITHUB_WORKSPACE/base_3/.git"
echo "$W/up/.git/objects" > "$GITHUB_WORKSPACE/base_3/.git/objects/info/alternates"
: > ticks; ! copy_local_main "$m4"; [[ ! -s ticks ]]
! copy_local_main 0123456789012345678901234567890123456789
! copy_local_main not-a-sha
# a copy that fails (limit hit) is reported and leaves the GitHub path to the caller
rm -f "$GITHUB_WORKSPACE/base_3/.git/objects/info/alternates"
timeout() { return 124; }
: > ticks; ! copy_local_main "$m4"; [[ $(cat ticks) == gmmainlocalfail ]]
unset -f timeout
# confirm_paced_refs: API first when merger-api-refs is on; the Git reads are not run
mkdir -p "$GITHUB_WORKSPACE/base/.github" spool/req
Q=$W/spool
printf '7\t%s\tproofs/x.lean\tnew\t1\tx\t-\n' 1111111111111111111111111111111111111111 > spool/req/7
api_refs_on() { [[ $(cat "$GITHUB_WORKSPACE/base/.github/merger-api-refs" 2>/dev/null) == on ]]; }
python3() {
  case "$*" in
    *--api-refs*) printf '%s\trefs/heads/main\n%s\trefs/pull/7/head\n' "$m4" 1111111111111111111111111111111111111111 ;;
    *--paced-group*) echo paced >> "$W/gitreads"; return 1 ;;
  esac
}
finish_group() { echo "$*" >> "$W/deferred"; }
FETCH_TIMEOUT=90
fetch_paced_refs() { return 1; }
confirm_oldest_paced_refs() { return 1; }
echo on > "$GITHUB_WORKSPACE/base/.github/merger-api-refs"
REQS=(7); group_refs=(refs/heads/main refs/pull/7/head); transfer_note=""; live_api=0; : > ticks; : > gitreads
confirm_paced_refs
[[ $MAIN == "$m4" && ${REQS[*]} == 7 && $live_api == 1 && $transfer_note == ' live=api' && ! -s gitreads ]]
[[ $(cat ticks) == gmrefsapi ]]
# OMA_PACED_API_FIRST=0: Git first (here it fails, then the API fallback answers)
REQS=(7); transfer_note=""; live_api=0; : > ticks; : > gitreads
G=false OMA_PACED_API_FIRST=0 confirm_paced_refs
[[ $MAIN == "$m4" && -s gitreads && ! -s ticks && $live_api == 1 ]]
# merger-api-refs off: Git first
echo off > "$GITHUB_WORKSPACE/base/.github/merger-api-refs"
REQS=(7); transfer_note=""; live_api=0; : > gitreads
G=false confirm_paced_refs || :
[[ -s gitreads && $live_api == 0 ]]
echo "test_git_merge_local_main: ok"
