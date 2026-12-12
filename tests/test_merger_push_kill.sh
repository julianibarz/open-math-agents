#!/usr/bin/env bash
# The merger's push time limit (tools/merger_spacing.sh writer_transport, MERGER_PUSH_KILL) and the landed-push check
# after a cut push (tools/git_merge.sh shared_push_landed): a tip a lane pushed on top of is landed.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

# 1. writer_transport: the kill and the quiet stamp
( source "$ROOT/tools/merger_spacing.sh"
  export GITHUB_WORKSPACE=$T OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$T/clock" OMA_PUSH_GAP=0
  fixture_now=1000000000; date() { printf '%s\n' "$fixture_now"; }
  timeout() { echo "$2 $3" > "$T/kill"; shift 3; "$@"; }
  stamp() { cat "$OMA_WRITER_CLOCK" > "$T/during"; }
  check() {  # $1 MERGER_PUSH_KILL (- unset), $2 kill expected
    echo $(( fixture_now - 400 )) > "$OMA_WRITER_CLOCK"; rm -f "$T/kill" "$T/during"
    if [[ $1 == - ]]; then ( unset MERGER_PUSH_KILL; writer_transport stamp ); else MERGER_PUSH_KILL=$1 writer_transport stamp; fi
    [[ $(cat "$T/kill" 2>/dev/null) == "3 $2" ]] || echo "kill $1: $(cat "$T/kill" 2>/dev/null) (want 3 $2)"
    [[ $(cat "$T/during" 2>/dev/null) == $(( fixture_now + $2 + 10 )) ]] || echo "stamp $1: $(cat "$T/during" 2>/dev/null) (want now+$(( $2 + 10 )))"
  }
  check - 150; check 90 90; check 200 200; check 30 150; check abc 150; check 0090 150; check 999 150
) > "$T/out1" 2>&1
[[ -s $T/out1 ]] && fail "writer_transport kill/stamp: $(tr '\n' ';' < "$T/out1")"

# 2. shared_push_landed
fn=$(sed -n '/^shared_push_landed() {/,/^}/p' "$ROOT/tools/git_merge.sh")
[[ -n $fn ]] || fail "shared_push_landed not found"
( set -e; cd "$T"; export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
  git init -q -b main src; cd src; echo a > a; git add a; git commit -qm base; git rev-parse HEAD > ../main0
  echo b > b; git add b; git commit -qm group; git rev-parse HEAD > ../tip
  echo c > c; git add c; git commit -qm "[site] 1 files"; git rev-parse HEAD > ../lane
  git checkout -q -b other "$(cat ../main0)"; echo d > d; git add d; git commit -qm other; git rev-parse HEAD > ../other
  cd ..; git clone -q --bare src origin.git; git clone -q origin.git slot ) >/dev/null 2>&1 || fail "test repo"
run() {  # $1 main on the server (a sha in src), $2 MERGER_LANDED_ANCESTOR -> 0 landed / 1 not
  git -C "$T/origin.git" update-ref refs/heads/main "$1"
  ( G="git -C $T/slot"; MAIN=$(cat "$T/main0"); TIP=$(cat "$T/tip"); export MERGER_LANDED_ANCESTOR=$2
    sleep() { :; }; shared_group_main() { git -C "$T/origin.git" rev-parse refs/heads/main; }
    eval "$fn"; shared_push_landed )
}
run "$(cat "$T/tip")" 1 || fail "main == tip: landed"
run "$(cat "$T/lane")" 1 || fail "a lane's push on top of the tip: landed"
run "$(cat "$T/lane")" 0 && fail "MERGER_LANDED_ANCESTOR=0: only the exact tip, as before"
run "$(cat "$T/main0")" 1 && fail "main unmoved: not landed"
run "$(cat "$T/other")" 1 && fail "main moved elsewhere (tip not in it): not landed"
git -C "$T/slot" show-ref | grep -q landed-check && fail "refs/oma/landed-check left behind"

(( FAILS == 0 )) && echo "merger push kill: ok" || { echo "merger push kill: $FAILS FAILED"; exit 1; }
