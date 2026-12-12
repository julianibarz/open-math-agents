#!/usr/bin/env bash
# After waiting behind an earlier review of the same file (order "same"), a new file listed at the LIVE main is
# decided "already on main" at once (tools/verdict_one.sh, postorderonmain). Only an exact "file <path>" answer for
# the exact live commit counts; anything else takes the usual path.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
awk '/# Waited behind an earlier review of the same file/{f=1} f{print} f && /^        fi$/{exit}' "$root/tools/verdict_one.sh" > "$D/block.sh"
grep -q 'tick postorderonmain' "$D/block.sh"
live=$(printf '%040x' 42)
post() {  # $1 FPATH; remaining args: VAR=value overrides. Prints EARLY_ON_MAIN, lint_main, the ticket path and ticks.
  ( cd "$D"; rm -f ticket.path; ticks=""; mkdir -p base/.github
    tick() { ticks+=" $1"; }
    timeout() { shift 3; "$@"; }
    LS="$live	refs/heads/main" ANSWER=""
    git() { [[ $* == "-C base ls-remote --refs origin refs/heads/main" ]] && printf '%s\n' "$LS"; }
    gh() { echo "$*" >> "$D/gh.log"; [[ $2 == "repos/o/r/contents/${ENC:-$FPATH}?ref=$live" && -n $ANSWER ]] && printf '%s\n' "$ANSWER"; }
    FPATH=$1; shift
    ORDER_RESULT=same MODE=new WRITER_ADMISSION="" REPO=o/r OMA_ORDER_TICKET="$D/ticket" EARLY_ON_MAIN=0 lint_main=old
    ANSWER="file $FPATH"
    for kv in "$@"; do printf -v "${kv%%=*}" "%s" "${kv#*=}"; done
    source "$D/block.sh"
    printf '%s %s %s%s\n' "$EARLY_ON_MAIN" "$lint_main" "$(cat ticket.path 2>/dev/null || echo -)" "$ticks" )
}
[[ $(post proofs/on.lean) == "1 $live none postorderonmain" ]]
[[ $(post "proofs/it's.lean" ENC="proofs/it%27s.lean") == "1 $live none postorderonmain" ]]
[[ $(post proofs/on.lean ANSWER=) == "0 old -" ]]                              # 404 / no answer
[[ $(post proofs/on.lean ANSWER="dir proofs/on.lean") == "0 old -" ]]          # not a file
[[ $(post proofs/on.lean ANSWER="file proofs/other.lean") == "0 old -" ]]      # another path
[[ $(post proofs/on.lean LS=) == "0 old -" ]]                                  # live main unreadable
[[ $(post proofs/on.lean LS="zz	refs/heads/main") == "0 old -" ]]              # not a sha
[[ $(post proofs/on.lean ORDER_RESULT=clear) == "0 old -" ]]
[[ $(post proofs/on.lean ORDER_RESULT=unknown) == "0 old -" ]]
[[ $(post proofs/on.lean MODE=replace) == "0 old -" ]]
[[ $(post proofs/on.lean WRITER_ADMISSION=use) == "0 old -" ]]
[[ $(post proofs/on.lean MERGER_POST_ORDER_ON_MAIN=0) == "0 old -" ]]
mkdir -p "$D/base/.github"; echo off > "$D/base/.github/merger-post-order-on-main"
[[ $(post proofs/on.lean) == "0 old -" ]]                                      # the control file
rm "$D/base/.github/merger-post-order-on-main"
[[ $(post proofs/on.lean) == "1 $live none postorderonmain" ]]
# Decided early, the rest is the early-on-main path: no writer guard, GMRC=2 "already on main"
v="$root/tools/verdict_one.sh"
grep -q '^    if (( ! ${EARLY_ON_MAIN:-0} )) && \[\[ -n ${OMA_WRITER_TURN:-}' "$v"
grep -q '^      (( ! ${EARLY_ON_MAIN:-0} )) || GMRC=2$' "$v"
echo "test_verdict_post_order: ok"
