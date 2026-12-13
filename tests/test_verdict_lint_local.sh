#!/usr/bin/env bash
# verdict_one.sh local_lint_main / lint_live_retry (13 Dec): lint on the runner's freshly read main, no fetch; a lint
# failure there is checked on live main, and an unreadable live main gives no verdict (exit 1), never a rejection.
set -u
cd "$(dirname "$0")/.."
TOP=$PWD; fail=0
ok() { echo "ok: $*"; }; bad() { echo "FAIL: $*"; fail=1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
WS=$T/ws; mkdir -p "$WS/base"; git -C "$WS/base" init -q -b main
mkdir -p "$WS/base/statements" "$WS/base/reductions" "$WS/base/data" "$WS/base/proofs"
echo s1 > "$WS/base/statements/A.lean"; echo r > "$WS/base/reductions/R.lean"; echo '{}' > "$WS/base/data/catalog.json"; echo p > "$WS/base/proofs/A.lean"
git -C "$WS/base" add -A && git -C "$WS/base" commit -qm main
SHA=$(git -C "$WS/base" rev-parse HEAD); : > "$WS/base.lock"
W=$T/work_1; mkdir -p "$W/base/statements" "$W/base/data"; echo stale > "$W/base/statements/OLD.lean"
eval "$(sed -n '/^local_lint_main() {/,/^}/p;/^lint_live_retry() {/,/^}/p' tools/verdict_one.sh)"
tick() { TICKS+=" $1"; }
run() {  # $1 stamp age (s) or '' for none, $2 sha in the stamp; prints rc lint_main flag
  ( cd "$W"; export GITHUB_WORKSPACE=$WS FPATH=${FPATH:-proofs/A.lean}; WRITER_ADMISSION=${WA:-}; lint_main=""; LINT_MAIN_HAS_FPATH=0
    rm -f "$WS/base_refreshed_at"; [[ -z $1 ]] || printf '%s %s\n' $(( $(date -u +%s) - $1 )) "$2" > "$WS/base_refreshed_at"
    local_lint_main; echo "$? ${lint_main:-none} $LINT_MAIN_HAS_FPATH" )
}
[[ $(run 10 "$SHA") == "0 $SHA 1" ]] && ok "fresh stamp: runner main used" || bad "fresh: $(run 10 "$SHA")"
[[ -f $W/base/statements/A.lean && ! -e $W/base/statements/OLD.lean ]] && ok "statements copied, stale file gone" || bad "copy"
[[ ! -d $W/base/.git || -z $(ls "$W/base/.git/objects/pack" 2>/dev/null) ]] && ok "no git objects written" || bad "objects written"
[[ $(FPATH=proofs/B.lean run 10 "$SHA") == "0 $SHA 0" ]] && ok "file not on runner main: flag 0" || bad "flag"
[[ $(run 200 "$SHA") == 1* ]] && ok "stale stamp: not used" || bad "stale stamp used"
[[ $(run 10 0123456789012345678901234567890123456789) == 1* ]] && ok "stamp of another HEAD: not used" || bad "sha mismatch used"
[[ $(run '' "$SHA") == 1* ]] && ok "no stamp: not used" || bad "no stamp used"
[[ $(WA=use run 10 "$SHA") == 1* ]] && ok "durable-writer admission: not used" || bad "writer admission used"
[[ $(MERGER_LOCAL_MAIN=0 run 10 "$SHA") == 1* ]] && ok "env off" || bad "env off ignored"
mkdir -p "$WS/base/.github"; echo off > "$WS/base/.github/merger-local-main"
[[ $(run 10 "$SHA") == 1* ]] && ok "switch off" || bad "switch off ignored"; rm -f "$WS/base/.github/merger-local-main"
# a refresh holding base.lock exclusively: give up within ~5 s, never copy a half-reset tree
( flock -x 9; sleep 8 ) 9< "$WS/base.lock" & sleep 0.3; t0=$(date +%s)
[[ $(run 10 "$SHA") == 1* ]] && (( $(date +%s) - t0 <= 7 )) && ok "busy lock: falls back" || bad "busy lock"
wait
# lint_live_retry
out=$(cd "$W"; lint_main_live=1; lint_live_retry; echo "rc=$?")
[[ $out == *rc=1 ]] && ok "live main lint failure: no second try" || bad "retry on live: $out"
mkdir -p "$W/base"; git -C "$W/base" init -q 2>/dev/null; git -C "$W/base" remote add origin "$T/nowhere" 2>/dev/null
( cd "$W"; FPATH=proofs/A.lean; lint_main_live=0; trusted_lint() { echo LINTED; return 0; }; lint_live_retry; echo "rc=$?" ) > "$T/o" 2>&1; rc=$?
[[ $rc == 1 ]] && ! grep -q 'rc=' "$T/o" && grep -q 'no verdict' "$T/o" && ok "live main unreadable: exit 1, no verdict" || bad "unreadable live: rc $rc $(cat "$T/o")"
git -C "$W/base" remote set-url origin "file://$WS/base"
mkdir -p "$W/base/proofs"; echo mine > "$W/base/proofs/A.lean"
( cd "$W"; FPATH=proofs/A.lean; lint_main_live=0; trusted_lint() { echo "LINTED $(cat base/proofs/A.lean) $(cat base/statements/A.lean)"; return 0; }
  lint_live_retry; echo "rc=$? live=$lint_main_live" ) > "$T/o" 2>&1
grep -q 'LINTED mine s1' "$T/o" && grep -q 'rc=0 live=1' "$T/o" && ok "lint again on live main, the checked file kept" || bad "live relint: $(cat "$T/o")"
grep -q 'elif ! trusted_lint && ! lint_live_retry; then' tools/verdict_one.sh && ok "reject only after the live retry" || bad "lint call site"
(( fail == 0 )) && echo "verdict lint local main: all checks passed"
exit $fail
