#!/usr/bin/env bash
# The lanes' side of the land audit (Phase C, C1a), tools/batch_check.sh: with BATCH_REMOTE=1 the checking server's
# clear accept is kept (remote_check) and its record names it ("checker": "remote", read by tools/land_audit.py from the
# census); with .github/land-audit-stop on the main the file was prepared on, or on the worker's checkout, it is never
# kept (as BATCH_REMOTE=0: checked here), logged once; a tree that cannot be read counts as the stop; a local verdict
# never carries the checker. (tools/site_batch.sh's side: tests/test_site_batch_remote.sh cases 92-94.)
# Run: bash tests/test_land_audit_lanes.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
# the functions under test, from the script itself (its top level needs a whole worker)
for f in log secs land_stopped remote_check record refresh_worker_main; do
  src=$(awk -v f="$f" '$0 ~ "^" f "\\(\\) \\{" { p = 1 } p { print } p && /^}/ { exit }' "$here/tools/batch_check.sh")
  [[ -n $src ]] || { fail "$f not found in tools/batch_check.sh"; continue; }
  eval "$src"
done
declare -F land_stopped remote_check record > /dev/null || { echo "FAIL: functions missing"; exit 1; }

git init -q -b main "$fx/origin"; mkdir -p "$fx/origin/statements"; echo s > "$fx/origin/statements/a.lean"
git -C "$fx/origin" add -A && git -C "$fx/origin" commit -qm main
C0=$(git -C "$fx/origin" rev-parse HEAD)
mkdir -p "$fx/origin/.github"; echo "stop 1 x y site" > "$fx/origin/.github/land-audit-stop"
git -C "$fx/origin" add -A && git -C "$fx/origin" commit -qm "Land audit stop"
C1=$(git -C "$fx/origin" rev-parse HEAD)
export WS="$fx/ws" BC="$fx/bc"; mkdir -p "$BC"
git clone -q "$fx/origin" "$WS"; git -C "$WS" checkout -q "$C0"

F=statements/n1.lean
mkwork() {   # $1 the main the file was prepared on
  W="$fx/w"; rm -rf "$W"; mkdir -p "$W/root/tools"
  printf 'theorem n1 : True := trivial\n' > "$W/submission.lean"; echo "$F" > "$W/file"; echo "$1" > "$W/main_commit"
  jq -nc --arg f "$F" '{ok: true, file: $f, problem: "n1", kind: "statement", polarity: null}' > "$W/lint.json"
  # the checking server: a clear accept of these bytes against the main sent
  cat > "$W/root/tools/leanfast.py" <<'PY'
import hashlib, json, os, sys
f = sys.argv[-1]; c = sys.argv[sys.argv.index("--commit") + 1]
open(os.environ["LF_CALLS"], "a").write(f + "\n")
print(json.dumps({"verdict": "accepted", "id": f, "path": f, "state": "done", "content_sha256": hashlib.sha256(open(f, "rb").read()).hexdigest(),
                  "env_commit": c, "env_pinned": True, "parity": "reviewed", "checks": ["compile"], "timed_out": False}))
PY
}
export CMD=worker BATCH_REMOTE=1 LEANFAST_URL=http://lf LEANFAST_KEY_ID=k LEANFAST_SECRET=s LF_CALLS="$fx/lfcalls"

# 1. No stop: the server's accept is kept, and named in the record
mkwork "$C0"; : > "$fx/lfcalls"
if remote_check "$W"; then
  jq -e '.verdict == "accepted" and .checker == "remote"' "$W/verdict.json" > /dev/null || fail "1: $(cat "$W/verdict.json")"
else fail "1: the server's accept not kept"; fi
[[ $(wc -l < "$fx/lfcalls") == 1 ]] || fail "1: the server not asked"
record "$W" 41 "$C0" "$(printf 'a%.0s' {1..40})" > /dev/null
jq -e 'select(.pr == 41) | .checker == "remote" and .verdict == "accepted"' "$BC/verdicts.jsonl" > /dev/null || fail "1: the record: $(cat "$BC/verdicts.jsonl")"
[[ ! -e $BC/land-stop.logged ]] || fail "1: a stop logged with none on main"

# 2. The stop on the main the file was prepared on: never kept, the server not asked, logged once
mkwork "$C1"; : > "$fx/lfcalls"
out=$(remote_check "$W") && fail "2: kept under the stop"
[[ ! -e $W/verdict.json && ! -s $fx/lfcalls ]] || fail "2: the server asked or a verdict written"
grep -q "land audit stop" <<< "$out" || fail "2: not logged: $out"
out=$(remote_check "$W"); ! grep -q "land audit stop" <<< "$out" || fail "2: logged twice"

# 3. The stop on the worker's checkout only (main refreshed since the file was prepared): never kept
rm -f "$BC/land-stop.logged"; git -C "$WS" checkout -q "$C1"; mkwork "$C0"; : > "$fx/lfcalls"
remote_check "$W" > /dev/null && fail "3: kept with the stop on the worker's main"
git -C "$WS" checkout -q "$C0"

# 4. A main that cannot be read: counted as the stop
mkwork 0123456789012345678901234567890123456789; : > "$fx/lfcalls"
remote_check "$W" > /dev/null && fail "4: kept on an unreadable main"
land_stopped 0123456789012345678901234567890123456789 > /dev/null || fail "4: land_stopped on an unreadable main"
land_stopped "$C0" > /dev/null && fail "4: land_stopped without the stop"

# 5. BATCH_REMOTE=0 (or no key): as before, nothing asked, nothing read
mkwork "$C0"; : > "$fx/lfcalls"
BATCH_REMOTE=0 remote_check "$W" && fail "5: BATCH_REMOTE=0 kept an accept"
[[ ! -s $fx/lfcalls ]] || fail "5: the server asked with BATCH_REMOTE=0"

# 6. A local verdict never carries the checker (a rejection naming it neither)
mkwork "$C0"; echo '{"verdict":"accepted","reason":"kernel accepted","problem":"n1","kind":"statement"}' > "$W/verdict.json"
record "$W" 42 "$C0" "$(printf 'b%.0s' {1..40})" > /dev/null
jq -e 'select(.pr == 42) | has("checker") | not' "$BC/verdicts.jsonl" > /dev/null || fail "6: a local verdict named remote"
echo '{"verdict":"rejected","reason":"x","checker":"remote"}' > "$W/verdict.json"
record "$W" 43 "$C0" "$(printf 'c%.0s' {1..40})" > /dev/null
jq -e 'select(.pr == 43) | has("checker") | not' "$BC/verdicts.jsonl" > /dev/null || fail "6: a rejection named remote"

# ---- round 1 ----
# 7. The stop reaching main while the server checks (the checkout refreshed meanwhile): its accept is not kept
mkwork "$C0"; : > "$fx/lfcalls"; rm -f "$BC/land-stop.logged"
cat >> "$W/root/tools/leanfast.py" <<'PY'
import subprocess
subprocess.run(["git", "-C", os.environ["WS"], "checkout", "-q", os.environ["C1"]])
PY
out=$(C1=$C1 remote_check "$W") && fail "7: kept with the stop reaching main during the check"
[[ $(wc -l < "$fx/lfcalls") == 1 && ! -e $W/verdict.json ]] || fail "7: the server not asked, or a verdict written"
grep -q "the land audit stop holds now" <<< "$out" || fail "7: not said: $out"
git -C "$WS" checkout -q "$C0"

# 8. A refresh of the worker's main that fails counts as the stop until one succeeds
read_extra_lane() { :; }
rm -f "$BC/land-stop.logged"
git -C "$WS" remote set-url origin "$fx/nowhere"
refresh_worker_main && fail "8: a refresh with no origin succeeded"
[[ -e $BC/main-refresh-failed ]] || fail "8: the failed refresh not marked"
mkwork "$C0"; : > "$fx/lfcalls"
remote_check "$W" > /dev/null && fail "8: kept after a failed refresh"
[[ ! -s $fx/lfcalls ]] || fail "8: the server asked after a failed refresh"
git -C "$WS" remote set-url origin "$fx/origin"
git -C "$fx/origin" checkout -q -b side "$C0" 2>/dev/null; git -C "$fx/origin" branch -f main "$C0"
refresh_worker_main || fail "8: the refresh failed"
[[ ! -e $BC/main-refresh-failed ]] || fail "8: a good refresh did not clear the mark"
mkwork "$C0"; : > "$fx/lfcalls"
remote_check "$W" > /dev/null || fail "8: not kept once main was refreshed again"
git -C "$fx/origin" branch -f main "$C1"; git -C "$WS" checkout -q "$C0"

# 9. A remote accept's record names the main the server checked it on (env_commit); the merger side
# (tools/batch_verdicts.sh) carries "checker" and "env_commit" into verdict.json, and nothing else changes
mkwork "$C0"; remote_check "$W" > /dev/null || fail "9: not kept"
record "$W" 44 "$C0" "$(printf 'd%.0s' {1..40})" > /dev/null
jq -e --arg c "$C0" 'select(.pr == 44) | .checker == "remote" and .env_commit == $c' "$BC/verdicts.jsonl" > /dev/null ||
  fail "9: the record: $(grep '"pr": 44' "$BC/verdicts.jsonl")"
R="$fx/merger"; mkdir -p "$R/bin" "$R/base/tools" "$R/batchv/art" "$R/done"; date +%s > "$R/batchv/last_full"
cat > "$R/bin/gh" <<'MOCK'
#!/bin/sh
case "$2" in
  *'actions/artifacts?per_page='*) printf '24\tbv-0\t42\n' ;;
  *'actions/runs/42') echo 'https://github.com/fixture/repo/actions/runs/42' ;;
  *) exit 1 ;;
esac
MOCK
printf '#!/bin/sh\ncat "$ROOT/refs"\n' > "$R/bin/git"; chmod +x "$R/bin/"*
hd=$(printf 'e%.0s' {1..40}); hs=$(printf 'f%.0s' {1..40})
printf '%s\trefs/pull/51/head\n%s\trefs/pull/52/head\n' "$hd" "$hs" > "$R/refs"
{ printf '{"pr":51,"head":"%s","t":1,"verdict":"accepted","problem":"n1","kind":"statement","polarity":null,"reason":"","checker":"remote","env_commit":"%s"}\n' "$hd" "$C0"
  printf '{"pr":52,"head":"%s","t":1,"verdict":"accepted","problem":"n2","kind":"statement","polarity":null,"reason":""}\n' "$hs"; } > "$R/batchv/art/24.jsonl"
( export ROOT=$R START=0 FLOOR=0 REPO=fixture/repo PATH="$R/bin:$PATH"; bash "$here/tools/batch_verdicts.sh" > "$R/rows" ) || fail "9: batch_verdicts.sh failed"
v51="$R/batch/b51-${hd:0:12}/verdict.json"; v52="$R/batch/b52-${hs:0:12}/verdict.json"
jq -e --arg c "$C0" '.checker == "remote" and .env_commit == $c and .verdict == "accepted"' "$v51" > /dev/null 2>&1 || fail "9: the checker not carried: $(cat "$v51" 2>/dev/null)"
[[ $(cat "$v52" 2>/dev/null) == '{"verdict": "accepted", "reason": "", "problem": "n2", "kind": "statement", "polarity": null}' ]] ||
  fail "9: a stock accept's verdict.json changed: $(cat "$v52" 2>/dev/null)"
! jq -e 'has("checker")' "$R/batch/b51-${hd:0:12}/order.json" > /dev/null 2>&1 || fail "9: order.json carries the checker"

# 10. tools/verdict_one.sh: a remote accept while the stop is on main is held (no merge, no rejection: kept as a fault
# so the batch checker checks it again with the stock check); without the stop it is named for the landing's message
# (LAND_AUDIT_REMOTE, which tools/git_merge.sh writes as the Land-audit line)
hunk=$(awk '/^# The land audit \(tools\/land_audit.py\): an accept of the checking server/{p=1} /^# The trusted head and one-file diff/{p=0} p' "$here/tools/verdict_one.sh")
[[ -n $hunk ]] || fail "10: the hunk not found in tools/verdict_one.sh"
V="$fx/v1"; mkdir -p "$V/artifact" "$V/base/.github"; cp "$v51" "$V/artifact/verdict.json"
vrun() { ( cd "$V" && prepath_disarm() { :; }; VERDICT=accepted; GITHUB_WORKSPACE=$V; unset LAND_AUDIT_REMOTE; eval "$hunk"; echo "LAR=${LAND_AUDIT_REMOTE:-}" ); }
out=$(vrun); [[ ! -e $V/proof-fault.flag && $out == "LAR=$C0" ]] || fail "10: no stop: $out"
echo stop > "$V/base/.github/land-audit-stop"
out=$(vrun); [[ -e $V/proof-fault.flag && $out == "held: land audit stop"* && $out != *LAR=* ]] || fail "10: under the stop: $out"
rm -f "$V/proof-fault.flag"; cp "$v52" "$V/artifact/verdict.json"
out=$(vrun); [[ ! -e $V/proof-fault.flag && $out == "LAR=" ]] || fail "10: a stock accept under the stop: $out"
gmsg=$(awk '/^MSG="\$\{TITLE:-\$FPATH\} \(#\$PR\)"$/{p=1} p{print} p && /^fi$/{exit}' "$here/tools/git_merge.sh")
msg=$(TITLE="Prove n1" FPATH=statements/n1.lean PR=51 LAND_AUDIT_REMOTE=$C0; eval "$gmsg"; printf '%s' "$MSG")
[[ $msg == "Prove n1 (#51)"$'\n\n'"Land-audit: leanfast statements/n1.lean $C0" ]] || fail "10: git_merge.sh message: $msg"
msg=$(TITLE="Prove n1" FPATH=statements/n1.lean PR=51; unset LAND_AUDIT_REMOTE; eval "$gmsg"; printf '%s' "$MSG")
[[ $msg == "Prove n1 (#51)" ]] || fail "10: git_merge.sh message without a remote accept: $msg"

if (( FAILS == 0 )); then echo "land audit lanes: all checks passed"; else echo "land audit lanes: $FAILS FAILED"; exit 1; fi
