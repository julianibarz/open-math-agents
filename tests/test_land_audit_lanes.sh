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
for f in log secs land_stopped remote_check record; do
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

if (( FAILS == 0 )); then echo "land audit lanes: all checks passed"; else echo "land audit lanes: $FAILS FAILED"; exit 1; fi
