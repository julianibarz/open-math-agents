#!/usr/bin/env bash
# remote_check (tools/batch_check.sh): lanes, wait, refusal reasons; the server is a stub leanfast.py.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
BC=$T/bc; WS=$T/ws; mkdir -p "$BC" "$WS"
log() { echo "$*" >> "$T/log"; }
secs() { echo 1; }
eval "$(sed -n '/^remote_check() {/,/^}/p' "$root/tools/batch_check.sh")"
export CMD=worker BATCH_REMOTE=1 LEANFAST_URL=u LEANFAST_KEY_ID=k LEANFAST_SECRET=s
C=$(printf 'c%.0s' {1..40}); F=proofs/x.lean
lane() {  # $1 lane: a work dir as prepare() leaves it
  local W=$BC/w$1; rm -rf "$W"; mkdir -p "$W/root/tools"
  printf 'theorem x : True := trivial\n' > "$W/submission.lean"; echo "$F" > "$W/file"; echo "$C" > "$W/main_commit"
  echo "{\"ok\":true,\"file\":\"$F\"}" > "$W/lint.json"
  cat > "$W/root/tools/leanfast.py" <<PY
import hashlib, json, os, sys
open("$T/called", "a").write("x\n")
sha = hashlib.sha256(open("$F", "rb").read()).hexdigest()
r = {"verdict": "accepted", "id": "$F", "path": "$F", "state": "done", "content_sha256": sha, "env_commit": os.environ.get("EC", "$C"),
     "env_pinned": True, "parity": "reviewed", "checks": ["compile", "guard", "axioms"], "log": ""}
print(json.dumps(r))
PY
  echo "$W"
}
W=$(lane 2); ! remote_check "$W"; [[ ! -e $T/called ]]                     # lane 2 checks here (BATCH_REMOTE_LANES=1)
W=$(lane 1); remote_check "$W"; jq -e '.verdict == "accepted" and .checker == "remote"' "$W/verdict.json" >/dev/null
BATCH_REMOTE_LANES=2; W=$(lane 2); remote_check "$W"; unset BATCH_REMOTE_LANES
# an env_commit that is not on main's line after the main sent: refused, with the reason in the log
W=$(lane 1); EC=$(printf 'e%.0s' {1..40}) remote_check "$W" && exit 1
grep -q 'env_commit not main sent' "$T/log"
# the wait defaults to 900 s (clamped to the deadline)
grep -q 'BATCH_REMOTE_WAIT:-900' "$root/tools/batch_check.sh"
echo 'Verified remote lanes, accept, env_commit refusal reason.'
