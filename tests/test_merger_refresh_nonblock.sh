#!/usr/bin/env bash
# The dispatcher's refresh of main (tools/merger_loop.sh dispatcher_refresh/refresh) never waits behind base.lock:
# while a slot copy (shared) or another holder has it, the try returns at once and is retried in 5 s; once main has
# not been read for MERGER_REFRESH_FORCE seconds it waits as before; a hung fetch is bounded; LAST_REFRESH is stamped
# at the end of a refresh.
set -euo pipefail
ROOT_REPO=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
# the two functions, taken from the script
awk '/^refresh\(\) \{/,/^\}/' "$ROOT_REPO/tools/merger_loop.sh" > "$T/fns.sh"
awk '/^dispatcher_refresh\(\) \{/,/^\}/' "$ROOT_REPO/tools/merger_loop.sh" >> "$T/fns.sh"
grep -q '^dispatcher_refresh() {' "$T/fns.sh" || fail "dispatcher_refresh not found"
# stubs for what refresh() calls after the fetch
cat >> "$T/fns.sh" <<'S'
review_tools_rev() { return 1; }
use_reviewed_checkout_revision() { :; }
load_held_batch_rows() { :; }
load_manual_pr_holds() { :; }
S
git init -q --bare -b main "$T/origin.git"
git init -q "$T/seed" && git -C "$T/seed" commit -q --allow-empty -m one && git -C "$T/seed" push -q "$T/origin.git" HEAD:main
ROOT=$T/root; mkdir -p "$ROOT"; git clone -q -b main "$T/origin.git" "$ROOT/base"
echo "$(date -u +%s)" > "$ROOT/base_gc_at"
git -C "$T/seed" commit -q --allow-empty -m two && git -C "$T/seed" push -q "$T/origin.git" HEAD:main
two=$(git -C "$T/seed" rev-parse HEAD); one=$(git -C "$ROOT/base" rev-parse HEAD)
source "$T/fns.sh"
REFRESH_RETRY_AT=0 REFRESH_SKIPPED=0

# 1. base.lock held (shared, like a slot copy): the try returns at once, no refresh, retry in 5 s.
( flock -s 7; sleep 4 ) 7>> "$ROOT/base.lock" & holder=$!
sleep 0.5
NOW=$(date -u +%s) LAST_REFRESH=$(( $(date -u +%s) - 130 )); t0=$SECONDS
if dispatcher_refresh; then fail "refreshed while base.lock was held"; fi
(( SECONDS - t0 <= 1 )) || fail "the try waited $(( SECONDS - t0 ))s"
(( REFRESH_RETRY_AT == NOW + 5 && REFRESH_SKIPPED == 1 )) || fail "retry not set: $REFRESH_RETRY_AT/$REFRESH_SKIPPED"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$one" ]] || fail "base moved without the lock"
echo "ok 1 busy lock: skipped at once"

# 2. Past MERGER_REFRESH_FORCE it waits for the lock as before, then refreshes and logs the skips.
NOW=$(date -u +%s) LAST_REFRESH=$(( $(date -u +%s) - 700 )); t0=$SECONDS
dispatcher_refresh || fail "forced refresh failed"
(( SECONDS - t0 >= 2 )) || fail "forced refresh did not wait for the lock"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$two" ]] || fail "base not refreshed"
grep -q 'refresh: base.lock was busy, 1 tries skipped' "$ROOT/merger_out.txt" || fail "skips not logged"
(( LAST_REFRESH >= $(date -u +%s) - 1 )) || fail "LAST_REFRESH not stamped at the end"
wait "$holder"
echo "ok 2 forced refresh waits, then refreshes"

# 3. Lock free: the try refreshes.
git -C "$T/seed" commit -q --allow-empty -m three && git -C "$T/seed" push -q "$T/origin.git" HEAD:main
NOW=$(date -u +%s) LAST_REFRESH=$(( $(date -u +%s) - 130 ))
dispatcher_refresh || fail "free lock: no refresh"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$(git -C "$T/seed" rev-parse HEAD)" ]] || fail "free lock: base not refreshed"
echo "ok 3 free lock: refreshed"

# 4. A hung fetch is cut by MERGER_REFRESH_FETCH_TIMEOUT and the lock is released.
mkdir -p "$T/bin"; printf '#!/usr/bin/env bash\n[[ " $* " == *" fetch "* ]] && exec sleep 60\nexec %s "$@"\n' "$(command -v git)" > "$T/bin/git"; chmod +x "$T/bin/git"
NOW=$(date -u +%s) LAST_REFRESH=$(( $(date -u +%s) - 130 )); t0=$SECONDS
PATH="$T/bin:$PATH" MERGER_REFRESH_FETCH_TIMEOUT=2 dispatcher_refresh || fail "hung fetch: refresh reported failure"
(( SECONDS - t0 <= 10 )) || fail "hung fetch took $(( SECONDS - t0 ))s"
( flock -n 7 ) 7>> "$ROOT/base.lock" || fail "lock still held after a hung fetch"
echo "ok 4 hung fetch bounded"

# 5. The backlog copy takes base.lock shared (it only reads base/).
grep -q 'flock -s -w 300 7 && rm -rf "$B"' "$ROOT_REPO/tools/merger_loop.sh" || fail "backlog copy not shared"
echo "ok 5 backlog copy shared"
echo "all passed"
