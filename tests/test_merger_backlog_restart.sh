#!/usr/bin/env bash
# C1e round 2: tools/merger_loop.sh starts the backlog pass inside slow_poll, a background subshell, so the pass's pid
# never reached the main loop: the restart's kill never ran, and the new version's slow_poll could start a second pass
# that deleted the first one's checkout. Here, with REAL processes: slow_poll runs the loop's own start block (cut from
# merger_loop.sh) as a background subshell and starts a fake pass (a timeout-wrapped script with a grandchild); the main
# shell stops the pollers as the restart does and runs the restart block's own lines. Checked: the pass and everything
# under it are gone; while a pass runs, a new slow_poll's backlog_due says no (no second pass, its checkout untouched);
# a recorded pid whose start token does not match (a reused pid) is never believed or killed; an unrecorded pass left
# by an older loop still blocks a second pass; the shutdown stops it.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
loop="$repo/tools/merger_loop.sh"
ROOT=$(mktemp -d); export ROOT
cleanup() {
  local f; for f in "$ROOT"/*.pid; do [[ -s $f ]] && kill -KILL "$(cut -d' ' -f1 < "$f")" 2>/dev/null || :; done
  kill -KILL "${WD:-0}" "${OTHER:-0}" 2>/dev/null || :; rm -rf "$ROOT"
}
trap cleanup EXIT
( sleep 120; echo "backlog restart test: hung" >&2; kill -KILL $$ ) & WD=$!; disown "$WD"
gone() { local s; s=$(ps -o stat= -p "$1" 2>/dev/null) || return 0; [[ $s == Z* ]]; }
waitfor() { local _; for _ in $(seq 200); do [[ -s $1 ]] && return 0; sleep 0.05; done; echo "no $1" >&2; return 1; }

# The loop's own code: the restart helpers (restart_log .. iso, which hold the backlog pass record), backlog_due, and
# slow_poll's start block for the pass.
sed -n '/^restart_log() {/,/^iso() {/{ /^iso() {/!p; }' "$loop" > "$ROOT/restart.sh"
source "$ROOT/restart.sh"
source <(sed -n '/^backlog_due() {/,/^}/p' "$loop")
start=$(awk '/^    if backlog_ready; then$/ { on = 1 } on { print } on && /^    fi$/ { exit }' "$loop")
grep -q 'backlog_pass.sh' <<< "$start"
restart_lines=$(sed -n '/new version on main, restarting in place/,/exec bash "\$SELF"/p' "$loop" |
  sed -n '/restart_drain; stop_pollers/,/wait_durable_writer/{ /restart_drain; stop_pollers/d; /wait_durable_writer/d; p; }')
[[ -n $restart_lines ]]

# A fake checkout and pass: the pass runs until killed, with a grandchild, and marks its checkout.
mkdir -p "$ROOT/base/tools"
cat > "$ROOT/base/tools/backlog_pass.sh" <<'EOF'
echo $$ > "$ROOT/pass.pid"; sleep 600 & echo $! > "$ROOT/grandchild.pid"; touch marker
while :; do sleep 0.2; done
EOF
backlog_ready() { backlog_due; }
review_disk_fits() { return 0; }
remaining() { echo 5000; }
SZ=0; LAST_BACKLOG=0; LAST_BACKLOG_COPY=0; LAST_STATE=0; : > "$ROOT/queue.tsv"; cd "$ROOT"
slow_poll() {  # as the loop's slow_poll: its own BPID, the real start block, then idle
  local BPID="" NOW B
  NOW=$(date -u +%s)
  eval "$start"
  echo "$BPID" > "$ROOT/slowpoll-bpid"
  while :; do sleep 0.2; done
}
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/grandchild.pid"; waitfor "$ROOT/slowpoll-bpid"
PASS=$(cat "$ROOT/pass.pid"); GRAND=$(cat "$ROOT/grandchild.pid"); SUB=$(cat "$ROOT/slowpoll-bpid")
[[ -e $ROOT/backlog/marker ]]
# the record: the pass subshell's pid and its start token
read -r rec_pid rec_token < "$ROOT/backlog.pid"
[[ $rec_pid == "$SUB" && $(backlog_pass_pid) == "$SUB" && -n $rec_token ]]

# The main loop never sees slow_poll's BPID: it is empty here, as in the loop.
BPID=""
# While the pass runs, a NEW version's slow_poll (its own BPID empty) must not start a second pass over its checkout.
NOW=$(( $(date -u +%s) + 7200 ))
! backlog_due
( BPID=""; NOW=$(( $(date -u +%s) + 7200 )); B=""; eval "$start" ) && :
[[ $(cat "$ROOT/pass.pid") == "$PASS" && -e $ROOT/backlog/marker ]]

# The restart: stop the pollers (TERM to slow_poll: the pass is orphaned and keeps running), then the block's own lines.
stop_pollers() { kill "$SPPID" 2>/dev/null; wait "$SPPID" 2>/dev/null || :; }
stop_pollers
! gone "$PASS"
eval "$restart_lines" > "$ROOT/restart.out"
grep -q "restart: stopping the backlog pass ($SUB)" "$ROOT/restart.out"
for p in "$SUB" "$PASS" "$GRAND"; do gone "$p" || { echo "backlog process $p survived the restart" >&2; exit 1; }; done
[[ ! -e $ROOT/backlog.pid ]]
NOW=$(( $(date -u +%s) + 7200 )); backlog_due    # nothing runs: the new version may start its pass

# PID reuse: a record naming a live process with another start token is not believed and not killed.
sleep 600 & OTHER=$!
echo "$OTHER 1" > "$ROOT/backlog.pid"
! backlog_pass_pid
backlog_pass_stop restart > "$ROOT/reuse.out"
! gone "$OTHER" && [[ ! -s $ROOT/reuse.out && ! -e $ROOT/backlog.pid ]]
# a dead pid is not believed either
( exit 0 ) & DEAD=$!; wait "$DEAD" || :
echo "$DEAD $(awk '{print $22}' /proc/self/stat)" > "$ROOT/backlog.pid"
! backlog_pass_pid
kill -KILL "$OTHER"; wait "$OTHER" 2>/dev/null || :

# A pass left by a loop without the record (the first rollout: the old version's restart cannot stop it): no record,
# yet backlog_due refuses while it runs, so the new version never deletes its checkout under it.
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/backlog.pid"
mkdir -p "$ROOT/backlog/base/tools"; cp "$ROOT/base/tools/backlog_pass.sh" "$ROOT/backlog/base/tools/"
( cd "$ROOT/backlog" && exec bash "$ROOT/backlog/base/tools/backlog_pass.sh" ) & ORPHAN=$!
waitfor "$ROOT/grandchild.pid"
NOW=$(( $(date -u +%s) + 7200 )); ! backlog_due
kill -KILL "$ORPHAN" "$(cat "$ROOT/grandchild.pid")"; wait "$ORPHAN" 2>/dev/null || :
NOW=$(( $(date -u +%s) + 7200 )); backlog_due

# The shutdown: after the final drain the loop stops a pass still running (again started by a real slow_poll).
rm -f "$ROOT/pass.pid" "$ROOT/grandchild.pid" "$ROOT/slowpoll-bpid"
slow_poll & SPPID=$!
waitfor "$ROOT/pass.pid"; waitfor "$ROOT/grandchild.pid"
PASS=$(cat "$ROOT/pass.pid"); GRAND=$(cat "$ROOT/grandchild.pid")
stop_pollers
shutdown=$(awk '/^final_drain \$\(\( END/ { on = 1; next } on && /backlog_pass_stop/ { print; exit } on && /^[a-z]/ && !/^#/ { exit }' "$loop")
[[ -n $shutdown ]]
eval "$shutdown" > /dev/null
for p in "$PASS" "$GRAND"; do gone "$p" || { echo "backlog process $p survived the shutdown" >&2; exit 1; }; done
echo "backlog pass: recorded by slow_poll, stopped by the restart and the shutdown, no second pass, PID reuse guarded: passed."
