#!/usr/bin/env bash
# Execute the merger's startup blocks without starting workers or contacting services.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d)
trap 'rm -rf "$ROOT"' EXIT
loop="$repo/tools/merger_loop.sh"
settings=$(sed -n '/^MERGER_READER_FILES=(/,/^fi$/p' "$loop")
clear_barrier=$(sed -n '/^if \[\[ ${OMA_PUBLISHER_MIRROR:-} != 1 /,/^fi$/p' "$loop")
startup=$(awk '/^if \[\[ -n \$\{OMA_WRITER_PG_URL:-\}/ {on=1} on {print} on && /^fi$/ {exit}' "$loop")
[[ $settings == *OMA_LANE_OBJECT_DIR* && $startup == *writer-block-main* ]]
export OMA_WRITER_PG_URL=fixture OMA_DEDICATED_WRITER_STORE=1 MERGER_RESUME=1
psql() { return 99; }  # Presence check only; startup must never call it.
fixture_now=1800000000
date() { printf '%s\n' "$fixture_now"; }

# Startup clears even an old, deadline-less barrier with the switch unset or zero,
# and the later durable-writer startup block must not raise it again.
for switch in unset 0; do
  if [[ $switch == unset ]]; then unset OMA_PUBLISHER_MIRROR; else OMA_PUBLISHER_MIRROR=0; fi
  touch "$ROOT/writer-block-main"
  eval "$clear_barrier" > "$ROOT/log"
  [[ ! -e $ROOT/writer-block-main ]]
  grep -qx 'merger: publisher mirror off; cleared stale writer-block-main' "$ROOT/log"
  eval "$startup"
  [[ ! -e $ROOT/writer-block-main && ! -e $ROOT/publisher-handoff-until ]]
done

# A killed/not-started publisher already has a bounded deadline. Restarting does
# not extend it, including after expiry. Keep the publisher's grace in sync.
OMA_PUBLISHER_MIRROR=1
eval "$startup"
grace=$(sed -n 's/^HANDOFF_SECONDS = \([0-9]*\).*/\1/p' "$repo/tools/writer_publish.py")
[[ $grace == 330 && -e $ROOT/writer-block-main ]]
read -r until < "$ROOT/publisher-handoff-until"
(( until == fixture_now + grace ))
fixture_now=$((until + 1))
eval "$startup"
[[ $(cat "$ROOT/publisher-handoff-until") == "$until" ]]

# Settings must reach actual child processes, without printing their values.
OMA_LANE_OBJECT_ENDPOINT=fixture-endpoint
OMA_LANE_OBJECT_BUCKET=fixture-bucket
OMA_LANE_OBJECT_PREFIX=fixture-prefix
export -n OMA_LANE_OBJECT_ENDPOINT OMA_LANE_OBJECT_BUCKET OMA_LANE_OBJECT_PREFIX
eval "$settings" > "$ROOT/log"
[[ ! -s $ROOT/log ]]
bash -c '[[ $OMA_LANE_OBJECT_ENDPOINT == fixture-endpoint &&
            $OMA_LANE_OBJECT_BUCKET == fixture-bucket &&
            $OMA_LANE_OBJECT_PREFIX == fixture-prefix ]]'
echo 'merger loop startup: 4 cases passed'

# Carry the fully finalized prefix to replacement runners only in mirror mode.
save_cursor=$(sed -n '/^  local FINAL_CURSOR=()/,/^  fi$/p' "$loop")
load_cursor=$(sed -n '/^  if \[\[ ${OMA_PUBLISHER_MIRROR:-0} == 1 \]\] \&\& grep -Fqx publisher-finalized.cursor/,/^  fi$/p' "$loop")
checkpoint_fixture() {
  local D="$ROOT/checkpoint" G=checkpoint_git ref=fixture files=publisher-finalized.cursor
  mkdir -p "$D"
  eval "$save_cursor"
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 ]]; then
    [[ ${FINAL_CURSOR[*]} == publisher-finalized.cursor ]]
    [[ $(cat "$D/publisher-finalized.cursor") == "$cursor" ]]
  else
    [[ ${#FINAL_CURSOR[@]} == 0 && ! -e $D/publisher-finalized.cursor ]]
  fi
  rm "$ROOT/publisher-finalized.cursor"
  eval "$load_cursor"
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 ]]; then
    [[ $(cat "$ROOT/publisher-finalized.cursor") == "$cursor" ]]
  else
    [[ ! -e $ROOT/publisher-finalized.cursor ]]
  fi
}
cursor=1234567890123456789012345678901234567890
checkpoint_git() { [[ $1 == show && $2 == fixture:publisher-finalized.cursor ]]; printf '%s\n' "$cursor"; }
for switch in unset 0 1; do
  if [[ $switch == unset ]]; then unset OMA_PUBLISHER_MIRROR; else OMA_PUBLISHER_MIRROR=$switch; fi
  printf '%s\n' "$cursor" > "$ROOT/publisher-finalized.cursor"
  checkpoint_fixture
done
echo 'publisher finalization checkpoint: 3 cases passed'
