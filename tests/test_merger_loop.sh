#!/usr/bin/env bash
# Execute the merger's startup blocks without starting workers or contacting services.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d)
trap 'rm -rf "$ROOT"' EXIT
loop="$repo/tools/merger_loop.sh"
settings=$(awk '/^MERGER_READER_FILES=\(/ {on=1} /^merger_files_sha\(\)/ {exit} on {print}' "$loop")
clear_deadline=$(sed -n '/^if \[\[ ${OMA_PUBLISHER_MIRROR:-0} != 1 \]\]/,/^fi$/p' "$loop")
clear_barrier=$(sed -n '/^if \[\[ ${OMA_DEDICATED_WRITER_STORE:-} != 1 /,/^fi$/p' "$loop")
startup=$(awk '/^if \[\[ -n \$\{OMA_WRITER_PG_URL:-\}/ {on=1} on {print} on && /^fi$/ {exit}' "$loop")
[[ $settings == *OMA_LANE_OBJECT_DIR* && $startup == *writer-block-main* &&
   $clear_barrier == *publisher_requested* && $clear_deadline == *publisher-handoff-until* ]]
start_writer() { eval "$clear_deadline"; eval "$clear_barrier"; eval "$startup"; }
export OMA_WRITER_PG_URL=fixture OMA_DEDICATED_WRITER_STORE=1 MERGER_RESUME=1
psql() { return 99; }  # Presence check only; startup must never call it.
source "$repo/tools/merger_spacing.sh"
publisher_requested() { merger_publisher_use; }
export GITHUB_WORKSPACE=$ROOT OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$ROOT/clock" OMA_PUSH_GAP=0
mkdir -p "$ROOT/base/.github" "$ROOT/base/tools"
touch "$ROOT/base/tools/merge_by_git"
printf '0\n' > "$ROOT/base/.github/merger-push-gap"
unset EPOCHSECONDS
fixture_now=1800000000
date() { printf '%s\n' "$fixture_now"; }
grace=$(sed -n 's/^HANDOFF_SECONDS = \([0-9]*\).*/\1/p' "$repo/tools/writer_publish.py")
[[ $grace == 330 ]]

# Dedicated-store startup blocks ordinary pushes until inspection, with any mirror switch.
# Only mirror startup supplies a non-renewing, bounded handoff.
for switch in unset 0 1; do
  if [[ $switch == unset ]]; then unset OMA_PUBLISHER_MIRROR; else OMA_PUBLISHER_MIRROR=$switch; fi
  OMA_DEDICATED_WRITER_STORE=1
  rm -f "$ROOT/writer-block-main" "$ROOT/writer-has-claims" "$ROOT/publisher-handoff-until" "$ROOT/base/.github/merger-publisher"
  printf '0\n' > "$OMA_WRITER_CLOCK"
  start_writer
  [[ -e $ROOT/writer-block-main ]]
  if [[ $switch == 1 ]]; then
    [[ $(cat "$ROOT/publisher-handoff-until") == "$((fixture_now + grace))" ]]
  else
    [[ ! -e $ROOT/publisher-handoff-until ]]
  fi
  if writer_transport touch "$ROOT/pushed"; then exit 1; fi
  [[ ! -e $ROOT/pushed ]]
  rm "$ROOT/writer-block-main"  # The store inspector releases an empty attempt.
  writer_transport touch "$ROOT/pushed"
  rm -f "$ROOT/pushed" "$ROOT/publisher-handoff-until"

  touch "$ROOT/writer-block-main"
  start_writer > "$ROOT/log"
  [[ -e $ROOT/writer-block-main && ! -s $ROOT/log ]]
  if [[ $switch == 1 ]]; then
    read -r until < "$ROOT/publisher-handoff-until"
    (( until == fixture_now + grace ))
    fixture_now=$((until + 1))
    start_writer
    [[ $(cat "$ROOT/publisher-handoff-until") == "$until" ]]
    if merger_publisher_use; then exit 1; fi
    [[ ! -e $ROOT/writer-block-main ]]
    printf '0\n' > "$OMA_WRITER_CLOCK"
    writer_transport true
  else
    # Neon B: a live legacy Publisher keeps its files past 330 s with control OFF.
    touch "$ROOT/writer-has-claims" "$ROOT/writer-next-push" "$ROOT/writer-publisher-ready"
    fixture_now=$((fixture_now + grace + 1))
    if merger_publisher_use; then exit 1; fi
    [[ -e $ROOT/writer-block-main && -e $ROOT/writer-has-claims &&
       -e $ROOT/writer-next-push && -e $ROOT/writer-publisher-ready && ! -e $ROOT/publisher-handoff-until ]]
    if writer_transport touch "$ROOT/pushed"; then exit 1; fi
    [[ ! -e $ROOT/pushed ]]
  fi

  # With no durable store, control-off startup clears a stale deadline-less barrier.
  OMA_DEDICATED_WRITER_STORE=0
  rm -f "$ROOT/publisher-handoff-until"
  if [[ $switch != 1 ]]; then printf '%s\n' "$((fixture_now - 1))" > "$ROOT/publisher-handoff-until"; fi
  touch "$ROOT/writer-block-main"
  start_writer > "$ROOT/log"
  [[ ! -e $ROOT/writer-block-main ]]
  grep -qx 'merger: publisher control off and no durable store; cleared stale writer-block-main' "$ROOT/log"
  [[ ! -e $ROOT/writer-block-main && ! -e $ROOT/publisher-handoff-until ]]

  # Live control never clears a barrier, even after its deadline or without a store.
  printf 'use %s 60\n' "$((fixture_now + 3600))" > "$ROOT/base/.github/merger-publisher"
  printf '%s\n' "$((fixture_now - 1))" > "$ROOT/publisher-handoff-until"
  for store in 0 1; do
    OMA_DEDICATED_WRITER_STORE=$store
    touch "$ROOT/writer-block-main"
    start_writer > "$ROOT/log"
    merger_publisher_use
    [[ -e $ROOT/writer-block-main && ! -s $ROOT/log ]]
    if [[ $switch != 1 ]]; then [[ ! -e $ROOT/publisher-handoff-until ]]; fi
  done
  if [[ $switch != 1 ]]; then
    # Neon A: control was ON for an hour; a staged SolePublisher handoff stays fenced after expiry.
    touch "$ROOT/writer-has-claims" "$ROOT/writer-next-push" "$ROOT/writer-publisher-ready"
    fixture_now=$((fixture_now + 3601))
    if merger_publisher_use; then exit 1; fi
    [[ -e $ROOT/writer-block-main && -e $ROOT/writer-has-claims &&
       -e $ROOT/writer-next-push && -e $ROOT/writer-publisher-ready && ! -e $ROOT/publisher-handoff-until ]]
    if writer_transport touch "$ROOT/pushed"; then exit 1; fi
    [[ ! -e $ROOT/pushed ]]

    # Neon C: in-place restart removes an earlier mirror deadline before store inspection.
    rm "$ROOT/writer-block-main"
    printf '%s\n' "$((fixture_now - 3600))" > "$ROOT/publisher-handoff-until"
    start_writer
    if merger_publisher_use; then exit 1; fi
    [[ -e $ROOT/writer-block-main && -e $ROOT/writer-has-claims && ! -e $ROOT/publisher-handoff-until ]]
    if writer_transport touch "$ROOT/pushed"; then exit 1; fi
    [[ ! -e $ROOT/pushed ]]
  fi
done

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
echo 'merger loop startup: 20 cases passed (19 barrier cases plus child exports)'

# The shard resolver and logical main index participate in rollover only with
# the exact opt-in, in both publisher modes; the opt-in reaches child readers.
for mirror in unset 1; do
  if [[ $mirror == unset ]]; then unset OMA_PUBLISHER_MIRROR; else OMA_PUBLISHER_MIRROR=$mirror; fi
  unset OMA_PROOFS_SHARDED
  eval "$settings"
  baseline="${MERGER_READER_FILES[*]}"
  for shard in unset 0 true 1; do
    if [[ $shard == unset ]]; then unset OMA_PROOFS_SHARDED; else OMA_PROOFS_SHARDED=$shard; export -n OMA_PROOFS_SHARDED; fi
    eval "$settings"
    if [[ $shard == 1 ]]; then
      [[ ${MERGER_READER_FILES[*]} == "$baseline writer_layout.py main_sync.py writer_credit.py credit_retries.py group_commits.py writer_admission.py writer_paths.py" ]]
      bash -c '[[ $OMA_PROOFS_SHARDED == 1 ]]'
    else
      [[ ${MERGER_READER_FILES[*]} == "$baseline" ]]
    fi
  done
done
unset OMA_PROOFS_SHARDED
echo 'publisher shard reader rollover: 8 cases passed'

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

# The actual startup selector supplies the same checkout to the recurring
# credit child, including non-mirror recovery; disabled startup exports nothing.
source <(sed -n '/^start_durable_writer() {$/,/^}$/p' "$loop")
credit_launch=$(sed -n '/^      timeout -k 3 130 python3 -I .*writer_credit.py/p' "$loop")
[[ -n $credit_launch ]]
prepare_writer_checkout() { mkdir -p "$1/base"; }
python3() { bash -c 'printf "%s\n" "${OMA_PUBLISHER_CREDIT_REPO-unset}"' > "$ROOT/credit-repo"; }
timeout() { shift 3; "$@"; }
OMA_DEDICATED_WRITER_STORE=1 ORDER_DIR="$ROOT/order" REPO=fixture END=9999999999
for mode in off sparse recovery mirror; do
  unset OMA_PUBLISHER_CREDIT_REPO
  OMA_PROOFS_SHARDED=1 OMA_PUBLISHER_MIRROR=0
  rm -f "$ROOT/writer-sparse/fetch-lock-seen"
  case $mode in
    off) OMA_PROOFS_SHARDED=0; expected=unset ;;
    sparse) expected="$ROOT/writer-sparse/base" ;;
    recovery) touch "$ROOT/writer-sparse/fetch-lock-seen"; expected="$ROOT/writer-sparse-recovery/base" ;;
    mirror) OMA_PUBLISHER_MIRROR=1; expected="$ROOT/publisher-mirror/base" ;;
  esac
  start_durable_writer
  wait "$WRITER_PID"
  [[ $(cat "$ROOT/credit-repo") == "$expected" ]]
  eval "$credit_launch"
  wait "$!"
  [[ $(cat "$ROOT/credit-repo") == "$expected" ]]
done
OMA_PROOFS_SHARDED=1 OMA_PUBLISHER_MIRROR=0
export OMA_PUBLISHER_CREDIT_REPO="$ROOT/previous/base"
prepare_writer_checkout() { return 1; }
if start_durable_writer; then exit 1; fi
[[ -z ${OMA_PUBLISHER_CREDIT_REPO:-} ]]
echo 'publisher credit checkout selection: 5 cases passed'
