#!/usr/bin/env bash
# Merge-step timings (17 Dec): tools/git_merge.sh writes gm_tick/gm_count lines to $OMA_GM_TICKS and
# tools/verdict_one.sh adds them to the run's Tphases (gm_ticks_merge). Measurement only.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
cd "$W"
# the two writers, as defined in git_merge.sh
eval "$(sed -n '/^gm_tick() {/,/^}/p;/^gm_count() {/,/^}/p' "$ROOT/tools/git_merge.sh")"
declare -F gm_tick >/dev/null && declare -F gm_count >/dev/null
# unset: no file, no error
unset OMA_GM_TICKS; gm_tick gmqueued; gm_count gmres OK; [[ ! -e gm_ticks ]]
export OMA_GM_TICKS="$W/gm_ticks"
EPOCHSECONDS=1797460100 gm_tick gmqueued
gm_count gmres OK
gm_count gmleadbuilt 12
# hostile or malformed lines are dropped by the reader
printf '%s\n' 'BAD 1797460100' 'gmx notanumber' '#gmy a;b' 'gmz 1797460150 extra' >> gm_ticks
# the reader, as defined in verdict_one.sh
eval "$(sed -n '/^      gm_ticks_merge() {/,/^      }/p' "$ROOT/tools/verdict_one.sh")"
declare -F gm_ticks_merge >/dev/null
T0=1797460000; TL=" pr=0 premerge=90"
gm_ticks_merge
[[ $TL == " pr=0 premerge=90 gmqueued=100 gmres=OK gmleadbuilt=12" ]] || { echo "unexpected TL: $TL" >&2; exit 1; }
[[ ! -e gm_ticks ]]
# no file: TL unchanged
gm_ticks_merge; [[ $TL == " pr=0 premerge=90 gmqueued=100 gmres=OK gmleadbuilt=12" ]]
# more than 64 lines: only the first 64 are read
for i in $(seq 1 80); do echo "gmq 1797460001"; done > gm_ticks
TL=""; gm_ticks_merge; n=$(grep -o 'gmq=' <<< "$TL" | wc -l); [[ $n == 64 ]]
# every tick site is in place
for name in gmheadok gmheadfetch gmheadgot gmqueued gmlead gmleadrefs gmleadfetch gmleadpushed gmresult; do
  grep -q "gm_tick $name" "$ROOT/tools/git_merge.sh" || { echo "missing tick $name" >&2; exit 1; }
done
for name in gmleadreqs gmleadgh gmleadbuilt gmres; do
  grep -q "gm_count $name" "$ROOT/tools/git_merge.sh" || { echo "missing count $name" >&2; exit 1; }
done
[[ $(grep -c '^        gm_ticks_merge$' "$ROOT/tools/verdict_one.sh") == 2 ]]
grep -q 'OMA_GM_TICKS="$PWD/gm_ticks"' "$ROOT/tools/verdict_one.sh"
echo "test_merger_gm_ticks: ok"
