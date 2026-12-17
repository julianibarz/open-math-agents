#!/usr/bin/env bash
# Dispatcher integration without GitHub, Git or a database.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
ROOT=$fixture REPO=fixture/repo
export ROOT REPO
mkdir -p "$ROOT/base/.github" "$ROOT/base/tools"
touch "$ROOT/base/tools/pr_ingest.py"
source "$here/tools/merger_intake.sh"
python3() { printf '%s\n' "$*" >> "$ROOT/calls"; }
intake_every() { echo 60; }
github_backoff_admits() { [[ ${BACKOFF:-0} == 0 ]]; }
finish() { [[ -z $PR_INGEST_PID ]] || wait "$PR_INGEST_PID"; }

pr_ingest_batch 100
[[ ! -e $ROOT/calls ]]
echo off > "$ROOT/base/.github/pr-ingest"
pr_ingest_batch 100
[[ ! -e $ROOT/calls ]]
printf '\n use \n' > "$ROOT/base/.github/pr-ingest"
touch "$ROOT/budget_low"
pr_ingest_batch 100
[[ ! -e $ROOT/calls ]]
rm "$ROOT/budget_low"
BACKOFF=1
pr_ingest_batch 100
[[ ! -e $ROOT/calls ]]
BACKOFF=0
pr_ingest_batch 100
finish
[[ $(wc -l < "$ROOT/calls") -eq 1 ]]
pr_ingest_batch 159
finish
[[ $(wc -l < "$ROOT/calls") -eq 1 ]]
pr_ingest_batch 160
finish
[[ $(wc -l < "$ROOT/calls") -eq 2 ]]
echo shadow > "$ROOT/base/.github/pr-ingest"
pr_ingest_batch 220
finish
[[ $(wc -l < "$ROOT/calls") -eq 3 ]]
touch "$ROOT/pr-ingest-used"
echo off > "$ROOT/base/.github/pr-ingest"
pr_ingest_batch 280
finish
[[ $(wc -l < "$ROOT/calls") -eq 4 ]]
echo 'PR intake dispatcher: ok'
