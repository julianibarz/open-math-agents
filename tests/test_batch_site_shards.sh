#!/usr/bin/env bash
# The loop's shards that take site claims (tools/batch_pr.sh SITE_CLAIM_SHARDS) and a site claim's reuse of the loop's
# whole map of this pass (tools/site_batch.sh reuse_open_paths). Quick: no git, no network.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

# 1. which shards claim: the block of tools/batch_pr.sh, run as it is
block=$(sed -n '/^    site_shards=\${SITE_CLAIM_SHARDS:-all}/,/^    fi$/p' "$ROOT/tools/batch_pr.sh")
[[ -n $block ]] || fail "the SITE_CLAIM_SHARDS block is not in tools/batch_pr.sh"
claims() {  # $1 SITE_CLAIM_SHARDS (or "-" unset), $2 shard -> the claims per pass left
  ( unset SITE_CLAIM_SHARDS; [[ $1 == - ]] || SITE_CLAIM_SHARDS=$1; shard=$2; SITE_CLAIMS_PER_PASS=1
    eval "$block" 2>/dev/null; echo "$SITE_CLAIMS_PER_PASS" )
}
[[ $(claims - 3) == 1 ]] || fail "unset: every shard claims, as before"
[[ $(claims all 3) == 1 ]] || fail "all: every shard claims"
[[ $(claims 0 0) == 1 ]] || fail "0: shard 0 claims"
[[ $(claims 0 1) == 0 && $(claims 0 5) == 0 ]] || fail "0: shards 1-5 take no claim"
[[ $(claims "0,2" 2) == 1 && $(claims "0, 2" 2) == 1 && $(claims "0,2" 1) == 0 ]] || fail "a list: its shards claim, no others"
[[ $(claims 10 1) == 0 && $(claims 1 10) == 0 && $(claims 10 10) == 1 ]] || fail "shard numbers match whole, not as text inside another"

# 2. reuse_open_paths
fn=$(sed -n '/^reuse_open_paths() {/,/^}/p' "$ROOT/tools/site_batch.sh")
[[ -n $fn ]] || fail "reuse_open_paths is not in tools/site_batch.sh"
log() { :; }
eval "$fn"
mk() { rm -rf "$T/m" "$T/bc"; mkdir -p "$T/m" "$T/bc"; printf 'statements/a.lean\t5\tx\t2026-12-01T00:00:00Z\n' > "$T/m/p"; echo 7 > "$T/m/p.missing"; echo 8 > "$T/m/p.nohead"; }
reuse() { ( BC=$T/bc; reuse_open_paths ) ; }
now=$(date +%s)
mk; OPEN_FROM_LOOP=1 BATCH_OPEN_PATHS=$T/m/p BATCH_OPEN_PATHS_AT=$now
export OPEN_FROM_LOOP BATCH_OPEN_PATHS BATCH_OPEN_PATHS_AT
echo stale > "$T/bc/open-paths.partial" 2>/dev/null || true
if reuse; then
  cmp -s "$T/m/p" "$T/bc/open-paths" && cmp -s "$T/m/p.missing" "$T/bc/open-paths.missing" && cmp -s "$T/m/p.nohead" "$T/bc/open-paths.nohead" ||
    fail "a whole fresh map: copied with its .missing and .nohead"
  [[ ! -e $T/bc/open-paths.partial ]] || fail "a reused whole map left a .partial behind"
else fail "a whole fresh map of the loop's list is reused"; fi
mk; touch "$T/m/p.partial"; reuse && fail "a partial map is built again, not reused"
mk; rm -f "$T/m/p.missing"; reuse && fail "a map without its .missing is not reused"
mk; BATCH_OPEN_PATHS_AT=$(( now - 1801 )) reuse && fail "a map older than SITE_MAP_REUSE_SECONDS is not reused"
mk; BATCH_OPEN_PATHS_AT=$(( now - 100 )) SITE_MAP_REUSE_SECONDS=60 reuse && fail "SITE_MAP_REUSE_SECONDS bounds the age"
mk; SITE_MAP_REUSE_SECONDS=0 reuse && fail "SITE_MAP_REUSE_SECONDS=0: never reused"
mk; BATCH_OPEN_PATHS_AT=0 reuse && fail "no time (the map could not be built): not reused"
mk; BATCH_OPEN_PATHS_AT=$(( now + 600 )) reuse && fail "a time in the future: not reused"
mk; BATCH_OPEN_PATHS=unavailable reuse && fail "unavailable: not reused"
mk; OPEN_FROM_LOOP=0 reuse && fail "a list other than the loop's (shared or listed here): the map is built again"
mk; ( unset BATCH_OPEN_PATHS; BC=$T/bc; reuse_open_paths ) && fail "no loop map (a lane): built as before"

# 3. wiring
grep -q 'SITE_CLAIM_SHARDS: ${{ vars.SHARD_SITE_SHARDS || '"'0'"' }}' "$ROOT/.github/workflows/batch-pr.yml" || fail "batch-pr.yml passes SITE_CLAIM_SHARDS (variable SHARD_SITE_SHARDS, default 0)"
grep -q 'open_listed && { reuse_open_paths || build_open_paths ' "$ROOT/tools/site_batch.sh" || fail "site_batch.sh tries the loop's map before building one"
grep -q 'BATCH_OPEN_PATHS_AT=$(date +%s)' "$ROOT/tools/batch_pr.sh" || fail "batch_pr.sh stamps its map's time"

(( FAILS == 0 )) && echo "batch site shards: ok" || { echo "batch site shards: $FAILS FAILED"; exit 1; }
