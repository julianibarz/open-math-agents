#!/usr/bin/env bash
# merger_loop.sh verdict(): a head that verdict_one.sh held for the filing order (tools/filing_order.py: an earlier open
# submission of the same file from another author, or a listing that does not cover the head yet) is not given to a
# worker again until the next listing (OMA_FILING_RECHECK, 900 s, plus up to 120 at random). Not marked done while held.
# Any other outcome forgets the wait; the switch off on main (.github/merger-filing-order) ends every wait at once.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
source "$root/tools/site_receipt.sh"
eval "$(sed -n '/^site_hold_save() {/,/^}/p' "$root/tools/merger_loop.sh")"
eval "$(sed -n '/^filing_hold_save() {/,/^}/p' "$root/tools/merger_loop.sh")"
eval "$(sed -n '/^verdict() {/,/^}/p' "$root/tools/merger_loop.sh")"
declare -F filing_hold_save verdict >/dev/null
ROOT="$tmp"; B="$ROOT/base_1"
mkdir -p "$ROOT/done" "$B/tools" "$ROOT/base/.github"
switch() { printf '%s\n' "$1" > "$ROOT/base/.github/merger-filing-order"; }
cat > "$B/tools/verdict_one.sh" <<'SH'
echo "run $OMA_FILING_DIR" >> "$MARK"
case "${HOLD:-}" in
  earlier) touch order_hold.flag; echo "held: filing order: earlier #5 (single, filed 2026-12-01T00:00:00Z) has proofs/mo-9.lean before this pull request" ;;
  stale) touch order_hold.flag; echo "held: filing order not known yet for proofs/mo-9.lean (head not listed yet), asked again after the next listing" ;;
  flag) touch order_hold.flag; echo "held: statement mo-9 is flagged (content/open_review.json on main)" ;;
esac
SH
export MARK="$ROOT/runs"; : > "$MARK"
sha=$(printf '%040x' 7)
runs() { wc -l < "$MARK"; }
case_run() {
  mkdir -p "$ROOT/batch/$1"; echo 7 > "$ROOT/batch/$1/pr.txt"; echo '{"verdict":"accepted"}' > "$ROOT/batch/$1/verdict.json"
  touch "$ROOT/done/$1.3"
  verdict "$1" "$sha" 3 "https://example.invalid/run" 0 1 success "batch #7" batch > /dev/null
}
wait_left() { local p t; read -r p t < "$ROOT/orderhold/$sha"; echo $(( t - $(date -u +%s) )); }
expire() { local p t; read -r p t < "$ROOT/orderhold/$sha"; echo "$p $(( $(date -u +%s) - 1 ))" > "$ROOT/orderhold/$sha"; }
switch on
# held: the worker ran with the filing directory, the wait is saved for this head, not done
HOLD=earlier case_run r1
[[ $(runs) == 1 ]] && grep -qx "run $ROOT/filing" "$MARK"
w=$(wait_left); (( 895 <= w && w <= 1020 ))
[[ ! -e "$ROOT/done/r1.3" && ! -e "$ROOT/done/pr.7.$sha" ]]
grep -q '#7: filing order: earlier #5 (single, filed 2026-12-01T00:00:00Z) has proofs/mo-9.lean before this pull request, asked again in [0-9]*s' "$ROOT/vlog.txt"
# within the wait: no worker, not done
HOLD=earlier case_run r2; case_run r3
[[ $(runs) == 1 && ! -e "$ROOT/done/r2.3" && ! -e "$ROOT/done/r3.3" ]]
# the wait passed: asked again; a listing that does not cover the head yet holds the same way
expire; HOLD=stale case_run r4
[[ $(runs) == 2 && -e "$ROOT/orderhold/$sha" && ! -e "$ROOT/done/r4.3" ]]
# the earlier one was rejected meanwhile: the head gets its verdict, the wait is forgotten
expire; case_run r5
[[ $(runs) == 3 && ! -e "$ROOT/orderhold/$sha" && -e "$ROOT/done/pr.7.$sha" ]]
# the switch turned off (or removed) on main ends a wait at once
rm -f "$ROOT/done/pr.7.$sha"; HOLD=earlier case_run r6
[[ $(runs) == 4 && -e "$ROOT/orderhold/$sha" ]]
switch off; case_run r7
[[ $(runs) == 5 && ! -e "$ROOT/orderhold/$sha" ]]
rm -f "$ROOT/done/pr.7.$sha"; switch on; HOLD=earlier case_run r8
rm -f "$ROOT/base/.github/merger-filing-order"; case_run r9
[[ $(runs) == 7 && ! -e "$ROOT/orderhold/$sha" ]]
# another hold saves no filing wait; a saved wait that does not read is not used; the configured wait
rm -f "$ROOT/done/pr.7.$sha"; switch on; HOLD=flag case_run r10
[[ $(runs) == 8 && ! -e "$ROOT/orderhold/$sha" ]]
mkdir -p "$ROOT/orderhold"; printf '../7;rm 9999999999\n' > "$ROOT/orderhold/$sha"; HOLD=flag case_run r11
[[ $(runs) == 9 ]]
rm -f "$ROOT/orderhold/$sha"; OMA_FILING_RECHECK=100 HOLD=earlier case_run r12
w=$(wait_left); (( 95 <= w && w <= 220 ))
echo 'Verified filing-order holds in the merger loop: wait saved per head until the next listing, released by an answer or the switch.'
