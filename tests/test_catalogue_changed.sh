#!/usr/bin/env bash
# tools/batch_lib.sh catalogue_changed: a statement or proof whose problem's catalogue file (an accepted proposal, or a
# Lean-contract physics problem: tools/lint.py extra problems) changed on main while it was checked is not landed as
# checked, by the site lanes (site_batch.sh plan) or the batch lane (batch_pr.sh). Run: bash tests/test_catalogue_changed.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
fail=0
ok() { echo "ok: $1"; }
bad() { echo "FAIL: $1"; fail=1; }
eval "$(sed -n '/^catalogue_changed() {/,/^}/p' "$ROOT/tools/batch_lib.sh")"
ch=$'proofs/other.lean\ncontent/physics/problems/two-qubit-x.json\ncontent/proposals/my-prob.json'
catalogue_changed statements/two-qubit-x.lean "$ch" && ok "physics problem file changed: statement re-checked" || bad "physics statement"
catalogue_changed proofs/two-qubit-x.lean "$ch" && ok "physics problem file changed: proof re-checked" || bad "physics proof"
catalogue_changed statements/my-prob.lean "$ch" && ok "proposal changed: statement re-checked" || bad "proposal"
! catalogue_changed statements/two-qubit.lean "$ch" && ok "another id: not matched (whole name)" || bad "prefix matched"
! catalogue_changed proofs/Erdos1.lean "" && ok "nothing changed: lands" || bad "empty"
! catalogue_changed proofs/two-qubit-x.lean "content/physics/problems/two-qubit-x.json.bak" && ok "whole line only" || bad "partial line"
grep -q 'catalogue_changed "$p" "$changed"; then' "$ROOT/tools/site_batch.sh" && ok "site lanes: wired in plan" || bad "site_batch.sh wiring"
grep -q 'catalogue_changed "$p" "$changed"; then' "$ROOT/tools/batch_pr.sh" && ok "batch lane: wired" || bad "batch_pr.sh wiring"
(( fail == 0 )) && echo "catalogue_changed: all checks passed"
exit $fail
