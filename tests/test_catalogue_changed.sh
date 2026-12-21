#!/usr/bin/env bash
# tools/batch_lib.sh catalogue_changed: a statement or proof whose problem's catalogue file (an accepted proposal, or a
# Lean-contract physics problem: tools/lint.py extra problems) changed on main while it was checked is not landed as
# checked, by the site lanes (site_batch.sh plan) or the batch lane (batch_pr.sh). Run: bash tests/test_catalogue_changed.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
fail=0
ok() { echo "ok: $1"; }
bad() { echo "FAIL: $1"; fail=1; }
eval "$(sed -n '/^catalogue_files() {/,/^}/p; /^catalogue_changed() {/,/^}/p; /^root_of() {/p; /^prerequisite_of() {/,/^}/p' "$ROOT/tools/batch_lib.sh")"
ch=$'proofs/other.lean\ncontent/physics/problems/two-qubit-x.json\ncontent/proposals/my-prob.json'
catalogue_changed statements/two-qubit-x.lean "$ch" && ok "physics problem file changed: statement re-checked" || bad "physics statement"
catalogue_changed proofs/two-qubit-x.lean "$ch" && ok "physics problem file changed: proof re-checked" || bad "physics proof"
catalogue_changed statements/my-prob.lean "$ch" && ok "proposal changed: statement re-checked" || bad "proposal"
! catalogue_changed statements/two-qubit.lean "$ch" && ok "another id: not matched (whole name)" || bad "prefix matched"
! catalogue_changed proofs/Erdos1.lean "" && ok "nothing changed: lands" || bad "empty"
! catalogue_changed proofs/two-qubit-x.lean "content/physics/problems/two-qubit-x.json.bak" && ok "whole line only" || bad "partial line"
catalogue_changed reductions/two-qubit-x.R1.lean "$ch" && ok "root reduction: re-checked (root_of)" || bad "root reduction"
catalogue_changed proofs/two-qubit-x.R1.H2.lean "$ch" && catalogue_changed reductions/two-qubit-x.R1.H2.R3.lean "$ch" && ok "steps and nested reductions map to the root" || bad "nested"
[[ $(catalogue_files proofs/my-prob.R2.H1.lean) == $'content/proposals/my-prob.json\ncontent/physics/problems/my-prob.json' ]] && ok "catalogue_files: both files of the root" || bad "catalogue_files"
grep -q 'statements/\* || $p == reductions/\* || $p == proofs/\* ]] && catalogue_changed "$p" "$changed"; then' "$ROOT/tools/site_batch.sh" && ok "site lanes: reductions guarded too" || bad "site reductions"
grep -q 'statements/\* || $p == reductions/\* || $p == proofs/\* ]] && catalogue_changed "$p" "$changed"; then' "$ROOT/tools/batch_pr.sh" && ok "batch lane: reductions guarded too" || bad "batch reductions"
grep -q 'changed=$("${G\[@\]}" diff --no-renames --name-only "$START" "$live") || {' "$ROOT/tools/batch_pr.sh" && ok "batch lane: no renames, a failed diff lands nothing" || bad "batch diff"
grep -q 'watch+=$.\\n."$p"$.\\n."$(catalogue_files "$p")"' "$ROOT/tools/site_batch.sh" && ok "retip watches the catalogue files" || bad "retip watch"
grep -q 'watch+=$.\\n."$p"$.\\n."$(catalogue_files "$p")"' "$ROOT/tools/batch_lib.sh" && ok "group_rebase watches the catalogue files" || bad "group_rebase watch"

# real trees: r_ctx_same (the checking server's env_commit vs main and START) and accept_admit
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
git init -q -b main "$t"; mkdir -p "$t/statements" "$t/content/physics/problems" "$t/tools"
echo s > "$t/statements/foo.lean"; echo '{"verify":"lean"}' > "$t/content/physics/problems/foo.json"; echo l > "$t/tools/lint.py"
git -C "$t" add -A; git -C "$t" -c user.name=t -c user.email=t@t commit -qm a; c0=$(git -C "$t" rev-parse HEAD)
echo '{"verify":"certified"}' > "$t/content/physics/problems/foo.json"; git -C "$t" -c user.name=t -c user.email=t@t commit -qam b; c1=$(git -C "$t" rev-parse HEAD)
git -C "$t" mv content/physics/problems/foo.json content/physics/problems/bar.json; git -C "$t" -c user.name=t -c user.email=t@t commit -qm c; c2=$(git -C "$t" rev-parse HEAD)
G=(git -C "$t"); BLOB=(); proof_rules=(tools/lint.py)
eval "$(sed -n '/^r_blob() {/,/^}/p; /^r_ctx_same() {/,/^}/p' "$ROOT/tools/site_batch_remote.sh")"
eval "$(sed -n '/^accept_admit() {/,/^}/p; /^index_of() {/p; /^on_tree() {/p' "$ROOT/tools/site_batch.sh")"
tree_ready() { return 0; }; index_of() { return 1; }; land_stop_at() { return 1; }; flagged_on() { return 1; }; headers_kept() { return 0; }
on_tree() { local o; o=$("${G[@]}" ls-tree "$1" -- "$2") || return 2; [[ -n $o ]]; }
N=1; PATHS=(reductions/foo.R1.lean); KIND=(reductions); declare -A ENVC=()
ENVC[0]=$c0; START=$c0; r_ctx_same 0 "$c0"; [[ $? == 0 ]] && ok "r_ctx_same: same catalogue: 0" || bad "r_ctx_same same"
r_ctx_same 0 "$c1"; [[ $? == 1 ]] && ok "r_ctx_same: contract changed after the server's check: 1 (checked again)" || bad "r_ctx_same changed"
ENVC[0]=$c1; r_ctx_same 0 "$c1"; [[ $? == 3 ]] && ok "r_ctx_same: server saw a contract that reached main after START: 3" || bad "r_ctx_same start"
ENVC[0]=$c1; START=$c1; r_ctx_same 0 "$c2"; [[ $? == 1 ]] && ok "r_ctx_same: catalogue file renamed away: 1" || bad "r_ctx_same rename"
[[ $(accept_admit 0 "$c0" "$c0") == ok ]] && ok "accept_admit: same catalogue: ok" || bad "admit ok: $(accept_admit 0 "$c0" "$c0")"
[[ $(accept_admit 0 "$c0" "$c1") == catalogue_changed && $(accept_admit 0 "$c1" "$c2") == catalogue_changed ]] && ok "accept_admit: changed or removed contract: catalogue_changed" || bad "admit changed"
grep -q 'catalogue_changed "$p" "$changed"; then' "$ROOT/tools/site_batch.sh" && ok "site lanes: wired in plan" || bad "site_batch.sh wiring"
grep -q 'catalogue_changed "$p" "$changed"; then' "$ROOT/tools/batch_pr.sh" && ok "batch lane: wired" || bad "batch_pr.sh wiring"
(( fail == 0 )) && echo "catalogue_changed: all checks passed"
exit $fail
