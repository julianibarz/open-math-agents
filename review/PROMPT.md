Read-only review, round 1. Do not edit, push or post anything.

Repository: open-math-agents (Left to Solve). Change: fork julianibarz/open-math-agents branch `queue-fair`, head 58c47d86a, base upstream main c7d5d217d. `change.diff` here is the whole change; `inputs/` has the full changed files and the files they call (tools/batch_lib.sh list_open_batches, tools/site_receipt.sh, tools/pending_states.py, tools/batch_pr.sh for the existing filing-order rule it mirrors). PR-BODY.md explains intent.

Goal: make "queue skipping" (GitHub issue #219053) impossible. A later submission of a file must never land, and take the first solve, while an earlier submission of the same file from another author is still in the running, across the three lanes: single-file PRs (the merger, tools/verdict_one.sh via tools/merger_loop.sh), [batch] PRs (tools/batch_pr.sh, already yields) and site receipts (tools/site_batch.sh, already yields; the merger's receipt hold is .github/merger-site-yield, turned on by the second commit).

Please look hard for:
1. Remaining ways to jump the queue: races between listing and merge, filing-time tricks (force-push, retitle, editing a batch description, reopening, closing and reopening), same-author or bot handles, case, ids vs paths (proofs/statements/reductions with the same id), step ids, the 2 h fail-open and the 120 h bound.
2. Ways an honest submission can be held forever or the merger stalls: deadlocks or cycles, an earlier PR that never gets a check, listings failing, search API limits, cold start without saved state, state save/load, the orderhold wait never cleared, the filing switch off.
3. Correctness of tools/filing_order.py (first-sighting rule, batches_asof/since staleness, rejected flags bound to heads, title_id parsing vs publish_pending's PID), the verdict_one.sh block (while/case/break flow, contents read and its cache key, URL encoding of paths with ', the comment marker), and the merger_loop.sh changes (filing_refresh in pending_poll, FILING_LISTED, orderhold skip in verdict(), filing_hold_save, state files).
4. Cost: GitHub API and search calls per hour, extra latency for fresh PRs.
5. Test gaps.

List findings with file:line, severity (high/medium/low/nit) and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
