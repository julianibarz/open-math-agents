Read-only review, round 2. Do not edit, push or post anything.

Repository: open-math-agents (Left to Solve). Change: fork julianibarz/open-math-agents branch `queue-fair`, head 4efd925bb, base upstream main c7d5d217d. `change.diff` is the whole change; `delta.diff` is what changed since round 1 (58c47d86a); `inputs/` has the full changed files and the files they call. PR-BODY.md explains intent. Your round-1 reviews are in ~/lefttosolve/scratch/queue-fair-review/review1-codex.md and review1-antigravity.md (or similar names in that folder): read them first.

Round 2 redesign in answer to round 1:
- Filing time by GitHub's clock only: max(opening, last reopen, last retarget, push of the current head); push time from the single first commit (no force push) or the force-push event whose afterCommit is the head; otherwise the merger's first sighting (listing end) or, in batch_pr.sh, now.
- One filing time for every lane: the merger publishes it as `since` (+ `f` = the single PR's file) to /api/pending; view=earliest orders by since then PR number (app/api/pending/route.ts); batch_pr.sh uses `filing_order.py filed` for its own time.
- Files from GitHub GraphQL `files` (all pages) per head, read once and kept (heads.json, saved with merger state); no titles, no batch descriptions, no search API, no contents reads.
- Rejected only at the rejected head (rejected.txt + done/pr.<n>.<head>); base != main and [infra]/[site] titles excluded.
- Outage rules: own head not listed+read -> wait; PRs opened before my filing time with unread files -> wait; after OMA_FILING_STALE_GO (from asof, or from the merger start before any listing) these go ahead ("late"), known earlier ones still hold.
- orderhold keyed by PR+head, released by a newer listing (open.json asof) or OMA_FILING_RECHECK; replace mode skipped.

Please check that each of your round-1 findings is fixed or answered, then look hard for anything new:
1. Remaining ways to jump the queue (timing tricks, force-push sequences, reopen/retarget, bots and case, batch vs single vs receipt, races between listing, read and merge).
2. Ways an honest submission is held forever or the merger stalls (GraphQL errors, partial reads within the 240 s budget, head moves during read, cold start, state save/load, PR numbers vs heads.json pruning).
3. Correctness of tools/filing_order.py, the verdict_one.sh block, merger_loop.sh (publish_pending FILED/since, filing_refresh, filing_held/filing_hold_save, state files), batch_pr.sh filed/fresh logic, route.ts ordering.
4. Cost: GraphQL points per listing and per day (GraphQL `files` and timelineItems costs), extra latency.
5. Test gaps.

List findings with file:line, severity (high/medium/low/nit) and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
