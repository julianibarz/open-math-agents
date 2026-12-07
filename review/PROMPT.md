Read-only review, round 4. Do not edit, push or post anything.

Repository: open-math-agents (Left to Solve). Change: fork julianibarz/open-math-agents branch `queue-fair`, head 5ebb18242, base upstream main c7d5d217d. `change.diff` is the whole change; `delta.diff` is what changed since round 3 (a1e79397b); `inputs/` has the full changed files. PR-BODY.md explains intent. Read your own round-3 review first (~/lefttosolve/scratch/queue-fair-review/review3-<you>.md).

Round-3 findings and what was done:
- route.ts POST dropped [batch] and unread non-id rows -> parsing moved to lib/filingorder.ts publishedRow: rows with a valid f get the id from f; rows with h/u/x and no id are kept with id ""; lib/submissions.ts (queueIndex, openStates) and app/api/desk/next skip id "" rows (shown()), so contributor pages and desk counts are unchanged. view=earliest logic in earliestFor (same file): byId skipped for id "".
- unresolved cut to the newest 200 -> sorted oldest first (since, then number) before the cap.
- Retarget re-read only details -> a base change (or a retitle to [batch] with unread files) drops the record and re-reads files in the same refresh; listing base != main is not read at all ("out" from the listing).
- Details changed (listing updated_at moved, or listing base main vs stored base) but not re-read -> the PR counts as unread (unknown) until re-read, not its old place.
- Non-batch PR without exactly one submission file -> since gives {"x":1}.
- filed_of on no server push time prints "now <floor>"; batch_pr uses max(mine.since, floor) (test: reopened after the merger saw it).
- Site lanes (site_batch.sh) now wait on `unresolved` entries filed at or before the receipt (bounded: since() lists u for at most OMA_FILING_STALE_GO); test_site_batch.sh 4c.
- GraphQL budget: one budget state across all passes and file pages, rateLimit read on pages too, checked before every call.
- Tests: tests/filing-order-route.test.mjs (POST rows, earliest, unresolved >200 oldest-first, mine for [batch]) added to test.yml; hold test wc -l portable; new unit cases (retarget away and back, failed re-read -> unknown, non-single x). Not added: an end-to-end publish_pending with since (jq expression checked by hand; the test harness has no GraphQL).
- Logging rateLimit.cost: not added (low).

Please confirm each of your round-3 findings is fixed or acceptably answered, then look for anything new. Findings with file:line, severity (high/medium/low/nit) and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
