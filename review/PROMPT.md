Read-only review, round 5. Do not edit, push or post anything.

Repository: open-math-agents (Left to Solve). Change: fork julianibarz/open-math-agents branch `queue-fair`, head 0e0c90a12, base upstream main c7d5d217d. `change.diff` is the whole change; `delta.diff` is what changed since round 4 (5ebb18242); `inputs/` has the full changed files. Read your own round-4 review first (~/lefttosolve/scratch/queue-fair-review/review4-<you>.md).

Round-4 findings and what was done (tools/filing_order.py unless noted):
- Unread clock from the first sighting (both reviewers): open.json entries with files null carry "unread" = the listing end when they became unread, kept while unread at the same head (from the previous open.json), else this listing's end. since() (u for at most OMA_FILING_STALE_GO), check() others ("late #k") and own fallback all use it; own fallback filed = max(seen, unread). Test test_changed_and_not_read_again_starts_a_fresh_wait.
- seen recorded only while the listing's base is main (or unknown).
- Batch <-> single retitle in either direction drops the record and re-reads files in the same refresh (test extended, asserts right after the first refresh).
- lib/filingorder.ts: total order (empty since last, then number).
- out check: (listing base known and not main) or stored base not main.

Please confirm each of your round-4 findings is fixed, then look for anything new. Findings with file:line, severity (high/medium/low/nit) and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
