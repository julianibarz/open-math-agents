Review this change to open-math-agents (the lefttosolve.com site: a Next.js app on Cloudflare Workers with a D1/SQLite store, lib/submitcore.ts + lib/submitstore.ts; and its GitHub Actions batch job tools/site_batch.sh) for correctness bugs and failure modes. The change: (on top of PR 1) refusing at submit (POST /api/submit) files whose path is already on main (already_on_main) or proofs that are not at least 5% and 20 chars shorter than main's (not_shorter), and purging such queued receipts after each main_sync. Focus: can a VALID file ever be refused or purged (fail-open when the index is absent/stale/in progress/missing a path; removed-from-main paths; replacement proofs; a lapsed or quarantined claim whose landing is on main); the purge must use the same state transitions as a lane rejection (release of path claims, credits, counts); bounded D1 work; tools/oma.sh must drop, not resend, these files. The batch job stays the authority: the site must never refuse or drop a file it is not sure about. End with a single line VERDICT: LGTM or VERDICT: CHANGES NEEDED, and list each issue with severity and a concrete fix.

This is round 2. inputs/ROUND1-FINDINGS.md lists your round-1 findings and inputs/RESPONSE.md how each was addressed. Verify each fix, check the fixes did not introduce new bugs, and review the whole change again.

## Files (all inside your working directory; stay inside it)
- inputs/change.diff : the change (git diff against its base)
- inputs/... : every changed file after the change, plus lib/submitcore.ts, lib/submitstore.ts, tools/site_batch.sh, tools/batch_check.sh, tools/batch_lib.sh, tools/prooflen.py for context
- inputs/PR-BODY.md : the pull request description

## Rules
- Static review only. No network calls. Do not modify any file; scratch output only under /tmp.
- Your FINAL MESSAGE must be the complete markdown review (saved verbatim). Start it with "# Review", and put the VERDICT line at the very end.
