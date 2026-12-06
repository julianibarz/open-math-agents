Review this change to open-math-agents (the lefttosolve.com site: a Next.js app on Cloudflare Workers with a D1/SQLite store, lib/submitcore.ts + lib/submitstore.ts; and its GitHub Actions batch job tools/site_batch.sh) for correctness bugs and failure modes. The change: a main-branch file index the batch job pushes to the site (D1 tables main_files/main_sync, /api/queue main_sync action, tools/main_sync.py, site_batch.sh hook). Focus: can a partial, stale or wrong index ever look fresh; chunked full load/delta correctness, base_mismatch races between two shards; added_at must be the oldest first-parent addition; normLen must equal tools/prooflen.py exactly (Unicode, CRLF, code points); OIDC auth of the action; D1 limits (statement size, 2,000 rows per call); the job must never block or fail a claim because of the sync; blob fetching cost in the blob-less clone. The batch job stays the authority: the site must never refuse or drop a file it is not sure about. End with a single line VERDICT: LGTM or VERDICT: CHANGES NEEDED, and list each issue with severity and a concrete fix.

This is round 6. inputs/ROUND5-FINDINGS.md lists the round-5 findings (for PR 1 and PR 2 together, with a cross-PR note) and inputs/ROUND5-RESPONSE.md how each finding for this PR was addressed (rounds 1 to 4 files for history). Verify each fix and that the fixes introduce no new bugs. Report only real defects that can cause a wrong refusal/rejection/purge, data loss, a stalled or blocked batch job, or unbounded cost; mark anything else as a non-blocking note. LGTM means no such defect remains.

## Files (all inside your working directory; stay inside it)
- inputs/change.diff : the change (git diff against its base)
- inputs/... : every changed file after the change, plus lib/submitcore.ts, lib/submitstore.ts, tools/site_batch.sh, tools/batch_check.sh, tools/batch_lib.sh, tools/prooflen.py, lib/mainindex.ts, tools/batch_pr.sh, tools/main_sync.py for context
- inputs/PR-BODY.md : the pull request description
- inputs/ROUND5-FINDINGS.md, inputs/ROUND5-RESPONSE.md : the round-5 findings and how each was addressed (verify these)
- inputs/ROUND4-FINDINGS.md, inputs/ROUND4-RESPONSE.md, inputs/ROUND3-FINDINGS.md, inputs/ROUND3-RESPONSE.md, inputs/ROUND2-FINDINGS.md, inputs/ROUND2-RESPONSE.md, inputs/ROUND1-FINDINGS.md, inputs/ROUND1-RESPONSE.md : earlier rounds, for history

## Rules
- Static review only. No network calls. Do not modify any file; scratch output only under /tmp.
- Your FINAL MESSAGE must be the complete markdown review (saved verbatim). Start it with "# Review", and put the VERDICT line at the very end.
