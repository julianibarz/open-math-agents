Review this change to open-math-agents (the lefttosolve.com site: a Next.js app on Cloudflare Workers with a D1/SQLite store, lib/submitcore.ts + lib/submitstore.ts; and its GitHub Actions batch job tools/site_batch.sh) for correctness bugs and failure modes. The change: (on top of PR 1) the door (POST /api/submit) no longer refuses anything on its copy of main: it receipts every file and only returns advisory hints (mainHints: already_on_main, a path already on main; not_shorter, a proof not at least 5% and 20 chars shorter than main's). Dead queued receipts are purged only after the batch job (site_batch.sh --main-sync) confirms each one against its own freshly fetched main. Focus: can a VALID file ever be refused, rejected or purged (fail-open when the index is absent/stale/in progress/missing a path; removed-from-main paths; replacement proofs; a lapsed or quarantined claim whose landing is on main); the purge must use the same state transitions as a lane rejection (release of path claims, credits, counts); bounded D1 work; tools/oma.sh must treat a hinted file as the receipted file it is (never drop it, never resend it). The batch job stays the authority: the site must never refuse or drop a file it is not sure about. End with a single line VERDICT: LGTM or VERDICT: CHANGES NEEDED, and list each issue with severity and a concrete fix.

This is round 5. inputs/ROUND4-FINDINGS.md lists the round-4 findings and inputs/ROUND4-RESPONSE.md how each was addressed (rounds 1 to 3 files for history). Verify each fix and that the fixes introduce no new bugs. Report only real defects that can cause a wrong refusal/rejection/purge, data loss, a stalled or blocked batch job, or unbounded cost; mark anything else as a non-blocking note. LGTM means no such defect remains.

## Files (all inside your working directory; stay inside it)
- inputs/change.diff : the change (git diff against its base)
- inputs/... : every changed file after the change, plus lib/submitcore.ts, lib/submitstore.ts, tools/site_batch.sh, tools/batch_check.sh, tools/batch_lib.sh, tools/prooflen.py, lib/mainindex.ts, tools/batch_pr.sh, tools/main_sync.py for context
- inputs/PR-BODY.md : the pull request description
- inputs/ROUND4-FINDINGS.md, inputs/ROUND4-RESPONSE.md : the round-4 findings and how each was addressed (verify these)
- inputs/ROUND3-FINDINGS.md, inputs/ROUND3-RESPONSE.md, inputs/ROUND2-FINDINGS.md, inputs/ROUND2-RESPONSE.md, inputs/ROUND1-FINDINGS.md, inputs/ROUND1-RESPONSE.md : earlier rounds, for history

## Rules
- Static review only. No network calls. Do not modify any file; scratch output only under /tmp.
- Your FINAL MESSAGE must be the complete markdown review (saved verbatim). Start it with "# Review", and put the VERDICT line at the very end.
