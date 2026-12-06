Review this change to open-math-agents (the lefttosolve.com site: a Next.js app on Cloudflare Workers with a D1/SQLite store, lib/submitcore.ts + lib/submitstore.ts; and its GitHub Actions batch job tools/site_batch.sh) for correctness bugs and failure modes. The change: (on top of PR 1) claim-time handling of proofs filed before their prerequisite (statement/reduction) reached main: cheap rejection with the batch job's exact 'filed early' rule and a hold while the prerequisite is still queued at the site. Focus: does it exactly preserve the owner's filed-early rule (tools/site_batch.sh ~386-413, receipt time vs first-parent addition time, same-submission exception, replacements exempt); can a valid proof be rejected or held forever; fail-open on stale index; cost per claim (D1); interaction with claim()'s other logic; SQL built by string interpolation. The batch job stays the authority: the site must never refuse or drop a file it is not sure about. End with a single line VERDICT: LGTM or VERDICT: CHANGES NEEDED, and list each issue with severity and a concrete fix.

This is round 3. inputs/ROUND2-FINDINGS.md lists the round-2 findings and inputs/ROUND2-RESPONSE.md how each was addressed (round 1 files for history). Verify each fix and that the fixes introduce no new bugs. Report only real defects that can cause a wrong refusal/rejection/purge, data loss, a stalled or blocked batch job, or unbounded cost; mark anything else as a non-blocking note. LGTM means no such defect remains.

## Files (all inside your working directory; stay inside it)
- inputs/change.diff : the change (git diff against its base)
- inputs/... : every changed file after the change, plus lib/submitcore.ts, lib/submitstore.ts, tools/site_batch.sh, tools/batch_check.sh, tools/batch_lib.sh, tools/prooflen.py for context
- inputs/PR-BODY.md : the pull request description

## Rules
- Static review only. No network calls. Do not modify any file; scratch output only under /tmp.
- Your FINAL MESSAGE must be the complete markdown review (saved verbatim). Start it with "# Review", and put the VERDICT line at the very end.
