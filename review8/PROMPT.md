# Review round 8: site-second-try (lefttosolve2/open-math-agents PR #202396)

You reviewed round 7 (review7/codex.md, review7/antigravity.md: copied here as round7/). This round fixes those findings.
Review ONLY whether the round-7 findings are fixed correctly and whether the fix introduces anything new.

Inputs:
- inputs/delta.diff: git diff 68e6418 (round 7) .. 63bac52 (this round), tools lib app tests
- inputs/change.diff: the whole change vs upstream base 3fe7c1e
- inputs/files/: the changed files at 63bac52 (plus tools/check.sh, tools/batch_check.sh for context)
- PR-BODY.md: updated PR description (check it matches the code)
- round7/: your round-7 reviews

Round-7 fixes claimed:
1. A file with slow>0 or runnerFaults>0 that is accepted sets PASSED (-> slowPassed on a defer) whatever second_try_ok is, as long as the claim gave numeric counts (SITE_SECOND_TRY=0 included). Regression test 170.
2. SITE_RUNNER_FAULTS read as decimal (10#). Test 172 (08).
3. D1: binds contiguous (?1 seq, ?2 claim, ?3 time); INSERTs list (seq, n, f, at) explicitly.
4. Comments (site_batch.sh header, exit-124 note, route.ts report doc, test 13 header) and PR body.
5. Tests: f=f+1 conflict, slow after runnerFault and vice versa (each keeps the other), slowPassed clears both, non-holder runnerFault/slowPassed are no-ops, parseResults strictness for runnerFault/slowPassed, empty checker output, missing runnerFaults -> old path, landed sends no slowPassed (asserted on reports.log).
Not done (say if you think it must be): a site_batch.sh end-to-end test of 3 refunds then 5 counted faults (the store test covers counts, test 13 covers the 4th runner failure -> fault and last-attempt-alone separately); a D1 batch-rollback test (node:sqlite stub has no failing release to inject).

Answer: LGTM or CHANGES NEEDED, then each objection with severity (blocker/high/medium/low) and file:line. Read-only: do not edit, push or post anything.
