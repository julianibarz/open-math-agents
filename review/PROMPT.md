Read-only review, round 7 (delta after the maintainer's review). Do not edit, push or post anything.

Repository: open-math-agents (Left to Solve). PR lefttosolve2/open-math-agents#224748, head julianibarz:queue-fair 6a3e3b0d2. `delta.diff` = changes since your LGTM at 651e8032a (674070218 is only the R6-1 guard); `change.diff` = the whole PR vs c7d5d217d; `inputs/` the full files.

Metavert (maintainer) reviewed 674070218 and asked, before switch-on:
1. Switch-on stall: ~50k open PRs, none read; every lane would wait ~2 h, then one "late #k" line per unread PR per verdict, and the catch-up would eat the merger's GraphQL budget (LOW_BUDGET 500 < one full listing). Asked: a warm-up that reads but doesn't hold until nothing is unread, one summary line, a budget reserve of at least one listing.
2. One junk [batch] can hold everyone's singles on up to 3,000 files for 120 h, although batch_pr.sh lands nothing past BATCH_MAX (200) and only added files or changed proofs. Asked: a batch over BATCH_MAX holds nothing; use changeType so only ADDED (and MODIFIED proofs/) count.

What was done (tools/filing_order.py, tools/merger_loop.sh):
- Warm-up: open.json "ready" (+ filing/ready, saved/loaded with merger state, removed by filing_refresh when the switch is off). Not ready: unread PRs hold nothing (check: one "late N earlier pull requests not read yet (warming up)" line), own unread head goes ahead filed at max(seen, unread), since() publishes no "u". Ready once a listing ends with 0 unread (not out); sticky. Known (read) earlier submissions hold from the start.
- Reads: batches first (listing title), then oldest first.
- Budget: OMA_FILING_MIN_BUDGET 2000 left floor, OMA_FILING_POINTS 1000 spent per refresh (rateLimit.cost summed, also on file pages); first files page 30 instead of 100.
- Files: changeType kept; landable = PATH_RE and (ADDED|RENAMED|COPIED, or MODIFIED|CHANGED under proofs/), as batch_pr.sh's diff --no-renames (A, or M proofs/). Non-[batch] with >1 file or [batch] with > BATCH_MAX (env, 200) files: not read, holds nothing (since x for singles).
- Late notes for unread PRs collapsed into one line.
Tests: test_filing_order.py 32 (warm-up, landable files, BATCH_MAX), all suites pass.

Check the delta for correctness and anything new (especially: can warm-up let a later PR jump a KNOWN earlier one; can "ready" be reached wrongly or never; budget accounting; changeType values GitHub returns: ADDED, DELETED, MODIFIED, RENAMED, COPIED, CHANGED). Findings with file:line, severity and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
