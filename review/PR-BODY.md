<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZA33ZX9vj3FYM7WbLz7pqs4)_

## [infra] Merger: filing order, so a later submission can no longer jump the queue (#219053)

### The hole
The batch job (`tools/batch_pr.sh`) and the site's lanes (`tools/site_batch.sh`) already let an earlier open pull request, batch or site receipt from another author go first. The single-file merger (`tools/verdict_one.sh`) did not check anything like it. It merges in check-completion order, so a fresh single-file PR that checks in minutes lands ahead of an earlier PR or batch of the same file that is still waiting for its check, and the first solve goes to whoever merges first. This is the mechanism #219053 describes: about 2,268 fresh single-file PRs on Dec 6 overtook earlier PRs and `[batch]` PRs that were stuck in the backlog. `.github/merger-site-yield` is `off` on main, so single PRs also skip earlier site receipts.

### The fix
When a single-file PR is accepted, `verdict_one.sh` now **holds** it (it never rejects it) while an earlier open submission of the same file from another author is still in the running:
- an earlier single-file PR for the same problem id (from its title, as `/api/pending?view=earliest` matches), not rejected at its current head, or
- an earlier `[batch]` PR whose description lists the file,

and only once that earlier head is seen to actually have the file (one contents read per candidate head and file, kept). When the earlier one lands, this PR is rejected at its next turn as a duplicate. If the earlier one is rejected or closed, this PR merges in its turn. A one-time comment tells the author why it is waiting.

**Filing time = when the merger first saw the PR's current head.** That is the opening time for a PR's first head, or the listing time for a head pushed onto an older PR. A placeholder PR opened early and force-pushed later with a copied proof does not keep its early place.

**Data, no new GitHub load on the common path.** The merger already lists every open PR every 15 minutes (`publish_pending`). `filing_refresh` adds `list_open_batches` (search API, `tools/batch_lib.sh`, as the batch job uses it) and writes `$ROOT/filing/open.json` with `tools/filing_order.py`. The first-sighting table (`filing-seen.tsv`) is saved with the merger's state. A PR nobody else filed first costs no API call.

**Bounded, so nothing can lock a problem for good:**
- An earlier submission holds for at most `OMA_FILING_HOLD_HOURS` (120, as `SITE_MISSING_HOLD_HOURS`) after it was filed, so one whose check never runs cannot squat a problem.
- Until a listing shows this PR's current head, the PR waits for the next listing (about 15 minutes).
- If the listings keep failing for `OMA_FILING_STALE_GO` (2 h), the PR goes ahead, logged.
- A held head is not given a worker again until `OMA_FILING_RECHECK` (900 s plus jitter) has passed (`orderhold/`, as `sitehold/`).

**Switches.** `.github/merger-filing-order` is `on`. Turning it `off` with a commit to main ends every wait at once. The second commit turns `.github/merger-site-yield` on, the existing reviewed receipt hold, so single PRs also yield to earlier site receipts. It is separate so you can drop it if you prefer to keep it off. It fails closed while the site's live switch is on.

### Expected effect
- Fairness: across the three lanes (single PRs, batches, site receipts), the earliest still-valid submission of a file now always lands first. That closes the queue jump in #219053 for new submissions.
- Speed: about 1.0x landed files/hour for this PR alone, and the cumulative estimate is unchanged. Holds use no slot. A fresh single PR can wait up to about 15 minutes longer before it merges (until the next listing shows its head).
- Not in this PR: recomputing past first-solve credit (the maintainers' call; the audit data in #219053 could drive a one-off backfill), and proof-similarity checks (#217378).

### Tests
`tests/test_filing_order.py` (17 cases: earlier single or batch holds; rejected, closed, later or same author does not; a force-push is a new filing; the benefit of the doubt without saved state; unlisted head and stale listings wait, then go after 2 h; hold bound; order; verdict_one end to end with the contents read, the comment once, a cached answer and an unreadable head) and `tests/test_merger_filing_hold.sh` (the merger's wait per head, released by an answer or the switch). Added to `test.yml` next to step 3. `tests/test_site_receipt_yield.py` and `tests/test_merger_site_hold.sh` still pass.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqeHMowMn8ET3EFyqGF
