<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZA33ZX9vj3FYM7WbLz7pqs4)_

## [infra] Filing order in every lane, so a later submission can no longer jump the queue (#219053)

### The hole
The batch job (`tools/batch_pr.sh`) and the site's lanes (`tools/site_batch.sh`) already let an earlier open pull request, batch or site receipt from another author go first. The single-file merger (`tools/verdict_one.sh`) checked nothing like it. It merges in check-completion order, so a fresh single-file PR that checks in minutes lands ahead of an earlier PR or batch of the same file that is still waiting for its check, and the first solve goes to whoever merges first. This is what #219053 describes: about 2,268 fresh single-file PRs on Dec 6 overtook earlier PRs and `[batch]` PRs stuck in the backlog. `.github/merger-site-yield` is `off` on main, so single PRs also skip earlier site receipts.

### The fix
When a single-file PR is accepted, `verdict_one.sh` now **holds** it (it never rejects it) while an earlier open submission of the same file from another author is still in the running: any open PR into main, single or `[batch]`, whose files at its current head include this file, unless the merger rejected that head. When the earlier one lands, this PR is rejected at its next turn as a duplicate. If the earlier one is rejected or closed, this PR merges in its turn. A one-time comment tells the author why it is waiting.

**One filing time, by GitHub's clock, used by every lane** (`tools/filing_order.py`): the latest of the PR's opening, its last reopening, its last retargeting and the push of its current head. GitHub gives the push time when the PR still has its one first commit and was never force-pushed (its opening), or when the current head came from a force push (that event's time). Other histories (commits pushed onto an open PR) have no server time: the merger takes the end of the listing that first showed the head and publishes it with that head, and the batch job uses the same time (it waits until the merger has listed its head). A placeholder opened early and filled later, a PR closed and reopened, or one retargeted to main does not keep its early place, and nothing depends on commit dates the author controls.
- The merger publishes each PR's filing time to the site as `since` (and a single PR's one file as `f`). The site's `/api/pending?view=earliest` orders by it, so the batch job and the site's lanes compare the same times.
- `tools/batch_pr.sh` compares its own filing time (`filing_order.py filed`) with the earlier single PRs' and receipts'.

**Files come from GitHub**, the PR's own file list at its current head (every page, up to 3,000), never its title or batch description. A PR not titled `[batch]` with several files cannot merge as a submission, so it holds nothing. Title, base, reopening and retargeting are read again whenever the listing shows the PR updated. PRs not into main, `[infra]` and `[site]` hold nothing, in the merger and in the site's view=earliest. A PR whose details changed and are not read again yet counts as unread.

**Load.** The merger already lists every open PR every 15 minutes. `filing_refresh` reads only PRs and heads it has not read before, and PRs updated since (GraphQL, 30 PRs a call, at most 240 s a listing, stopping on a low GraphQL budget), keeps them per PR and head, and saves them and the first sightings with the merger's state. There are no search API calls and no contents reads. With about 2,000 new heads a day, that is about 70 calls a day plus one per 100 files of a large batch, plus the updated PRs (a few calls a listing).

**Bounded, so nothing can lock a problem for good, and nothing goes through unchecked when GitHub is slow:**
- An earlier submission holds for at most `OMA_FILING_HOLD_HOURS` (120, as `SITE_MISSING_HOLD_HOURS`) after its filing time.
- A PR waits until a listing has shown and read its own head, and the heads of PRs opened before it; the batch job and the site's lanes likewise wait for unread PRs from other authors filed before them (the site lists them oldest first).
- If the listings fail, or a head stays unread, for `OMA_FILING_STALE_GO` (2 h), what cannot be decided goes ahead (logged), but every known earlier submission still holds.
- A held PR head is not given a worker again until the next listing (`orderhold/<pr>.<head>`, at most `OMA_FILING_RECHECK`, 900 s plus jitter).

**Site.** `lib/filingorder.ts` parses the merger's rows and answers view=earliest (with `unresolved`, and `mine` for `pr=<n>`). Rows kept only for the filing order (a `[batch]` PR, an unread PR with an odd title) are not shown on contributor pages or counted by the desk.

**Switches.** `.github/merger-filing-order` is `on`. Turning it `off` with a commit to main ends every wait at once and restores the old `since` (opening time). The second commit turns `.github/merger-site-yield` on (the existing reviewed receipt hold), now compared with the filing time, so single PRs also yield to earlier site receipts. It is separate so you can drop it.

**Known limits.** Two `[batch]` PRs still order by PR number among themselves, and the site lanes still compare a receipt with a batch's opening time, as today (a batch force-pushed later then makes both wait, never lets the later one first). Merges by a person (`backlog_pass.sh` human review) are not held. The 120 h bound is deliberate: an earlier PR whose check never comes cannot keep a problem from everyone (tunable, `OMA_FILING_HOLD_HOURS`).

### Expected effect
- Fairness: across single PRs, batches and site receipts, the earliest still-valid submission of a file now lands first. That closes the queue jump in #219053 for new submissions.
- Speed: about 1.0x landed files/hour for this PR alone; the cumulative estimate is unchanged. Holds use no slot. A fresh single PR can wait up to about 15 minutes longer before it merges (until the next listing has read its head).
- Not in this PR: recomputing past first-solve credit (the audit data in #219053 could drive a one-off backfill), and proof-similarity checks (#217378).

### Tests
`tests/test_filing_order.py` (30 cases, incl. a fresh wait after a change that is not read again, incl. two PRs on one commit, reopen/retarget/retitle after the first read, many-file non-batch, missing PR and low budget, own head unread for hours, gh stubbed with GraphQL answers: any title or description, files past the first page, rejected at its head, non-main and `[infra]`/`[site]`, force push, commits without a server time, reopen and retarget, heads read once, unread PRs, outages, hold bound, order, bots, `since`, `filed`, and `verdict_one.sh` end to end incl. the site receipt compared with the filing time) and `tests/test_merger_filing_hold.sh` (the wait per PR and head, released by a listing, an answer or the switch). `tests/test_batch_pr.sh` 12f (switch on: GitHub's push time vs singles' since, first-sighting time from the site's list or wait, reopened since, unresolved earlier singles), `tests/test_site_batch.sh` 4c (receipts wait for unread earlier PRs), `tests/filing-order-route.test.mjs` (the site's rows and view=earliest). Added to `test.yml`. `test_site_receipt_yield.py`, `test_merger_site_hold.sh`, `test_pending_publish.sh`, `test_pending_index.py` and `pending-snapshot.test.mjs` pass.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqeHMowMn8ET3EFyqGF
