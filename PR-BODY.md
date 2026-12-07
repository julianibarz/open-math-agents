<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZ93rS8WiW38ksf7wD2CX7bX)_

## [infra] One shared list of open batches for all batch jobs

### Why
Since about 08:30 UTC on 7 Dec, lane landings have nearly stopped: no `[batch]` landing after 15:36Z and one `[site]` landing (24 files, 18:07Z) after 16:33Z. Single-PR merges are not affected.

There are now ~8,067 open `[batch]` PRs on main (about 50 more an hour). `tools/batch_lib.sh list_open_batches` pages through all of them with `search/issues`, ~80 requests per list. Every batch-loop pass on each of the 6 shards (`tools/batch_pr.sh`), each site lane every 45 min (`tools/site_lane.sh`), and every claim that was not handed a list (`tools/site_batch.sh` filing order) lists them on its own. GitHub answers with secondary-rate-limit 403s, the list cannot be completed, and `site_batch.sh` dies with exit 4, "cannot read the open batches (filing order)", giving the claim back (site-0 #97 run 47874124840, site-1 #94 run 47854584420).

### What
`shared_open_batches` in `tools/batch_lib.sh`: one job lists, the others reuse its list.

- A list is published as a tag `refs/tags/oma-open-batches/list/<at>` (`<at>` = when the listing began). The tag points at a parentless commit with `queue`, `paths` (exactly what `list_open_batches` writes) and `meta` (`at <at> count <lines>`). Tags are used because the workflow token may push tags (as the credit markers do) and no workflow runs on them.
- The newest list under 10 min old (`BATCH_LIST_SHARE_SECONDS`, 600) is fetched with git and used.
- Otherwise one job lists. It must create the 10-minute slot's lock tag `refs/tags/oma-open-batches/lock/<slot>`; creating a tag that exists is refused. No new lock is taken while a listing is under way (the newest lock has no list after it and is younger than `BATCH_LIST_SECONDS` + 180 s). If a lock for a later slot appears after this job's push (a push that stalled across a slot edge), the later one lists and this job waits. Only a job whose clock is within 30 s of GitHub's takes a lock. A lister whose listing fails, or whose list cannot be published, deletes its lock so the next job takes over at once.
- Meanwhile the others use the newest list under `BATCH_LIST_SHARE_MAX` (6600 s, inside the claims' 2-hour limit). If there is none, they wait for the new list (up to the lease + 600 s, restarted for each new listing, at most 3 times). If a listing is still under way at the end, the call fails (the caller's existing failure path) rather than start a second full listing. A job that cannot take a lock (clock off, or the lock refused by a rule) and has no young list lists by itself at once, as today.
- A list taken from another job is brought up to date first: the open batches updated since it began (reopened, retitled or retargeted to main) are added, and the file tables of updated batches are replaced with their current ones, with one search (usually a single page, 3 tries), as `list_open_batches` does at its end. If that search fails, the list is not used and the caller fails as it does today.
- Clocks: lists dated more than 60 s ahead are ignored. A job publishes only when its clock is within 30 s of GitHub's (the `Date` of an HTTPS answer). Claims keep a 60 s margin (`SITE_LIST_SKEW_SECONDS`) between a list made by another job and receipt times.
- Fail safe: if the tags cannot be read, the job lists by itself exactly as today. A list that fails its checks (meta, line count, line format) is skipped for the next older one. Blob reads are time-boxed (the checkout is a `blob:none` partial clone).
- The lister deletes tags older than 1 h (`BATCH_LIST_SHARE_KEEP`), keeping the newest list. This is best effort; a refused delete is logged.
- `BATCH_LIST_SHARE=0` turns sharing off.

Callers:
- `tools/batch_pr.sh` loop: each pass takes the shared list; `SITE_OPEN_QUEUE_AT` = the list's start time.
- `tools/site_lane.sh`: takes the shared list before a claim when its list is older than `SITE_LANE_LIST_MINUTES` (now 10, was 45), checking at most once a minute (a cheap `ls-remote`).
- `tools/site_batch.sh open_listed`: with no list handed over, takes the shared list instead of searching, and applies the existing rule: receipts received after the list began wait for the next list.
- Maintainer runs of a single batch (`batch_pr.sh <pr>`) still list by themselves (the batch may be newer than the shared list).

Filing-order safety is unchanged. Every batch opened before the list began is on it; one closed since only holds more. A receipt or batch newer than the list waits for the next list, as with the loop's list today.

### Expected effect
Search use drops from up to ~8 concurrent full listings plus per-claim fallbacks to at most one full listing per 10 min, never two at once, plus one small "updated since" search per job that reuses a list. Claims stop failing with exit 4. Before the stall (02-13Z Dec 7), `[site]` landed ~142 files/h and `[batch]` ~27 files/h; since 16:33Z both are near zero. This PR should restore lane landings to about 170 files/h. That is a stall fix: 1.0x against the pre-stall rate, cumulative unchanged.

### Tests
- New `tests/test_open_share.sh` (local bare repo as GitHub, `blob:none` partial clones as the workflow's, stubbed listing and search): first job lists and publishes; fresh list taken, with a batch reopened since added (and not used when that search fails); listing under way (also the previous slot's lock at a slot edge) -> stale list taken, no second lock; expired lock -> taken over; no young list -> waits, takes a list published meanwhile, takes over a freed lock, or lists itself after the wait; failed lister frees its lock; list failing its checks -> next older one; future-dated list ignored; clock off GitHub's -> not published; unreadable tags / refused lock / `BATCH_LIST_SHARE=0` -> lists itself; pruning keeps the newest list; failed listing returns 1.
- `tests/test_site_lane.sh`, `tests/test_batch_list.sh`, `tests/test_site_batch.sh`, `tests/test_site_batch_remote.sh`, `tests/test_batch_pr.sh` pass. The claim tests set `BATCH_LIST_SHARE=0`, because each case changes the stubbed search within one 10-minute slot. (`tests/test_batch_recovery.sh` and the two "tree-less sweep" cases fail the same way on main.)

### Notes for maintainers
- About 6 lists an hour, each a parentless commit of ~1-3 MB of text, plus 6 empty lock commits. The lister deletes tags older than 1 h (keeping the newest list), so about 6 lists and 6 locks exist at any time. If a ruleset blocks deleting tags, they pile up: allow deleting `refs/tags/oma-open-batches/*`.
- No workflow runs on these tags: every `on: push` in .github/workflows has a `branches:` filter, and pushes made with the workflow token start no runs anyway. `actions/checkout` fetches no tags by default and the batch scripts fetch with `--no-tags`. A full `git clone` downloads the ~6 current lists (batch-pr.yml's `blob:none` clone only their commits and trees).
- Permissions: only jobs that already push to main write these tags (the loop's shards, the site lanes, their claims: `contents: write`). That includes site lanes on rented runners, which already land on main with the same token; nothing new is granted. Fork PR workflows have read-only tokens and cannot push tags.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqesKE3oHVvnCXsgYLz
