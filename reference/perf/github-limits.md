# GitHub as the limit: every GitHub limit LtS hit, symptoms, workarounds, and what not to do

**Summary.** From Dec 5 to Dec 18, the LtS landing rate was set by GitHub far more often than by Lean checking.
The checking server sat mostly idle. The limits were:
- search secondary rate limits;
- git-transport throttling ("gitmon", haproxy 503, HTTP 500);
- REST/GraphQL budgets;
- push races on one shared `main`;
- Actions behaviour (concurrency groups, a ~20-runner cap, thinned cron, startup failures, lost `pull_request`
  events, stuck PR sync, a 10 GB cache).

Rule: **before calling anything the bottleneck, check the GitHub-side signals in section 9. Every fix must lower
GitHub calls or bytes, not add them.**

## 1. Search API: secondary rate limit (HTTP 403)
- **Symptom (Dec 7 ~08:30Z to Dec 8 14:36Z):**
  - No `[batch]` landing after 15:36Z, and one `[site]` landing in 4 h. Single-PR merges were unaffected.
  - Site claims died with exit 4, "cannot read the open batches (filing order)", and gave all 100 files back.
- **Cause:** 8,067 open `[batch]` PRs, growing ~50/h. `tools/batch_lib.sh list_open_batches` paged them with
  `search/issues`, ~80 calls per full list. Every one of 6 shards per pass, both lanes every 45 min, and every claim
  listed on its own. GitHub's secondary limit is repo/account-wide, so the lanes starved each other.
- **Stopgap:** the maintainer cancelled the loop (6 shards), and the 2 lanes then listed cleanly.
- **Fix:** shared open-batch list, #224814, carried as #226512, merged Dec 8 14:08Z.
  - One job per 10-min slot lists. A lock tag (create-once is atomic) elects it. It publishes
    `refs/tags/oma-open-batches/list/<at>` (a parentless commit with `queue`, `paths`, `meta`).
  - The other jobs `git fetch` it, then bring it up to date with one small "updated since" search.
  - Search load dropped from up to ~8 concurrent full listings to at most 1 per 10 min.
  - Tags were used because the workflow token can push tags and no workflow runs on them.
- **Follow-up bug (Dec 8):** shards whose tag read failed fell back to searching, hit the limit and stalled 60-70 min.
  The fix (`shared-list-readfail`) uses `ls-remote --tags` with 3 bounded tries. An unreadable tag store now returns
  failure; it never falls back to a full listing.
- **Also:**
  - Search counts are unreliable while throttled. On Dec 13 the maintainer read "a few merges/h" from search; main
    showed 100-175/h.
  - The search index lags minutes.
  - `search/commits` lists PR second parents.
- **Don't:**
  - list open PRs per job or per claim;
  - add search calls to a loop that runs on every shard;
  - judge throughput from search counts.

## 2. Git transport throttling ("gitmon", haproxy, 500s)
- **Symptoms** (merger vlog, Dec 9 onward, worst Dec 12-17):
  - `gitmon refuses to schedule us: fail-fast:network`, `haproxy 503`, `HTTP 500 heavy load`;
  - `unexpected end of JSON input` (empty API bodies);
  - head fetches failing (`headfetchfail` 83-100% of reviews on bad hours);
  - lint reads of main failing;
  - "durable group publication not confirmed" (whole-group DEFER);
  - merges falling to 10-50/h.
- **Triggers we measured:**
  - Fetch herds right after each push. On Dec 11 a push-gap trial 180 -> 120 s drew 5 gitmon fail-fasts in 1 min
    and was rolled back after 13 min.
  - Batch-pr loop start: 6 shards + 2 lanes full-cloning at once (15.5 min), then ~14k-PR listings (Dec 17 13:28Z).
  - A 600k-ref `ls-remote` per pass per job.
  - Deep `blob:none` fetches, including our own measurement fetches (they slowed the shared gate once).
  - PR head fetches of 15-62 MB each (old blob versions from old PR parents). A 16-PR chunk was 105 MB, against
    0.8 MB with `blob:none`.
  - Unbounded lazy fetches in promisor repos (`cat-file -e` with no timeout, under a lock). Fixed by
    `--no-lazy-fetch` (needs git >= 2.44) plus a pre-path deadline (Dec 11).
  - A new host's first history-walking fetch: ~12 min, against 2 s for depth 1 (Dec 18).
- **What worked:**
  - `--filter=tree:0` and depth-1 fetches.
  - One mirror fetch per runner, read by slots via `file://` (main-mirror, Dec 11).
  - Copying objects from sibling slots or the runner base via alternates instead of from GitHub.
  - Keeping recent main refs so local copies stay small (lint-keep, Dec 16: singles +63% in the next hour).
  - `--negotiation-tip=HEAD`.
  - Fast pack settings for local slot copies.
  - Staggering loop shard starts.
  - Reading PR head SHAs via the API instead of git.
  - Checking a commit's ancestry with the compare API instead of a deep fetch (Dec 18).
- **What failed, and why:**
  - **A 60 s bound on head fetches (Dec 16):** heads routinely took >60 s, so 50/66 reviews failed at exactly 61 s
    and singles fell 54 -> 10/h until the revert. Never bound a fetch without first measuring its success-time
    distribution.
  - **An admission-level back-off on fail-fast refusals:** refusals were near-continuous (gaps >= 20 s covered 92%
    of the window), so pauses ran back to back and slots fell to 8/33. Measure a trigger's base rate on real logs
    before throttling on it.
- **Don't:**
  - start many full clones at the same moment;
  - fetch history you only need to read titles from;
  - put shallow or `blob:none` partial state into slot repos that later push;
  - treat refusals as rare events.

## 3. REST / GraphQL budgets
- Per GitHub docs (not measured here): `GITHUB_TOKEN` gets 1,000 REST requests/h per repo (15,000 on Enterprise
  Cloud), and GitHub Apps get up to ~15k/h. The merger's `status.txt` showed an App budget of ~14.7k core and 10k
  GraphQL with most of it unused on Dec 8-11 (one reading showed 97% free). The REST budget was rarely the limit.
- **Exception, Dec 13:** `review_vote.py` in `backlog.yml` made an uncached `GET /contents?ref=main` per open issue.
  One run logged 537 gitmon 429s, 66 haproxy 503s and 3,510 empty-JSON answers in 5.9 h. The fix scheduled the
  review pass (`.github/merger-review-vote`) and stopped it at the first 429.
- GraphQL is cheap per item (100 PRs with files cost 1 point). Use it for bulk reads.
- REST lists omit draft PRs and PRs with deleted branches, and lag force-pushes. Don't make REST-list absence a
  terminal decision. An API-first `confirm_paced_refs` was dropped for this reason, because it would DEFER forever.
- Content creation (Git Data API commits/trees) has its own secondary limit (~500/h per docs). Merge-via-API was
  kept as a fallback only.
- Anonymous `api.github.com` allows 60/h. That is enough for a few run listings from a browser tab, not for
  harvesting.
- **Merger back-off:** `.github/merger-github-backoff` halves the admission cap when >= 50% of worker reads fail in
  3 min. It fired correctly on Dec 13 (busy 43 -> 21). Counting the wrong events (group DEFERs per member, "head:
  unread") cascaded it to 4 slots.

## 4. Push races on one shared `main`
- **Symptom:**
  - Pushes refused with `[rejected] (fetch first|non-fast-forward)` or `cannot lock ref`.
  - The merger's whole group DEFERs ("durable group publication not confirmed").
  - Landings of 2 files took 72 min (13 merger-turn waits + 2 lock races).
- **Mechanics:**
  - The merger needs ~1.5-3 min of quiet main: a 180 s gap, with a prefetch ~92 s before the push.
  - A refused push left the writer clock at now+100 (`merger_spacing.sh writer_transport`), and the 180 s gap then
    applied: a lockout of at least 280 s that also failed `request_can_wait` for older reviews.
  - Site lanes pushed per wave (every 150 s) and took 19-21 of the ~24 gap slots/h. A once-per-process cap on gap
    waits let long claims burst 7 pushes 8-15 s apart.
- **Fixes (Dec 9):**
  - retip: refetch main before each lane push and rebuild if only unrelated paths moved;
  - merger-yield (`BATCH_MERGER_YIELD`, 0 = off): lanes push only within 45 s after a new merger group;
  - site waves at 600/300 s;
  - gap caps reset per wave;
  - starved gap: `BATCH_STARVED_GAP` 480 s while the newest merger group is >600 s old;
  - merger push retry: restore the clock on a clean rejection and rebuild at once, `MERGER_RACE_RETRIES` 3.
  - Merger result: 154-174/h before, then 340/h at 20Z Dec 9, 0 DEFERs.
- **Why the gap exists:** `BATCH_PUSH_GAP` 150 s dates from Dec 1. The stated reason is the mergeability recompute on
  ~50-60k open PRs after every push to main (`batch_pr.sh` ~:53). *Never measured; treat it as a hypothesis.*
- `fatal error in commit_refs_rules` on push is transient. Retry after ~30 s.
- **Don't:**
  - add a new lander to `main` without making it yield to the merger's groups;
  - shorten the push gap without a rate-based rollback trigger;
  - blame "direct pushes" from `search/commits` (those were PR second parents).

## 5. GitHub Actions behaviour
- **Concurrency groups.** `batch-pr.yml` has `cancel-in-progress: false`, and the whole loop shared one group.
  - The "2 h 20 min waiting for a runner" (Dec 4-5) was really runs waiting for the previous run in the group; jobs
    got a runner within ~2-10 s.
  - GitHub keeps only **one pending run per group**: a newer pending run replaces an older one. On Dec 6 runs
    #70-#77 were cancelled while "Waiting for pending jobs" by the next push.
  - Since #200340 the lanes have their own groups (`batch-pr-site-<n>`).
- **Runner cap.** LtS workflows state a cap of 20 hosted runners ("one runner slot out of 20" in `backlog.yml`;
  `test.yml` likewise). The loop + lanes + merger use ~11-14 before CI, so 6 hosted lanes would starve CI. That is
  why rented self-hosted runners were added (split mode). *Conflict:* Dec 2-5 job data showed up to 75 jobs running
  at once. The plan limit was never confirmed with the maintainer.
- **Runner time split (Dec 2-5):** 1,742 runner-hours. batch-check 68% (1,183 h, ~1,450 jobs of ~50 min). Site lanes
  3%.
- **Cron thinning.** On this repo GitHub fires roughly one scheduled run per hour repo-wide.
  - A `*/30` cron never fired over ~14 h (Dec 7).
  - batch-check's `*/30` got 0 runs in 3 h.
  - Fix: trigger on `workflow_run` of busy workflows plus a minimum gap (#225353), or self-dispatch. Never rely on
    `schedule:` for anything time-critical.
- **Startup failures** ("(Unnamed workflow) Startup failure", one shared run-number series), Dec 8:
  - They hit the split merge push and two carry branches. When one hits, nothing else on that push starts.
  - Bisecting found no bad file. The same tree pushed under a **fresh branch name** started normally.
  - Workaround: re-push the same tree as a new `feat/...` branch. Dispatch `deploy-cloudflare` by hand if a merge
    push's deploy never ran.
  - The fork's Actions failed at startup on every push since Nov 30, so the fork is no CI backup.
- **Lost `pull_request` events (Dec 8 05-11Z):**
  - GitHub created no check-proof run for 82 of 85 new fork PRs. PRs opened/h stayed 74-190; check-proof runs
    created/h fell to 13-35. The merger, starved of verdicts, went idle at merges 11-93/h.
  - batch-check's census covers such PRs (no mass re-trigger needed). Remote batch-check was built to speed that
    path, but on Dec 9 it wasted 93.5% of server time on abandoned jobs and was turned off.
  - A PR (#227210) also showed "no checks". Push the head to `feat/**` (where `test.yml` runs on push) to get CI.
- **Stuck PR sync:** `refs/pull/N/head` stayed on the old SHA 75+ min after a fork push ("Processing updates"). The
  maintainer carried the branch to an upstream branch and opened a new PR (#226512).
- **PR creation from the fork failed** (Dec 5 ~22:00Z onward): GraphQL "Something went wrong", empty REST answers,
  "Fork collab can't be granted". The REST call that worked:
  `gh api repos/<upstream>/pulls -f head=<fork>:<branch> -f base=main -f title=.. -f body=.. -F maintainer_can_modify=false`.
  Otherwise post a compare link and let the maintainer open the PR or carry it to a `feat/` branch.
- **Workflow-token pushes start no workflows.** Tags can be pushed with `contents: write`; that is why the shared
  list uses tags.
- **Ghost queued run (Dec 11-13):** a batch-pr run stuck "queued" could not be cancelled (409). The loop's restart
  step counted it, so `[batch]`/`[site]` were off ~17 h (~1,800 proofs lost). The fix: ignore runs queued >30 min.
- **Cache:** the repo cache is 10 GB, LRU-evicted, and was full of CodeQL trap caches. The open-batch map
  (#200056) was **never saved in prod**: our guards (repo usage <= 8 GB, coverage >= 90%) could never be met, a
  bootstrap deadlock. Fixed in #214364.
- **Timeouts:** a 300-min job limit hit loop shards. A 30-min `test` job timeout was hit by a 29m51s serial suite;
  splitting the suite into 3 jobs (#219669) and sharding the site-remote suite (31 -> 4.5 min, #224448) fixed it.
- **Runner image drift:** `timeout` on the newer image exited 124 on SIGTERM (GNU exits 143). OOM kills in the 6G
  scope therefore showed up as "no verdict (exit 124)" faults. Map 124/137 explicitly (#219145). *Image version
  unconfirmed.*
- **Running jobs keep old code.** Lanes read `SITE_REMOTE_*` and other vars at run start, and a loop keeps its own
  checkout. A switch takes effect at the next run (count before/after from there).

## 6. OIDC / Worker side
Not GitHub, but it cost a day. The site's JWKS cache set `fetchedAt` before awaiting the fetch, so concurrent
requests in a fresh isolate got 401 for 60 s (~28k 401s per 85 min on `/api/queue`). Claims retried under the same
claim id then came back empty. Fixed Dec 8 (shared in-flight fetch, failures not cached).

## 7. Agent-side access limits (our tooling)
- The container's `gh` could not read upstream (a same-named fork was attached). Read Actions logs through the
  browser.
- `api.github.com` fetches are blocked from the Discord tab (CSP); open the API URL in its own tab.
- Raw files via `raw.githubusercontent.com` work when git is throttled.
- Fork pushes sometimes fail with "missing necessary objects" (transient) or need `push.negotiate`. Build pushes in
  a throwaway bare repo.
- Big review fetches on the shared gate slow everyone. Keep review fetches shallow.

## 8. What NOT to do (summary)
1. Don't add per-job or per-claim GitHub listings; share one list or mirror.
2. Don't shorten pacing (push gap, fetch bounds) without first measuring the success-time distribution and agreeing a
   rate-based rollback trigger.
3. Don't trust search counts or `search/commits` for throughput; walk main's first-parent chain.
4. Don't rely on `schedule:` or on `pull_request` events always arriving.
5. Don't propose more checking capacity or runners until timing shows that stage binding. Dec 8: a server resize
   was proposed from two queue spikes that never limited landings, and withdrawn.
6. Don't switch off a dependency without listing every switch that depends on it. On Dec 15 the checking server
   stopped, but `SITE_LANE_SPLIT=1` still forced remote checks, and the lanes exited 9 for 2 days.
7. Don't assume a CI failure isn't yours: find the first failing run.

## 9. Checklist: is GitHub the bottleneck right now?
- vlog ticks per 15 min: `gitmon`, `haproxy`, `unexpected end of JSON`, `headfetchfail`, `publication not confirmed`.
- `merger-state/status.txt`: busy vs allowed slots, App budget left.
- Lane logs: "cannot read the open batches", exit 4/9, "Main with history" step > 10 min.
- Actions: check-proof runs created/h vs PRs opened/h; startup failures/h; queued runs > 30 min.
- Pushes on main per hour by lander; refused-push lines (`writer race:`).

## Sources
Threads: "Profile lefttosolve.com infrastructure", "Unblock lane landings stuck on GitHub search limits", "Design
ordered dispatch to the checking server", "Cut #209588 CI time below 11 minutes", "Build the leanfast shadow PR for
Guillaume", "Show where the landing bottleneck is". Project files: `shared-open-list/`, `unblock-queues/`,
`bottleneck-2/`, `bottleneck-3/`, `ordered-dispatch/merger-vlog-1410-1420.txt`. Upstream PRs #200340, #214364,
#219145, #219669, #224448, #224814/#226512, #225353, #227210.
