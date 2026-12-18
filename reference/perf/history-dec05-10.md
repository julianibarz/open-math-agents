# LtS performance history, Dec 5-10: from first profile to "GitHub is the limit"

**Summary.** On Dec 5 the project started by measuring before proposing anything.
- **First finding:** most site claims landed nothing, because a cold open-batch map left files unmappable. The
  famous "2 h runner wait" was a concurrency group, not a runner shortage.
- **Dec 5-7:** a stack of reviewed PRs (map, lane groups, timing logs, straggler retry, fair share, dedupe, ordered
  dispatch to a checking server, OOM fix, CI split). Each was useful, but none moved landings much. Three
  self-inflicted bugs and several GitHub limits ate the gains.
- **Dec 7-9:** GitHub search limits stalled the lanes. Then fork PRs lost their CI runs, and push races starved the
  merger.
- **Dec 8 lesson (project lead):** wrong assumptions cost days. The bottleneck was GitHub limits and CI, not
  checking. Start every fix from measured evidence.
- **Dec 9-10:** fixed push contention (merger ~165/h -> 340/h at peak). The binding stage then moved to the `[batch]`
  lane and filing order, which held back the site lane.

All times UTC. Rates are files (proofs) per hour landed on main unless stated.

## Timeline

| When | Event | Measured effect / note |
|---|---|---|
| Dec 5 18:07 | Profiling starts: "can't optimize what you can't measure". Read-only harvest of Actions runs/jobs/logs (Dec 2-5) | First doc in ~20 min loops; unverified claims flagged |
| Dec 5 18:18 | Findings: 62/90 claims (69%) never reached Lean (cold open-batch map, 3,800-5,800 batches unmapped); 7 slow phases = 63% of check time; "2h20 runner wait" = batch-pr concurrency group (jobs start in seconds) | Red-team recount 19:11: 77/116 claims empty, 972 (10.6%) of claimed files checked, 2-lane util 90%, push gap 7% |
| Dec 5 18:46 | Runner-hours Dec 2-5: 1,742 h; batch-check 68%, site lanes 3%; up to 75 concurrent jobs | Argued against buying runners first |
| Dec 5 ~19:13 | Checking API live on a dedicated VM (Lean "does it compile" only, official rejects for real errors) | Global build lock -> 60-150 files/h until fast path 22:13; warm load test ~1,205 files/h, cold 294 |
| Dec 5 21:04-21:07 | Decisions: no slow lane (2 tries in 2 claims, 30-min cap); ordered dispatch = server-side queue, shallow window | |
| Dec 5 20:38-21:14 | PRs #200056 (shared open-batch map), #200340 (lanes in own concurrency groups) | Est. 1.2-1.35x and 1.06-1.08x site-lane landings (from ~46/h) |
| Dec 5 ~22:00 | GitHub refuses every PR create from the fork | Workaround: REST create or the maintainer opens from compare links |
| Dec 5 22:02 | Maintainer: ~94% of site rejections are rule rejections (already on main / filed before prereq / already proved), ~3% Lean; merger pushes ~12 s each | Led to dedupe + fair-share threads |
| Dec 6 01:46 | Ordered dispatch queue live on the server (try 1800 s, max 120 queued) | Stress: ~2,700 files/h saturated, ~1,200/h unloaded, p50 5 s |
| Dec 6 14:22 | Merged #200056, #200340, #202381 (per-file timing), #202396 (second try) | |
| Dec 6 16:23 | Dedupe stack live (main-path index, filed-early hold, on-main purge) | Est. 1.05-1.15x, mostly a shorter queue (~9.5k dead receipts) |
| Dec 6 17:15 | Found OUR bugs: map never saved (cache guards), `cpu=0.01` timing (bwrap reaping), purge always stale (freshness) | Fixed #214364, #215018, #215109 (merged ~21:10) |
| Dec 6 16:33-22:04 | Machine consolidation: ~$150/day, ~$40/day idle; 3 dead VMs + 1 idle VM deleted | ~$10/day saved; rule: one shared spot dev VM |
| Dec 6 19:34-23:48 | Landing stall: batch-pr runs cancelled while pending; a shard failed after 4h55m | #217929 (batch deadline, 30-min alone budget) merged 23:48 |
| Dec 6 23:10 | Landing-rate method + dashboard from main's commits | Nov 29-Dec 6 avg 373/h (merger ~270) |
| Dec 7 01:56 | "No verdict (exit 124)" root-caused: OOM in the 6G scope + new `timeout` exit code | #219145 (OOM verdict, 13G alone) merged 08:48 |
| Dec 7 08:03 | #219669 (CI split: 30-min timeout) and #202397 (fair share + waste rate) merged | 1.0x each (correctness/fairness) |
| Dec 7 08:05 | Re-measure: 447/h in 8 h after #217929 vs 380 before; jump at 04:40 from a merger update by LtS (confounder) | |
| Dec 7 16:24 | #209588 ordered dispatch merged; land mode on hosted lanes | Switch time = first new lane run (~17:03), not merge time |
| Dec 7 17:42 | Cron never fires (GitHub thins schedules) | #225353 workflow_run trigger |
| Dec 7 18:20-19:08 | Search secondary rate limit: 8,067 open `[batch]` PRs, ~80 search calls per list per job -> claims exit 4 | `[batch]` 0 after 15:36, `[site]` 24 files in 4 h |
| Dec 7 19:55 | Maintainer cancels the loop to cut searches; lanes recover a little | |
| Dec 7 21:05 | Shared open-batch list PR #224814 | Stall fix, est. back to ~170 lane files/h |
| Dec 7 23:18 | Correction: LtS has ~20 hosted runners; 6 hosted lanes would starve CI -> keep 2 lanes + rented split | Earlier "pause the split" advice withdrawn |
| Dec 8 01:47-06:35 | PR sync stuck on #224814; carried as #226512 | Merged 14:08; first shared list 14:36 (7,974 batches) |
| Dec 8 05-11 | Merges/h 260 -> 11-93: GitHub created no check-proof run for 82/85 fork PRs; merger idle (starved) | Remote batch-check built; split PR startup failures |
| Dec 8 15:00 | Split (#227210) merged; deploy dispatched by hand after a startup failure | Split rolled back 19:08 (environment policy), re-enabled after empty-claim fix |
| Dec 8 15:12 | **Project lead: wrong assumptions cost days; bottleneck was GitHub limits/CI, not checking. Evidence first.** No prod-quota benchmarks; lightweight prod timing logs instead | Server resize proposed and rejected (16:20): server not binding |
| Dec 8 16:21-16:31 | ROI rule (working now beats 2x in 6 h); agents post only in a #dev forum; verify maintainers' AI claims against data | |
| Dec 8 22:10 | OIDC JWKS race: ~28k 401s/85 min, empty claims | Fixed same night |
| Dec 9 07:39 | `BATCH_REMOTE=1` (remote batch-check) | Merger went idle -> saturated; later found 93.5% of server time wasted; off 18:17 |
| Dec 9 07:32-14:04 | Push contention: lane pushes refused; merger DEFER storms while main moved every 11-183 s | retip, merger-yield, wave grouping 600/300, gap caps per wave, starved gap |
| Dec 9 13:11 | merger-order-deadline + batch-describe-window landed | Merger verdicts/10 min 15-31 -> 110-124 |
| Dec 9 15:53 | Bottleneck page: "merger ~260/h, fix -> ~1,000/h" | **Wrong** (short window); corrected 18:12 to ~165/h, cause = push collisions + 280 s lockout |
| Dec 9 18:38-19:12 | batch-plan-first; merger-push-retry + retry-backoff carried | Merges 20Z 340/h (vs 154-174), 0 DEFER |
| Dec 9 21:32 | Rule: lead and an independent model analyse blind, then reconcile, before building | |
| Dec 10 | Round 2: merger balanced (~310/h in = out); `[batch]` 210 files/h in vs 46 out; site 29/h, queue +128/h; claims 80-99% deferred by filing order; server idle 64% | Merged PRs/h 04-13Z avg 320 (vs 208 same window Dec 9) |

## What each Dec 5-7 PR bought (honest scorecard)
- The cumulative estimate posted Dec 5-6 was 1.4-1.8x site-lane landings (~65-83/h from ~46/h), plus ~3-4x for the
  whole stack in land mode. **It was never observed as such.**
- Site landings did rise: 142/h over Dec 7 02-13Z, ~100-120/h after 22Z Dec 6. Then the search-limit stall (Dec 7)
  and lost CI events (Dec 8) dominated.
- Measurement PRs (#202381, #215018) were worth it: they exposed exit 124 = OOM, and the map never saving.
- Fair share (#202397) and filing order in the merger (#224748) change who is served, not how many (~1.0x).

## Lessons (imperative)
1. **Measure the binding stage before building.** Use at least 1-2 full hours of main first-parent counts plus logs.
   Short windows produced two wrong headline numbers (Dec 9 "430-500/h" and "~4x").
2. **Check GitHub first.** Search 403s, gitmon refusals, missing check-proof runs, startup failures, cancelled
   pending runs, thinned cron. On Dec 7-9 each one stalled a lane while the checking server sat idle.
3. **Verify your own fix landed and works in prod.** Check that the map was actually saved, the purge actually
   purged, and the timing numbers are non-zero. Three of our Dec 5 PRs did nothing until a follow-up.
4. **Count from the first run that uses the change.** Running jobs keep old scripts/vars. Also note confounders, such
   as other teams' merger updates landing in the same window.
5. **Don't add GitHub calls per job.** Share one list or mirror, and prefer tree:0/depth-1 git or GraphQL bulk reads.
6. **Treat `main` as a single writer.** Every new lander must yield to the merger's paced group pushes, retry a
   refused push at once (no lockout), and keep the gap per wave.
7. **Don't ask for capacity (server resize, runners) unless timing shows that stage binding.**
8. **Ship small, reversible, measured steps.** Each PR states its expected speed-up alone and cumulative, has an off
   switch, and gets a before/after window. Two independent reviewers had to approve (LGTM) before posting.
9. **Verify maintainers' and reviewers' claims against data before acting.** That includes the claims of AI models
   on both sides. Correct yourself publicly and fast when the data disagrees.
10. **Before switching off a dependency, list every switch that depends on it.**

## Open questions left at Dec 10
- Why merger groups held ~19 PRs with 54 slots (Dec 11: dispatcher freezes in refresh behind `base.lock`).
- Whether the claim hold reduces re-claiming of blocked receipts (claims still 80-99% deferred on Dec 10).
- How fast stale `[batch]` PRs that block site files can drain (8.9k open, ~5 merged/h).
- Whether the 150 s push gap is needed at all (mergeability recompute; never measured).

## Sources
Threads: "Profile lefttosolve.com infrastructure" (Dec 5-10 part), "Host a checking API for lefttosolve.com",
"Design ordered dispatch to the checking server", "Add fair-share claiming and waste-rate penalty", "Reject duplicate
submissions at submit time", "Retry straggler proofs in a later batch", "Build the shared open-batch map", "Unblock
lane landings stuck on GitHub search limits", "Make queue skipping impossible on Left to Solve", "Cut #209588 CI time
below 11 minutes", "Add lightweight prod timing logs to Left to Solve", "Build the leanfast shadow PR for Guillaume",
"Show where the landing bottleneck is", "Cut idle compute by merging machines". Project files: `infra-profile/`,
`dedupe/DEDUPE-NUMBERS.md`, `bottleneck-2/`, `unblock-queues/`, `shared-open-list/`.
