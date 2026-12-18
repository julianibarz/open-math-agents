# Throughput history, Dec 8-18, 2026 (merger and lanes)

Summary. Proofs merged per hour on main, with the event behind each change. The peak was ~690-710 proofs/h on
Dec 11 23Z and Dec 12 10Z. From Dec 12 13Z it fell to ~100-250/h and mostly stayed there through Dec 18. The causes
were GitHub throttling of git reads, a blocked batch loop, a bad pooling change, the site lanes left dead, and five of
our own regressions. Use it to calibrate "is this hour normal?" and to see which fixes moved the number.

Metric: **proofs/h = single-PR merges + files in `[batch] N files` + files in `[site] N files` commits on main's
first-parent chain** (from Dec 11 15:36Z on). Before that, rows say "merges" (PR merges, mostly singles). Singles
exclude `[batch]`, `[site]` and `Merge pull request #N from <branch>` code merges. Times are UTC. "s/b/site" = singles /
[batch] files / [site] files. Hourly values come from several recounts and can differ by ~10%.

## Timeline
| Date / time (UTC) | proofs/h (or as noted) | Event / cause |
|---|---|---|
| Dec 8 05-11Z | merges 11-93/h (from ~260/h) | GitHub stopped creating check-proof runs (82/85 new PRs had none); merger idle, queue 0, busy 3-5/48 |
| Dec 8 15Z | 128 merges/h vs 336 PRs opened/h | 48.3k open PRs; batch-check cycles 1-1.4 h are the only verdict path |
| Dec 8 20-22Z | 75 / 82 / 91 merges | before batch-check remote merged (~22:56Z, still switched off) |
| Dec 8 23Z-Dec 9 02Z | 212 / 142 / 163 / 226 merges | rise NOT from remote mode (it was off) |
| Dec 9 03-05Z | 318-411 merges/h | baseline before `BATCH_REMOTE=1` |
| Dec 9 07:39Z | - | `BATCH_REMOTE=1`; merger stall 07:54-08:21Z (separate) |
| Dec 9 08-11Z | 64 / 100 / 58 / 132 merges | merger queue 0 -> 1,784; verdicts/10 min 85 -> 31; hung GitHub reads + filing-order convoy (7 gaps of 14-41 min); [site]/[batch] pushes starving the merger 08:36-09:10Z |
| Dec 9 ~13:11Z | half-hours 184, 124, 22 (drain), 132 | order-deadline + describe-window carried (083ea70f); merger self-reload |
| Dec 9 14-17Z | 380 / 324 / 303 / 216 landings/h; merger alone 155-175 | merger-yield and lane gap rules landing; 14:06-14:37Z stall when the 600 s yield expired |
| Dec 9 18:17Z | 18Z 211 merges | `BATCH_REMOTE=0` (remote checks swamped the server) |
| Dec 9 19:12Z | 19Z 72 (runner handover) | push-retry + retry-backoff/early-on-main carried |
| Dec 9 20-21Z | 20Z 340, 21Z ~450/h pace | fixes + fresh runner; 0 DEFER; queue 3,065 -> 2,662 |
| Dec 10 01-04Z | 369 / 461 / 335 / 357 merges | steady |
| Dec 10 00-14:30Z | singles ~310/h, [batch] 46 files/h, [site] 29/h | [batch] in 210 files/h, backlog +150 files/h; site queue +128/h |
| Dec 10 14-18Z | merges 272 / 263 / 219 / 260 / 292 | steady; [batch] 0-64 files/h |
| Dec 10 22Z-Dec 11 03Z | 534 / 483 / 353 / 417 / 301 / 221 (merger + files) | 03Z: handover stall 03:41-04:07Z (~50 PRs dropped unmerged) |
| Dec 10 04Z-Dec 11 04Z | avg 369/h (merger 296, [batch] 41, [site] 32) | Neon blind pass baseline |
| Dec 11 07:59Z | 08Z ~403 (merger 335), 09Z ~523 (merger 475) | site-unblock + census-wait carried; merger restart 08:44Z |
| Dec 11 10Z | 490 (337 s / 118 b / 35 site) | 10:10-10:39Z merger hang on one PR (#231521, unbounded lazy fetch) |
| Dec 11 11-12Z | 367, 244 | stall + Supabase OOM restarts; [batch] loop stuck on pre-carry env |
| Dec 11 13Z | 680 (391 / 226 / 63) | loop restarted: [batch] backlog drains |
| Dec 11 14Z | 544 | refresh-nonblock carried 14:23Z |
| Dec 11 15:03-15:50Z | 15Z 71 (to 15:17) | slot-refresh disk deadlock, busy 0/53; redispatch 15:50Z, warm-refresh 16:16Z |
| Dec 11 16Z | 487 (16:30-16:57 = ~715/h pace) | queue drain after the fix |
| Dec 11 17:00-17:13Z | 614 vs 576/h | push gap 120 trial, rolled back on gitmon |
| Dec 11 17Z / 18Z | 301 / 452 | gitmon refusals at 180 s too; [batch] 2 h blackout 16:34-18:34Z |
| Dec 11 19-20Z | ~345 / 215 | main-mirror (18:42Z) filled the disk; 19:55-20:15Z no merges; reverted 20:27Z |
| Dec 11 21-23Z | 21Z 524 (21:23-21:44 ~511 pace), 22Z 339, 23Z **689** | after revert; slots-56 on 22:18Z, rolled back 22:48Z (gitmon at 52 slots) |
| Dec 12 00-03Z | 537 / 427 / ~388 / 388 | 00:13Z dip (170 s group fetch -> ALONE -> cooldowns); 01:35Z takeover; disk drain fixed with refresh 1800 |
| Dec 12 04-06Z | 384 / 452 / 483 (06Z singles 403) | alone-requeue + slot-clean 05:03Z; early-min-group 07:19Z |
| Dec 12 07:30-08:30Z | 501 (singles 396) | early-min-group kept (marginal) |
| Dec 12 09Z | 529 (413 / 24 / 92) | site-land-open 09:27Z |
| Dec 12 10Z | **712** (620 / 56 / 36) | best hour; [site] 98 files/h 09:30-10:30Z; 4 lanes GO 10:45Z |
| Dec 12 11-12Z | 490 / 593 (12Z [site] 133) | 4 site lanes ~145 files/h from 12:00Z |
| Dec 12 13-14Z | 390 / 374 | **drop A: singles ~400 -> ~230/h from 13:30Z, pushes ~75% smaller; trigger never proven** (not use-small, not the 90 s kill) |
| Dec 12 15-17Z | 237 / 181 / 274 | batch-land-open carry 15:04Z -> loop restart, [batch]/[site] 0 at 15-16Z; 16:30 half-hour 30 singles; 17:40Z 37-review DEFER wave |
| Dec 12 19:30Z -> Dec 13 ~17Z | singles ~140-355/h (mostly ~200); [batch]/[site] ~0 | **drop B: ghost queued batch-pr run blocked the loop restart (~1,800 proofs lost)**; use-small off 21:13Z and push150/post-order 21:32Z changed nothing |
| Dec 13 14-15Z | singles 47 / 33 | **drop C: GitHub 429s on the merger's own git reads** + 41.5-min handover stall 13:46-14:28Z |
| Dec 13 22-23Z | 128 / 175 | wave 1 carried 21:27Z: no gain |
| Dec 14 01-07Z | 209 / 87 / 146 / 171 / 325 / 125 / 168 | throttled; queue 7.1k -> 7.8k |
| Dec 14 08Z | 470 (456 = [batch] burst) | |
| Dec 14 09-14Z | 104 / 167 / 70 / 116 / 93 / 126 | singles ~80/h; 11:46Z pooled checked additions (`merger-group-fetch use 16`) |
| Dec 14 16-23Z | 26 / 134 / 103 / 55 / 63 / 104 / 124 / 127 | **drop D: whole groups "publication not confirmed"** (33-review DEFER 18:03Z) |
| Dec 15 00-06Z | 140 / 176 / 156 / 185 / 177 / 134 / 147 | throttled plateau |
| Dec 15 07-15Z | 46 / 125 / 102 / 58 / 29 / 118 / 220 / 166 / 75 | 50 publication failures 15:20-15:44Z |
| Dec 15 16:02Z | - | lts-check-1 stopped; remote vars off 16:28Z; SITE_LANE_SPLIT left on -> **site lanes dead from 20:26Z** |
| Dec 15 16:09-16:50Z | singles ~245/h vs ~120 before | group-fetch off trial; off for good 17:42Z (~175 singles/h) |
| Dec 15 18:47-19:48Z | ~96 singles + 52 [batch] | wave 2a carried; loss traced to GitHub reads (96/106 head fetches failed), not 2a |
| Dec 16 07Z / 08Z | 189 / 87 | w2b-cooldown 08:03Z: pauses ~92% of the time -> off 09:20Z |
| Dec 16 09-13Z | 100 / 89 / 146 / 62 / 153 | lintmiss_localfail 61/138 reviews |
| Dec 16 14Z | 101 (singles 96 vs 59) | lint-keep 14:01Z: singles +63%; refusals return 14:45Z |
| Dec 16 15:00-15:46Z | ~26/h | 82/94 runs failed; head check `unread` kills finished reviews; back-off cap 6 |
| Dec 16 17:00-17:58Z | 68 (54 singles) | before api-refs |
| Dec 16 17:58-20:41Z | ~31/h (25 / 51 / 7 over 2.7 h) | **our 60 s head-fetch bound** (in 3b9b762e); reverted df2c0894 |
| Dec 16 20:41-22:41Z | 60, then 98 | recovered after the revert |
| Dec 16 22Z-Dec 17 03Z | 81 / 85 / 48 / 28 / 99 / ~61 | leader group fetch 100-335 s, 25-90% unbuilt requests |
| Dec 17 08-10Z | 31 / 59 / 51 (singles 07Z 48 -> 08Z 6) | slot-batch 15 s cut; groups publish 7/60 |
| Dec 17 11Z / 12Z | 85 / 136 | slot-batch fix 11:20Z: singles 33 -> 98/h; fastpack 13:31Z |
| Dec 17 13-14Z | 68 / 77 (singles 121 -> 39/h 13:35-14:35) | batch-pr loop start 13:28Z: 8 clones + listings -> GitHub refusals |
| Dec 17 15Z | ~112-154 (two counts) | recovered; new refusal wave ~15:43Z |
| Dec 17 16:18Z | 16-19Z ~87 / 88 / 96 / ~78+ | `SITE_LANE_SPLIT=0`: lanes back on stock Lean; project owner stops per-PR merger patching |
| Dec 17 22Z | 252 (191 / 60 / 1) | |
| Dec 17 23Z / Dec 18 00Z | 33 / ~143 (to 00:46) | merger dip; then recovery |
| Dec 18 01Z | 276 (275 singles) | best singles hour in days; lanes flipped to hz1 01:18Z, paused 01:50Z (sync lag) |
| Dec 18 02-07Z | 130 / 153 / - / 175 / 209 / ~93 (to 07:12) | lanes back on hz1 06:19Z (runs restart ~07:04Z) |
| Dec 18 07:54-08:32Z | 0 | merger down: cancelled during the publisher cut-over; new DB URL had a wrong password |
| Dec 18 10-14Z | 40 (from 10:23) / 44 / 26 / 2 / 5 | sole publisher `use` 08:33Z (rolled back 08:54Z, retried 10:07Z), publisher-lanes/site-gate 10:42Z; `LEANFAST_URL` fixed 09:13Z; site gate claiming from 14:14Z, little landed |

## Which fixes moved the number (measured, 1 h windows unless noted)
- Big and clear: order-deadline (stalls gone, Dec 9); push-retry + early-on-main (154-174 -> ~340-450 merges/h, with a
  fresh runner); warm-refresh (deadlock -> ~715/h drain); site-land-open ([site] 38 -> 98); 4 lanes (-> ~145);
  group-fetch off (~120 -> ~245 singles); slot-batch 60 s (33 -> 98 singles); lint-keep (59 -> 96 singles).
- Small, or not separable from noise: early-min-group, alone-requeue, slot-clean (mostly disk safety), wave 1,
  wave 2a, mergeticks (measurement only), fastpack/localmain (hidden by GitHub refusals).
- Wrong target: use-small off, push kill 90 -> 150 (Dec 12 drop A unexplained).
- Regressions: main-mirror (disk), slots 56 (gitmon), BATCH_REMOTE Dec 9 (server swamped), git-backoff pause (Dec 16),
  60 s head-fetch bound (Dec 16), SITE_LANE_SPLIT left on (Dec 15-17), and the maintainer's pooled additions (Dec 14-15).

## Lessons from the timeline
1. A good hour isn't a trend: 1.5-hour windows with a [batch] burst inflated claims twice (Dec 9 "4x"). Compare full
   hours, and split by singles/[batch]/[site].
2. Most big drops came from changes or outages outside the code being tuned: a ghost run, GitHub check-run creation,
   GitHub throttling caused by the loop's clones, and a stopped server. Check these first, before blaming the last carry.
3. Add an alarm when proofs/h stays under ~200 for 2 h. Nothing alerted during drops A-D.

## Sources
Landing thread "Get site lanes landing on leanfast" (throughput tables Dec 8-18); bottleneck-4..12 analyses and
MEASURE files; `lts-merger-dec14/DM-guillaume-postmortem.txt` (drops A-D); memory notes lts-bottleneck-dec10,
lts-merger-dec11-pm, lts-merger-dec12, lts-round7-dec12, lts-round9-dec13/14, lts-dec16/17-pm/18*. Dec 14-15 hourly
totals are sums of the s/b/site numbers in those notes. The Dec 17 15Z value differs between two recounts (154 vs 112).
