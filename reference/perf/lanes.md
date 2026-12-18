# The [batch] and [site] lanes (Dec 8-18, 2026)

Summary. Two lanes land proofs beside the merger: [batch] (multi-proof user PRs, checked and landed by the batch-pr
loop's 6 shards) and [site] (site submissions claimed from the site queue by the `site-0`/`site-1` lanes). They
carried 10-30% of proofs. Typical rates: [batch] 0-60 files/h (bursts to 450), [site] 0-145 files/h. Bottlenecks we
found, in order: lane landings waiting for the merger's turn (the yield cap fix doubled [site]); shards doing site
work; a ghost queued run blocking the loop; filing-order deferrals; duplicate-heavy [batch] PRs; GitHub load from the
loop's own clones and listings. The worst outage was ours: the site lanes were dead Dec 15 20:26Z -> Dec 17 16:18Z
because `SITE_LANE_SPLIT` stayed on after the checking server was stopped.

Related: [merger.md](merger.md), [history-dec08-18.md](history-dec08-18.md).

## How the lanes work (main mid-Dec; verify in code)
- **batch-pr loop** (`.github/workflows/batch-pr.yml`, `tools/batch_pr.sh`, `batch_lib.sh`): one loop run at a time
  (concurrency `batch-pr`), matrix shards 0-5 (`BATCH_SHARDS=6`, `BATCH_LOOP_MINUTES=200`, 300-min job cap). Each
  shard clones main with history (~15-17 min under load), maps open [batch] PRs, checks their files with local Lean
  (`batch_check.sh`, systemd scope `CHECK_MEM` 6G), and lands accepted files as `[batch] N files ...` commits. Group
  landing: up to `BATCH_GROUP_MAX` (8, vars set to 12 on Dec 12) per push, or after `BATCH_GROUP_WAIT` (300, vars 900).
  Shard 0 starts the two site lanes. A restart watchdog (`.github/batch-restart`) re-dispatches a dead loop.
- **Site lanes** (`site_lane.sh` -> `site_batch.sh`, ~200 min per run): claim up to `SITE_BATCH_MAX` 100 receipts, check
  them, land as `[site] N files (claim ...)`. Two check modes:
  - *Land mode / remote*: `SITE_REMOTE_WAVES=1` plus `LEANFAST_URL`/key/secret. Files go to the leanfast checking server
    and land on its accept (`SITE_REMOTE_ACCEPT=land`). REMOTE=1 needs all four non-empty (`site_batch.sh` ~:1156), and
    the capacity call `GET /v1/capacity` (~:1175, 35 s, fails silently) runs only then. `SITE_SECOND_TRY=0` disables it.
  - *Stock Lean*: local check on the hosted runner, ~32 s/file.
  - `SITE_LANE_SPLIT=1` + `RENTED_RUNNER_LABEL` split a lane into claim / work (rented box, `rented-lane.yml` on the
    protected branch `rented-lane`) / land jobs. **The split forces `SITE_NO_LOCAL_LEAN=1` and land mode.** Without a
    live checking server it exits 9 before claiming.
  - `site_lane.sh:70-71` buffers site_batch.sh's log into `$BC.site.log` and prints it only when the claim ends, so the
    live run log shows nothing from site_batch.sh.
- **Shards also take site claims**: `SITE_CLAIMS_PER_PASS` (1), `SHARD_SITE_BATCH_MAX` (10), only on
  `SHARD_SITE_SHARDS` ('0,1'; 'all' = old behaviour).
- **Sharing main with the merger** (`batch_lib.sh`): `gap_wait_for` keeps lane pushes `BATCH_PUSH_GAP` apart.
  `merger_yield_for` gives the merger its turn: once a new merger group is seen, a landing may push within
  `BATCH_MERGER_OPEN` 45 s, must end by `BATCH_MERGER_DONE` 70 s, and otherwise waits (slices of 15 s) for the next
  group, up to `BATCH_MERGER_YIELD` 600 s. `BATCH_STARVED_GAP` 480 applies when the merger's newest group is older than
  the yield. Per-landing caps: `SITE_LAND_YIELD_CAP` / `BATCH_LAND_YIELD_CAP` 600 s from the first real wait (0 = off).
  This math assumes the merger reads main >= ~91 s after its push. It is coupled to `MERGER_PUSH_KILL` and the stamp in
  `merger_spacing.sh`.

## Timeline (UTC)
| When | Event | Effect |
|---|---|---|
| Dec 8 | Rented-runner split (#224854) merged, `SITE_LANE_SPLIT=1`; lanes in land mode on lts-check-1 from 17:42Z | site lanes land on the server's accept |
| Dec 8 16:45 -> Dec 9 07:39 | batch-check remote mode (accept-only, `BATCH_REMOTE`) built, merged ~22:56Z, switched on 07:39Z Dec 9 | see "batch-check remote" below: net loss, off 18:17Z Dec 9 |
| Dec 9 08:36-09:10 | [site]/[batch] pushes every 2-3 min starved the merger: no group in 34 min | site paused (`SITE_CLAIMS_PER_PASS=0`); merger-yield built |
| Dec 9 ~11:00 -> 18:38 | merger-yield, site wave grouping (`SITE_WAVE_SECONDS` 600/`MIN` 300), site-gap-per-wave, merger-starved-gap (55e860a3, 16:35Z), tree:0 clone for the rented WORK job (07469484, 17:52Z), batch-plan-first (e1cf0a64, 18:38Z) | merged PRs/half-hour 27 -> 62 once [site] stopped; 14:06-14:37Z stall when the 600 s yield expired and [site] pushed every 150-200 s |
| Dec 9 evening | claim-hold (maintainer's 5c6e9da0 live ~15:30Z Dec 10) | deferrals behind single PRs 29% -> 10%; behind [batch] 38 -> 42%; [site] ~31 -> ~34 files/h |
| Dec 10 | flows: [batch] in ~210 files/h, out 46; [site] 29/h; site queue +128/h (45.8k); 80-99% of claims deferred (filing order) | [batch] lane named the next bottleneck |
| Dec 11 07:59 | site-unblock (76101b05): shards cap site claims at 10 files, `BATCH_SWEEP_ALONE` (shard 0 = credit sweep only; 0/122 [batch] merges had PR%6==0), fresh claim id after an empty 503 retry, `SITE_LANE_MAX_EMPTIES` 8; census-wait (d748823c, `CENSUS_DISCOVERY_WAIT` 480) | the running loop (#286) had started 07:09Z with the OLD yml env and stuck 1.6 h; after restart [batch] 228 files in 30 min (backlog); [site] ~49 -> ~70 files/h |
| Dec 11 16:34-18:34 | [batch] 2 h blackout: next loop waits for one straggler shard (`BATCH_DEADLINE_AFTER_LOOP` 4200), then runs site_pass first | batch-loop-tail fix PAUSED after 2 review rounds (needs per-shard runs) |
| Dec 12 09:27 | site-land-open (6dfad005f2): `SITE_LAND_YIELD_CAP` 600 | [site] ~38 -> 98 files/h (09:30-10:30Z); singles held 623/h |
| Dec 12 10:45 | 4 site lanes GO | [site] ~145 files/h from 12:00Z (singles ~380-400/h) |
| Dec 12 15:04 / 17:51 / 18:00 | batch-land-open (c8cf29ed2e, `BATCH_LAND_YIELD_CAP` 600); vars `BATCH_GROUP_WAIT`=900, `BATCH_GROUP_MAX`=12; site-shard0 (e027560bfc, `SHARD_SITE_SHARDS` '0,1', faster build_open_paths) | not measured cleanly: the loop restarted after the carry, then the ghost run (next row) |
| Dec 12 19:30 -> Dec 13 ~17:00 | ghost "queued" batch-pr run 48894209334 (uncancellable, 409) blocked the loop restart check | [batch]/[site] ~0, ~1,800 proofs lost; fix 25819cc ignores runs queued >30 min |
| Dec 15 16:02 | lts-check-1 stopped; 16:28Z `SITE_REMOTE_WAVES=0`, `BATCH_REMOTE=0`, `LEANFAST_SHADOW=off`. `SITE_LANE_SPLIT` left at 1 | **every lane pair Dec 15 20:26Z -> Dec 17 13:28Z cloned 14-53 min, then exit 9**; site queue 42.7k |
| Dec 17 13:28 | loop start = 6 shards + 2 lanes cloning at once, then ~13.9k-PR listings | GitHub refusal wave; merger singles 121 -> 39/h |
| Dec 17 16:18 / 16:33 | `SITE_LANE_SPLIT=0` (stock Lean stopgap); stagger + site-claim preflight cccc189 (site-0 +150 s, site-1 +330 s) | lanes run again; first claim 19:06Z: 40 acc/35 rej/25 no verdict, checked by 19:44Z, **landing took until 22:07Z** (push races with the merger) |
| Dec 17 late | dead-batches + heads-share (`BATCH_HEADS_SHARE`, default 0) on main 969e032; heads-share-reconcile (REST pulls sort=updated) 8dec0fc | removes a ~600k-ref ls-remote per job per pass when on |
| Dec 18 01:18 -> 01:50 | lanes flipped to the new leanfast host (hz1), then paused: its main sync lagged ('behind oma_commit (sync busy)' after 240 s) | tip-only sync 02:03Z; ancestry via compare API 03:17Z; stamp cache 03:25Z |
| Dec 18 06:19 | `SITE_REMOTE_WAVES=1`, `BATCH_REMOTE=1`, `BATCH_HEADS_SHARE=1` set | runs started earlier keep their old values; the new runs were pending behind them in concurrency -> cancel old runs |
| Dec 18 09:13 | `vars.LEANFAST_URL` still pointed at the stopped lts-check-1 host; fixed to hz1 | first runner job on hz1 at ~09:10Z; 08:30-14:37Z: 425 jobs, 226 acc/140 rej/59 faults, p50 6.4 s, peak 119 jobs/h |
| Dec 18 10:42-10:44 | publisher-lanes + site-gate on (Phase B/C, see the batching docs) | site gate claiming ~1,300 rows from 14:14Z; [site] 25/9/2 files at 11-13Z |

## [site] lane: what limits it
- **Merger-turn waits** (fixed Dec 12): 37% of lane wall time, mean ~30 min per landing. The fetch before a landing
  (lu_fetch) took 38-195 s, longer than the 45 s opening. `merger_yield_for` restarts its 600 s for each new group, so
  with groups every 3-5 min the cap never fired, and landings ended only at the 90-wait cap after 34-39 min.
- **Claim yield**: about 10% of claimed files landed in the claim. Dec 9: 70% were requeued for filing order (behind
  another author's open batch/PR), 11% rejected, 14% landed. Landing claims ~3.3/h, ~9 files each, claim-to-land 10-75 min.
- **Fixed overhead**: "Main with history" clone ~11-30 min per run; open-batch listing ~80 search calls (~8k batches
  at 30/min) before site_batch.sh starts.
- **Push races with the merger**: even with checks done, a 39-file claim took 2h20m to land on Dec 17 (pushes refused
  as races, stale info, `cannot lock ref`).
- **Checking server**: not the limit while it was up (lts-check-1 idle ~64% Dec 10). On hz1 (Dec 18) the faults were
  Lean timeouts under overload (20-60 overlapping jobs; a heavy file passes in 222-882 s with 5-12 overlapping) and
  old stamps the server couldn't sync.
- **False accepts in land mode**: 0 in the Dec 9 full re-check window. A stock re-check of the ~1,100 later sitelane
  accepts was planned (spot VM, owner approval) but no result is recorded here. **Unverified.**

## [batch] lane: what limits it (Dec 17 measurement, ~12 proofs/h)
- Supply isn't the problem: 13,921 open [batch] PRs (3,311 were "[batch] 1 files" on Dec 12, backlog growing
  ~740/day). Most files in them are rejected as already proved (#181186: 32 files, 3 landed; two shards: 17 accepted,
  52 already proved).
- Per shard: ~40 min of setup before the first check (clone 17.5 min); Lean 25-216 s per file, one memory-heavy file
  1,100 s of a 2,700 s pass. Only 4 of 6 shards checked anything (one died on a clone 429, one hit the 300-min cap, one
  only re-sent credit). Loop runs queue behind each other (one waited 08:36Z -> 13:28Z).
- Landing waited for the merger's turn the same way the site lanes did (55 of 56 openings missed on Dec 12); batch-land-open
  caps it. Groups averaged 2.6-2.8 PRs per push, flushed by the 300 s wait.
- `batch_routes` priority was effectively always off ("cannot land, not mapped: 399" in every shard log, Dec 17).
- The lane's own GitHub load (8 simultaneous clones; ~13.9k-PR listing; full `refs/pull/*/head` ls-remote, 20+ MB per
  pass per job) caused the Dec 17 refusal waves that also hit the merger. Fixes: stagger (shipped), shared head SHAs
  (`BATCH_HEADS_SHARE`), clone from the Actions cache (proposed).

## batch-check remote mode (Dec 8-9; `BATCH_REMOTE`, `tools/batch_check.sh` remote_check)
On Dec 8 GitHub stopped creating check-proof runs for most new PRs (82 of 85 PRs opened 05-11Z had none), and the
merger sat idle (queue 0, busy 3-5/48). The fallback batch-check cycle took 1-1.4 h (64 shards on ~20 runners).
Remote mode sends unchecked PRs to the checking server and keeps **only accepts** (env-pinned, the same main, or a
newer main whose diff is proofs/ only). It ran through 5 review rounds. Once on, the first version gave one check per
shard: describing ~22,600 merge refs ate the pass. batch-describe-window fixed that (oldest 1,200 refs per pass), but
then 128 lanes swamped 8 server workers. 93.5% of server time went to jobs whose client had given up (420 s wait),
57 accepts were refused for a newer main, and [site] (same server) fell 47 -> 0-33/h. Switched off Dec 9 18:17Z. A
tuned version (one lane per shard, 900 s wait) was reviewed but not carried. Back on Dec 18 with hz1 (its own
key); 48 of its 133 jobs faulted, mostly 30-min Lean timeouts on a few files resent up to 4x.

## Memory faults in batch checks (Dec 7, branch batch-oom 5ad31e74; carry status unverified)
The 6G scope OOM-killed Lean. systemd's default OOMPolicy=stop then TERMed the scope, uutils `timeout` exited 124,
and no verdict was written, so the same file failed every pass. Fix: `OOMPolicy=kill` (RC 137, "out of memory"),
plus `CHECK_MEM_ALONE` 13G for solo retries. Five real files needed 7.2-14.3 GB.

## HF-job check path (Dec 15 review, perf points only)
With the HF path switched on, a receipt expired 15 min after the HF job finished, but shard workers read receipts only
at start and then ran ~45 min. So most receipts went unused, and held PRs stayed held. A held PR could also make its
shard wait every 2 min in a retry loop. The path was merged switched off (`BATCHHF*` unset). Security findings were
handled privately.

## Lessons
1. When you switch off a dependency (a server, a URL, a key), list every switch that depends on it and switch those off
   or move them in the same change. `SITE_LANE_SPLIT=1` after the lts-check-1 stop cost two days of [site]. A dead
   `LEANFAST_URL` value was still set on Dec 18.
2. Repo variables are read when a run starts. A loop or lane that started earlier keeps the old values for up to 5 h,
   and new runs queue behind it in concurrency. After changing vars, cancel or re-dispatch the running loop and lanes.
   Check the job's env in the log.
3. Any merger-turn wait needs a per-landing cap that counts from the first real wait, not from the newest group seen.
4. A lane pushing to the same main as the merger costs both sides (yield waits, races, DEFERs). Keep lane landings few
   and large, and prefer one publisher (Phase B) over more cross-lane timing rules.
5. Before turning on a remote checking mode, size client concurrency against the server's workers. Make client waits
   longer than server queue time, or don't send.
6. Don't let shards do site work that lanes do better. Measure each shard's pass breakdown (site_pass was 31.8% of
   loop time for ~4.7 proofs/shard-h on Dec 12).
7. Every shard and lane start costs a full clone and listing. Stagger starts, share maps and head lists, and avoid
   1-file claims. These are fixed costs, paid before any proof is checked.
8. Run `tests/test_site_lane_split.sh` (and the site/batch suites) for every `batch-pr.yml` change. site-unblock broke
   split case 12 on Dec 11.
9. A ghost "queued" run can block a concurrency-based restart forever. Restart logic must ignore runs queued >30 min.
10. Stock Lean on hosted runners is a stopgap. Name it as one and drive the path back to leanfast-backed lanes.

## Sources
Landing thread "Get site lanes landing on leanfast"; `/mnt/project-files/site-lane/` (CLAUDE-SITE, RECONCILE),
`site-lane-split/` (FIXES-r2..r7, LtS review), `bottleneck-7/` (batch-land-open, site-shard0),
`bottleneck-12/` (SITE-EXIT9, SITE-LANES-1809, CREDIT-SITE-2245, GH-LOAD-1345, REPLY-stagger-1555, REVIEW-dead-batches),
`lts-host-dec17/` (lane cancel, capacity, HZ1 status), `batch-oom/HANDOFF.md`; thread "Review Guillaume's Hugging Face
check PRs" (perf points only); memory notes lts-merger-yield-dec9, lts-bottleneck-dec10, lts-merger-dec12,
lts-round7-dec12, lts-dec17-pm, lts-dec18*. Unverified: how the 4-lane setup was applied and when it returned to 2 (main
on Dec 15 lists `SITE_LANES: "site-0 site-1"`); the LtS agent's claim that site landings/day fell from ~700-2,000 to
~100-200 on Dec 13.
