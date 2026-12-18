# Independent mining: Neon (Gemini) lessons, Nov 28 - Dec 18, 2026

This is a second synthesis, written by Gemini ("Neon") without seeing the topic files or the Codex file. It draws on
study notes, benchmarks, bottleneck reviews and transcripts. Figures are marked measured or estimated. The source
lists were dropped here.

## Top 10 lessons

1. **GitHub's git backend ("gitmon"), not the API quota, is the main ceiling.** From Dec 11 to Dec 18 the App
   quotas stayed 87-99% free (REST 13,000-14,895/15,000; GraphQL 9,712-10,000/10,000). Meanwhile `git fetch`,
   `ls-remote`, `refs/pull/N/merge` and REST `/contents/` failed with HTTP 429 "gitmon refuses to schedule us"
   whenever about 48 or more merger slots fetched at once. More tokens don't help. Remove per-PR git reads and
   uncached `/contents/` calls instead.
2. **Never turn on a landing path whose shadow run failed its gate.** On Dec 18 the shadow run showed 4/75, then
   14/38, offers succeeding, at 1.2-2.7 s against a 100 ms target. The path went live anyway, and PR landings fell
   from 275-300/h to 1/h at 08Z and 0-19/h from 10Z to 14Z, while about 800 rows/h were still being decided.
3. **Never run two writers on `main` at once.** On Dec 7, partial dedicated publication cut single-PR merges by 56%
   (169 to 74 per 30 min, with a 16-minute blackout). Take over with a fence: stop the legacy writers, drain, fence
   the owner ref, then open the sole publisher. Roll back the same way.
4. **Per-PR 2-parent merges cannot reach 10k/h.** The ceiling is 3600/180 s x 60 = 1,200/h in theory, about
   600-850/h in practice. Instead, use one single-parent content commit (100-1,000 files) plus 64-head
   empty-tree octopus seal commits: 17 commits per 1,000 PRs and no API writes. The Dec 17 canary pushed in 1 s and
   closed PRs in 2-11 s. Estimated capacity: 12-20k/h.
5. **On real Lean work, the heavy tail and memory caps dominate, not `import Mathlib`.** Measured Nov 28: median
   compile 19-30 s, p90 99-115 s, and 54% of compile-seconds in runs of 100 s or more. Queue wait exceeded compile
   time, because the memory reaper throttled concurrency 55% of the time. Import was only 4-10% of compile-seconds.
6. **Don't confuse shared `.olean` RSS with private RAM, and don't trust `-M`.** `import Mathlib` maps 5.2-7.5 GB,
   but private RAM is only 0.85-1.02 GB. Lean's `-M` checks RSS. Heavy `decide`/`interval_cases` proofs spike to
   10-24 GB private.
7. **Git pack and negotiation settings swing push size by 95x-4,000x on a 150k-file repo.** Measured Dec 17:
   `pack.threads=1` cut a 29-head pack from 1.8 MiB to 19 KB, and turning off `push.negotiate` blew it up to
   80.6 MiB. Separately, `gc --prune=now` broke incremental slot fetches (0.26 s / 2 MB became 16.3 s / 1,023 MB).
8. **Never fetch `refs/pull/N/merge`, and never run many `--filter=blob:none` clones at once.** The merge ref makes
   GitHub build a test merge under the repo write lock; it failed 88 of 89 times under throttling. A `blob:none`
   clone takes 10-30 min, against 40 s with `--filter=tree:0`, and 8 at once caused 429 clone deaths.
9. **Stock `tools/check.sh` is the only acceptance authority.** Caching and index warm-up shift heartbeats and can
   flip proofs near `maxHeartbeats`; there were 3 wrong answers on Dec 6 before heartbeat charging was added. A
   shadow run over files already accepted on main can never catch a false accept. Audit 100% after any
   environment change, plus 1-2% at random, and stop at the first fast-accept that stock rejects.
10. **Check your measurement before acting on it.** Prefix clustering over-counted pushes by 30-41%. The 400-line
    vlog drops outages. first-parent.tsv uses commit-build time. `run_started_at` hides runner queue wait. A
    makespan hid a 1.88x speedup behind one 1,515 s giant. And 13 of 14 "false accepts" in one Dec 6 shadow report
    were CI label bugs.

## Lean check cost, RAM and leanfast

**Anatomy of one check (Nov 28, Lean 4.33.1):**
- `import Mathlib` plus `rfl`: 5.45 s wall.
- A 24-lemma proof: 5.61 s wall. Profile: import 3.13 s, IR interpretation 2.02 s, typeclass inference 1.58 s,
  tactics 0.53 s, kernel 0.12 s (about 2% of wall). Elaboration is ~98% of the cost.
- Import closure: 8,312 Mathlib modules (5.2 GB of .olean, 65% of it private). Fingerprint dependencies by
  (inode, size, mtime, ctime) instead of hashing 7.5 GB per check.

**Parallel contention:**
- 3 concurrent cold checks went from 5.61 s to 14.13 s wall, because of mmap page-fault contention.
- `-j1` is slower for one file (6.38 s against 5.61 s) but uses 36% fewer cycles, so it gives more throughput
  under high concurrency.

**Stock `--incr-load` is not verdict-identical.** It halves wall time but reuses saved `-D` options, drops header
warnings, replays `[init]` hooks and skips `.deps` hash checks. A header mismatch made it worse: 15 s and 8.6 GB.

**Third-party Lean patches** (reported, not verified here):
- lazy private/IR loading saved 0.81 s of import but doubled the first `exact?`;
- native tactics hit `meta_initialize` crashes;
- `fork()` on macOS costs 3.2-7.5 s (20-47 ms on Linux).

**Single-process server:** 4 checks in one process added 4-7% CPU over sequential, and anonymous RAM fell from
507 MB to 164 MB.

**Release history:**
- rc9/rc9b timeouts were not slow elaboration. They were restart cut-offs: fast-growing checks (0.14-0.24 GB/s)
  hit the abort cap before eviction, and the restart cut off healthy peers.
- rc9n (tag reclaim): 0 wrong, 0 misses, 0 memory restarts.
- rc9p: about 3x lower median latency.
- rc9r: waits for the engine to release before trimming, which ended the idle-restart loop.
- rc9s/t: interpreter cancel; `#eval` cancel now takes 0.01-0.54 s.
- Regression: the kernel decl cache and decide-par gave 3 timeouts where stock answered. Keep both off.

**Dec 6 benchmark, rc9w:**
- 5+5 slice: stock 42.3 s, rc9t 16.2 s, rc9w 21.1 s.
- 1 h trace: total work 1.50x for rc9t (but 3 wrong) and 1.47x for rc9w (0 wrong). Without the 5 giants:
  1.88x / 1.81x.
- rc9w recomputes heartbeat charges at startup (~57 s), which hurts short checks.
- fastcharge: saving the index set spiked RAM by 3.4 GB and tripped an idle restart. Gate the save on idle and on
  headroom.

**Giant files:**
- giantA cut a runaway's kill time from 1,515 s to 623 s.
- giant-stack2 killed files below the cap that stock solves. Rule: no final memory-137 below the runaway cap,
  solo-retry after give-back, and never evict a runner older than 120 s while a younger candidate exists.
- lake overlay: 89 of 90 .olean byte-identical (the 1 diff is a stock async linter race).
- maxRecDepth: errors are byte-identical to stock, and it ran 2.52x faster on an 18.5 GB PR.

**Checking-server pipeline:**
- Per-commit hardlink snapshots took 11-56 s; skipping them on proof-only commits removed most syncs.
- `env -i` silently stripped LEAN_NUM_THREADS.
- Dec 18 regression: a shallow tip-only sync takes 170-182 s on newer commits and faults on stamps 23.5 min or
  older. Keep enough ancestry.

**Stock check.sh overhead:** 10.7-16.4 s wall per file, with ~5.8 s (54%) spent rebuilding OMAStatements in each
sandbox. Read-only overlays plus batch-prebuilt .olean plus a single-process lint remove that without changing
verdicts.

**Swarm/VM operations:**
- Move filing off the Mac and out of the global lock.
- APFS copy-on-write `.lake` clones fill the disk.
- Spot stockouts caused a 107-min outage, and the regional SSD quota was hit. Start retained VMs before creating
  new ones.

## Landing lanes and proofs/h history

**Timeline:**

| Date | What happened |
|---|---|
| 11-29 | ~29k open PRs; ~3.5k filed/h against 1.2-2.2k merged/h. A 55-min writer-handoff trial lifted singles 366 -> 624/h, then 370/h after it expired. |
| 12-03..05 | Merge-queue median wait 57.5 h. Site intake ~645/h against 0-98/h landed. 41,881 unlanded receipts: 5,606 identical resends, 11,459 already on main. |
| 12-06..12 | Peak era: 344/h on average (76% singles, 11% [batch], 13% [site]); best day 430/h; best hours 689/h and 712/h. The checking server sat idle 64% of the time. |
| 12-12 13:30-17:45Z | Singles fell 54% to 209/h: duplicate/order contention, tools/ commits causing 334 slot refreshes, use-small failing 4 of 6 waves. |
| 12-13..16 | Gitmon collapse: 219/h on Dec 13, then 47.7 -> 102.7/h after lint-keep, then 8.5 singles/h under the 60 s head-fetch cap. |
| 12-17 | Singles at 8/h under 15 s fetch kills, then 94-99/h after raising it to 60 s. [batch] ~12/h. [site] dead for ~50 h because of SITE_LANE_SPLIT=1. |
| 12-18 | Intake "use" lifted singles to 275-315/h. Then the sole publisher went on and landings fell to 1/h and 0-19/h. |

**What worked:**
- Push kill raised from 90 s to 150 s (saved 23% of slow pushes).
- use-small disabled (transport failures went from 67% to 0%).
- MERGER_EARLY_MIN_GROUP=36 (34.5 PRs per push).
- lint-keep (incremental fetch from 16.3 s down to 0.3-0.5 s).
- pack.threads=1 and FASTPACK.
- Lock-race retry.
- SITE_LAND_YIELD_CAP=600.
- OMA_CREDIT_BATCH=1 (38 of 39 credited in one flush).
- claim-hold-log: deferrals fell from 29% to 13%, and the share of files reaching the checker tripled.

**What regressed:**

| Change | Effect |
|---|---|
| push gap 180 -> 120 s | 575 -> 455/h; reverted after 13 min |
| main_mirror | disk churn; refs p50 45 -> 83-125 s |
| slots 48 -> 56 | gitmon within 30 min; MAXS is coupled across 8 switches |
| disk-guard full copy | 23-minute 0/53 deadlock |
| merger-group-fetch | 245 -> 120/h, 50 DEFERs |
| 60 s head-fetch cap | 8.5 singles/h |
| zombie queued Actions runs | 10.7-16.9 h batch blackouts |
| CLAIM_ID reuse | 53% of site runs empty |

**Cloudflare and site walls:**
- The site runs on Workers + D1, not Vercel. Never share a request-scoped promise across requests; use
  `joinFlight`.
- D1 has a 10 GB hard limit (7 GB configured; 2 GB/day). At 10k/h raw it would fill in ~12.5 h.
- Per-handle limits: 60 submissions/h and 100 MB/day.
- Other limits: KV sequence marks, Worker 128 MB RAM, WAF 20 requests/10 s per IP.

**R2 and bulk-credit traps:**
- Upload blobs before the CAS loop, because of the subrequest cap.
- `INSERT OR IGNORE` drops bodies on rollback.
- Resolve blobs before `claim()`.
- A 256-blob, 30 s budget and TURN_BYTES=40 MB cap a turn at ~714 files.
- Never send a reduction and its child in the same credit batch.

**Sole-publisher limits to fix before 10k/h:**
- partial index `WHERE disposition IS NULL`;
- `landed()` depth 512 overflows;
- `publication_guard` makes sequential GraphQL calls under MAIN_LOCK;
- idle `ls-remote` every 1 s;
- the retry-r1 900 s wait resets.

**Staged 10x order:**
0. Measure.
1. Phase B/C1, safely (~1.9-2.4k/h).
2. Persistent stock gate workers plus dedupe (56-223 slots).
3. Content commit S plus seals (12-20k/h).
4. PR ingester.
5. Site API by default, plus R2 and quota raises.

## GitHub limits and cheap access patterns

**Limits:**
- Primary: App token 15,000 REST/h plus 10,000 GraphQL points/h; GITHUB_TOKEN 1,000/h; search 30/min with a
  1,000-result cap.
- Secondary (content creation): ~80/min and ~500/h per token. One comment or close per PR is impossible above
  ~350-500 PRs/h.
- gitmon is independent of quota. On Dec 13: 1,011 gitmon 429s, 261 haproxy timeouts and 7,268 empty replies, with
  more than 95% of quota free. 92% of the 429s came from uncached `/contents/` loops.

**Cheap patterns:**
- Read from the local `base` checkout. Use batched GraphQL (`headRefOid` + `files(first:100)` costs 1 point per 100
  PRs, avoids the mergeability lock and stays fast during gitmon storms).
- Use `git/ref/heads/<b>`, not `branches/<b>`. Use REST `pulls?sort=updated` instead of search.
- Unauthenticated git v2 `ls-refs` costs no quota, but failed 43-56% at a 3 s timeout. Use 10 s plus a GraphQL
  fallback.
- Clone with `--filter=tree:0` and stagger starts. Never fetch `blob:none` into a slot's persistent `.git`.
- Put the leader's objects first in alternates.
- For stalled fetches, use `--no-tags`, `--negotiation-tip`, explicit refspecs and `http.lowSpeedTime`.
- Replace O(N^2) bash/awk loops with one Python pass (465 s -> <25 s).
- Push with GITHUB_TOKEN, not the App token, which re-triggers `on: push` workflows. Set an explicit committer
  email.

**Batch size and repo size:**
- Pack 500-1,000 files per commit every 3-6 min (10-20 pushes/h). The event pipeline degraded at 3,200 pushes per
  2 h.
- Plan path sharding or epoch repos. At 10k/h, a flat 150k-file repo hits pack and checkout collapse in ~2-3 days.

**Client gate:**
- Route every call through a per-host gate with backoff and jitter.
- Pass GH_GATE_HELD to avoid nested deadlocks.
- Serve visible stale snapshots during 429s.
- Fall back to one shallow fetch when the raw CDN 429s.
- Checkpoint long GraphQL catch-ups page by page.

## Measurement methods and pitfalls

**Benchmarks:**
- On loaded machines, use instructions retired and page reclaims, not wall time or cycles.
- Never divide `--profile` sums by wall time.
- Memory: use phys_footprint or RssAnon+RssShmem+VmSwap, never raw RSS. Transparent huge pages break per-thread
  fault attribution.
- Fair replay: identical hardware, rotated order, warm start from earlier history, frozen statements, a check that
  the core budget held, `finished_live` reported apart from `killed_live`. Report total work, p50/p95 and the
  no-giants figures as well as makespan.
- Harness: sync results off bench VMs every 5 min. Assert the exact number of test cases run; a failed pipe can run
  0 cases and exit 0. LPT bin-packing cut a CI job from 31 min to 4.5-5 min.

**Merger and site metrics:**
- Pair prefix and suffix commits when counting pushes.
- Bin by push time and count N from [batch]/[site] subjects.
- vlog gaps mean "no data", not zero.
- Stitch several status snapshots together.
- `run_started_at` is queue time.
- queue.tsv age is time since `updated_at`.
- Don't add overlapping queues together.
- Draining a backlog only proves burst capacity. A sustained 10k/h claim needs a 24 h soak.

**Shadow pitfalls:**
- Triage each diff before panicking.
- A shadow over files already accepted on main gives no false-accept coverage.
- Caller timeouts shorter than the gate wait cause false timeouts.
- Check how long a daemon has been running against when its code changed.
- Mocked tests hid 11 cross-branch schema bugs.

## Rollout rules

- **Off by default, two reviews.** Every new mechanism sits behind an off-by-default switch. Review "carry safety"
  (zero diff while off) separately from "switch-on safety". Audit for leaks while off: SQL limits, unconditional
  control-file fetches, shell and Python parsers that disagree, and vars that aren't wired into the YAML.
- **Canaries.** Keep each step stable for at least 30 min before the next one, and never bundle changes. Keep a live
  canary on the old path, so a code win isn't confused with GitHub recovering.
- **Switch files.** They take effect within 120 s only if the dispatcher refresh is exempt from backoff. Audit
  switch expiries. Use `timeout -k`: a missing `-k` wedged one slot for 2h46m.
- **Fenced rollback.** A publisher rollback needs drain(), reconciliation of staged attempts and a 310 s fence; it
  is not just deleting a file.
  - For R2 back to D1, keep dual-read on.
  - Unsetting SITE_REMOTE_ACCEPT alone doesn't restore stock checks while SITE_LANE_SPLIT=1 or
    OMA_NO_LOCAL_CHECKS=1 is set.
- **leanfast release gates:** static build, then system tests, then difftest 118/118, then T250 with 0 wrong. Keep
  hard RAM caps and an `#eval` watchdog canary. Swap only when the queue is empty twice, 20 s apart. Keep an instant
  rollback.
- **Owner decisions:**
  - Speed first: CI is the authority.
  - No silent fallback to stock inside leanfast.
  - Profile on the target machines.
  - Never retain user sources.
  - Verify claims made by others.
  - Choose GitHub's cheapest method.
  - Put 10x first, with batches formed server-side.
  - Get Codex + Neon reviews before risky infra changes.
  - Dec 18: recover to 200-400/h as P1, alongside the 10x work.
