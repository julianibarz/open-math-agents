# Independent mining: Codex (GPT) lessons, Nov 18 - Dec 18, 2026

A second, independent synthesis written by Codex, from the owner's local study notes, review files, benchmark results
and session transcripts. Where it overlaps the topic files, the two were written blind to each other, so agreement is
meaningful. Labels: **measured** = recorded measurement; **reported** = seen in a transcript, not reconstructed;
**estimated** = a calculation or forecast.

## The 10 most important lessons

1. **Optimize proofs landed per hour across every lane.** On 2026-12-11 the owner corrected "merges" to "number of
   proofs merged". Count accepted proof files that reach main. Report statements, reductions, replacements, PRs,
   checks and credit acknowledgements separately. Older reports sometimes called every landed file a "proof", so keep
   that caveat when comparing rates.
2. **Find the current bottleneck before adding capacity.** On 2026-11-28, memory controls held back the Mac in 55% of
   samples. On 2026-12-13, waiting for publication took 72.6-82.8% of merged-review slot time in two snapshots. A
   faster Lean cannot remove a git fetch stall or a publication barrier. Measure queue, service and publication time
   separately, then work on the stage that limits completed landings.
3. **Make shadow results an activation gate.** On 2026-12-18 only 4 of 75 shadow offers succeeded, at about 2 s each
   against a 100 ms target, before the publisher was made active. The next full PR-lane hours fell to 19, 17 and 0
   landings, while review decisions continued. Implemented, reviewed or merged does not mean ready to run. Require
   passing shadow admission, recovery and load measurements before a component gets exclusive ownership.
4. **Decouple checking from publication, but hand over durable work, not just waiting processes.** The 2026-12-07
   dedicated-writer trial fell from 168 single-PR merges in the previous 30 minutes to 74 during the trial, and came
   back to 156 after rollback. Later analysis pointed to competing writers, fragmented groups, repeated fetching and
   short transport timeouts. Release a slot only after everything publication needs is durably acknowledged and in
   the publisher's hands.
5. **Reduce GitHub work per landed proof before adding concurrency.** Raising review slots above 48 on 2026-12-11
   triggered git-backend throttling and a rollback. On 2026-12-16 the API budget was over 95% free while git
   transfers were the binding limit. Free API quota does not mean free git-backend capacity. Share discovery,
   immutable objects and policy snapshots, and measure retries and bytes as well as call counts.
6. **Form batches on the server and keep per-file order.** The owner decided on 2026-12-17: 100-1,000 proofs per
   landing, whatever shape contributors submit in. Keep one durable record per file, order competing submissions for
   the same path, and respect prerequisites. Isolate failed files and their dependents and let unrelated accepted
   files continue.
7. **Keep the heavy tail in performance claims.** In the 2026-12-06 benchmarks, 5-minute replay speedups of 2.62x
   and 2.01x shrank to 1.13x and 1.11x over one hour. Report makespan, CPU work, queue latency, completed verdicts
   and censored work together.
8. **Treat memory accounting and admission as performance-critical code.** On 2026-12-07 a memory-management
   candidate took 2,430 s against stock's 1,936 s, even though its verdicts matched. It held admission for about
   26 minutes; 45 checks waited over 600 s, then ran in 2-20 s each.
9. **Drop ineligible work before expensive checking.** On 2026-12-17 two batch shards recorded 17 accepted files
   against 52 already-proved ones. One repeatedly retried high-memory file used about 1,100 s of a 2,700 s pass.
10. **Protect the structural 10x path from endless local tuning.** Keep separate milestones for recovery and for
    structural work. Measure sustained output after activation, not the number of optimization PRs merged.

## Lean check cost, RAM, heavy tails and leanfast

- **2026-11-28, profile representative work, expensive proofs included.** A 24-lemma check took 5.6 s wall: about
  3.1 s of import and 0.12 s in the kernel. For this kind of work the kernel is a small lever. Kernel experiments
  still make sense for `decide`-heavy proofs.
- **2026-11-28, admit by physical footprint.** A typical Lean process showed ~5.7 GB RSS but only 0.9 GB private
  footprint, because mapped libraries are shared. Peak footprints: median 0.87 GB, p90 5.2 GB, max 18 GB.
- **2026-11-28, more parallel checks can raise contention.** Running 3 checks at once raised kernel-mode time per
  check from ~3 s to 8.7 s. The live swarm averaged ~8 concurrent checks, with a median queue wait of 30 s.
- **2026-11-28, import savings were small over the real workload.** The live mix ran ~460-520 compiles/h, median
  19-26 s, p90 99-113 s. Import was an estimated 4-7% of compile-seconds.
- **2026-11-28, charge snapshot creation and misses to the optimization.** Header snapshots cut one check from 5.6 s
  to 2.7 s but took 10-17 s to create. Break-even needed ~76% hits.
- **2026-11-28, cache on the complete computation identity:** bytes, mode, options, toolchain, dependencies and
  environment.
- **2026-11-29, small-corpus gains are limited evidence.** The full experimental stack ran 6.55 s against 34.59 s
  stock (5.28x, 24/24 matching), but peak memory rose from 13.6 to 16 GB.
- **2026-12-02, more memory did not shorten completion.** 35 GB and 48 GB gave the same median replay time
  (~1,780 s); the same long check set the end.
- **2026-12-06, correctness-preserving changes can cost speed.** On the short replay, rc9t took 16.2 s and rc9w
  21.1 s, but rc9t gave a wrong answer on one case in all three repetitions and rc9w gave none.
- **2026-12-06, a burst rate is not sustainable capacity.** A stress test reached ~2,700/h in a burst but aborted at
  44.7 GB of process memory. The 580/h stage was limited by arrivals.
- **2026-12-07, watch retained memory while admission is stopped.** Index sets peaked at 16.5 GB against a 2 GiB
  budget.
- **2026-12-18, syncing the environment can erase checker speedups.** A stamp 11.5 minutes old checked in 1.8 s,
  while newer stamps took 172-182 s, mostly in sync, and older ones faulted. Test old, current and ahead-of-cache
  stamps.

## Landing lanes and proofs-per-hour history

- **2026-11-29:** PR counts are not proof counts. About 3,500 PRs were filed per hour against 1,200-2,200 merged.
- **2026-11-29, improve productive supply, not occupied slots.** Verification yield: 37-50% on freshly stated
  problems, 29% on top-level reductions, 2% on the easy list, 0/324 on deep chains.
- **2026-11-30, keep heavy work outside global filing locks.** One 19-minute, 14 GB verification blocked serial
  filing.
- **2026-12-04/05, a faster intake does not clear downstream bottlenecks.** Site landing ran at ~40 files/h with
  15,000 queued: 5,606 byte-identical resends, 11,459 items already on main, and at most 11,882 distinct files that
  needed Lean.
- **2026-12-12, site publication waits dominated a lightly used checker.** Claim start to land took a median of
  ~76 min, and work complete to land took 36.1 min, while checker utilization was ~22%.
- **2026-12-13, baseline:** 5,514 landed files in 24 h (229.8/h), falling to 141.5/h over the last 6 h. About 76%
  came from single-PR merges; the median batch/site landing was 2-3 files.
- **2026-12-17, batch lane:** about 12 files/h from roughly 13,900 open batch PRs. Each shard spent ~40 min starting
  up (clone, listing, map).
- **2026-12-17:** after the slot-copy change, all lanes rose from 48.1/h to ~105-110/h.
- **2026-12-17, checking, landing and credit are separate stages.** One 100-file site claim gave 40 accepts and
  39 landings. The first landing came 59 min after checking, and the last file needed 6 push attempts over ~80 min.
- **2026-12-18:** after the publisher takeover, PR-lane hours were 43, 19, 17 and 0 while ~800 rows/h were still
  being decided. About 72% of publisher retries were GitHub timeouts or throttling.

## GitHub limits and cheap access patterns

- **Optimize for GitHub's cost:** shared caches, conditional requests, bounded batched queries, incremental sync.
- **2026-11-29, a smaller query can make the whole system fresher.** Nested GraphQL file data gave ~20 s pages and
  502 errors. A title-only listing every ~45 s worked instead.
- **2026-12-13, REST can still load the constrained git backend.** 638 of 692 throttle lines came from two
  repository-content reads. Centralize policy reads into one pinned snapshot.
- **2026-12-14, avoid expensive fallback cascades.** Give every fallback a budget and measure its success rate.
- **2026-12-15, keep negative results.** With group fetch on: ~120 singles/h and 50 publication failures in 24 min.
  With it off: ~245/h and 0 failures.
- **2026-12-17, prevent synchronized start-up load.** 6 shards and 2 site lanes started within 10 s and each cloned
  for 15-17 min. Stagger the starts and share discovery.
- **2026-12-17, shallow history can make a push much larger:** 80.6 MiB without negotiation against 19 KB with it.
  Default pack threading also grew a pack from 19 KB to 1.8 MiB.
- **Quota arithmetic is a ceiling, not a guarantee.** With ~500 content-creation operations/h, two calls per proof
  allow only ~240 proofs/h.
- **A shared gate needs observability.** Show queue age, the current holder and recent failures. A nested
  acquisition once blocked every reader for 600 s.
- **2026-12-14:** one gated depth-1 fetch of the state branch recovered a snapshot after raw reads had failed for
  553 min.

## Measurement methods and pitfalls

- Capture source bytes and dependency identities when a check runs. File mtimes gave ~210 checks/h against ~460/h
  observed live.
- State the coverage and sampling error of your instrumentation.
- Keep arrival-paced replay apart from closed-loop maximum capacity.
- Make verdict coverage explicit. Report compared, unmatched, rejected, faulted and censored separately.
- Don't count skipped integration tests as passes. Seven stock tests silently passed with Lean missing.
- Count pushes from transport evidence: one correction took 117 apparent pushes down to 83 real ones.
- Missing history is not zero activity. Write "no data" where there is none.
- Distinguish claimed, checked and landed: ~40% of claimed site files reached the checker and ~17% landed.
- Count every place work runs. A Mac log showed 4 verified proofs in an hour against ~160 remote.
- Copy benchmark results off temporary VMs before they self-delete.
- Burst drain is not sustained supply. A 5,800-PR backlog drains in 35 min at 10k/h. 10x means ~1,700/h sustained
  against a ~170/h baseline.

## Rollout rules, thresholds and owner decisions

- Version the rollout policy itself (10x gate, then 2x gate, then async benchmarks with correctness gates).
- Reuse release validation, and keep an independently observable rollback (1-in-100 stock rechecks).
- Define success and rollback before changing pacing. Example: a 180 -> 120 s trial that needed >= 560/h total.
- Bound every publication dimension. Width 200 every 180 s gives ~4,000 rows/h gross. 1,000 every 5 min gives
  12,000/h gross, so 10k/h needs 83% utilization.
- Size checking from occupied slot-seconds per landed proof. At 35-60 s and 75% utilization, 10k/h needs
  ~130-223 slots. Measure before buying.
- Use an age-bounded batch policy: 1,000 ready proofs at once, >= 100 after 10 min, anything eligible after 30 min.
  Age starts at the oldest ready item.
- Rollback is a transition protocol: stop admission, reconcile, drain, fence the old owner, then restore the legacy
  writers.
- Record interim acceptance policies (Dec 15: audit after landing, auto-stop on the first mismatch).
- Verify the deployment, not the edited source. Long-lived processes run the old code until they restart.
- Put shared capacity work first. Promote a new path on sustained landed throughput, queue age, bounded GitHub load
  and evidence that it recovers.
