# leanfast memory, reliability and correctness

**Summary.** Speed gates passed on Nov 29; the switch was delayed ~36 h by reliability. Blind held-out runs and a
250-file soak (T250) showed memory-driven restarts, cancelled checks that kept running, false memory kills of
neighbours, retries that starved, and a few false accepts from stale caches. Every one was fixed with a measured
cause and a test. Rule that came out of it: **0 wrong, 0 timeouts where stock answers, 0 memory restarts** before
any release, judged against an *uncapped* stock reference on the same machine.

## 1. Gates used for reliability

- **T250 soak:** 250 files from our own trace (40 heaviest + 60 + 150 random), run as 5 halves of 50 on separate VMs
  at production limits, vs a stock reference. Must have 0 wrong, 0 timeouts where stock answers, 0 memory restarts.
- **H2 blind held-out:** LtS's 250-file held-out set; never read or tuned on; diagnose only from server logs/bundles.
- **Load test:** 300 real production submissions at prod limits; must show no idle restart and memory given back.
- **Mutation recheck:** ~30 real check.sh submissions with same-name edits, must be N/N identical to stock.
- **Judge (`judge.py`, strict):** fails any leanfast rc137/rc124 where stock answers and any rc137 below the runaway cap.
  A solo rerun is information only, not a pass.

## 2. Reference traps (each one produced fake failures)

- Stock reference run with `prlimit --as=24 GB` -> "stock rc1 in 12 s" entries that were really OOM; check.sh sets no
  memory limit (`timeout 1800 lake env lean FILE`). An uncapped kill-band reference changed 17/19 verdicts.
- Different parallelism or deadline per side (stock PAR 6 / 600 s vs ours 16 / 1,800 s) -> fake mismatches.
- T250 run without the OMAStatements overlay and unbuilt FC modules: 152/250 files failed at import in < 1 s on both
  sides; only ~98 really elaborated. Materialize the per-file environment exactly as production does.
- Results lost when self-deleting VMs ended before results were pulled.

## 3. Memory: what went wrong and the fixes (Nov 29 - Dec 3)

| Finding | Evidence | Fix |
|---|---|---|
| Per-check memory = whole-process growth at 16-way -> false kills of neighbours | ordinary 2 GB check cancelled beside a runaway; per-check limit had to be off | per-thread / per-tag live bytes from `lr-alloc`; one victim at a time; deduct the victim from neighbours |
| Limit counted touched pages, not held memory | one file held ~5 GB RSS while "touched" reached 24 GB (madvise/refault loop) | stop on real live bytes only |
| Heavy checks resent together to each new server | H2 #1: 10 ABORT exits at 57.4 GB every 76-88 s, same 14 files | retry by time left, only growers struck, staged re-admission |
| Stopped/killed check kept elaborating (status: running 0) | H2 rc8: 8 timeouts, p95 858 vs 199 s; 59.6 GB held by parked threads | cooperative cancel everywhere: interpreter polls cancel (reclaim7), kernel polls cancel (reclaim11), Lean cancel token set before noting cancelled |
| Solo-lane head-of-line block | a requeued solo check waited 17 min for an empty machine and blocked all admission | solo = one at a time with reserved memory, bounded wait |
| In-flight checks lost at a watchdog exit | clients waited 28.5 min | next server reruns once or answers with a clear error |
| All 54 timeouts in rc9/rc9b were lost to restarts/victim stops, none a slow solo run | RCA table | retryfix, abortfix, predictfix (rc9f-rc9n) |
| Library-search index sets ~4.5 GB real (11 sets), counter leaked when a state was released mid-build | prod idle restarts every 10-20 min | release waits up to 60 s (frees 25 -> 1 GB), counter fix (rc9r) |
| Cancelled `#eval` leaked its data (interrupt unwound IR frames without dec) | 400 MB stayed live | engine reclaims a done-after-cancel tag (rc9t); interpreter releases unwound frames (reclaim9) |
| ~1.8-2 GB per heavy give-up stayed as MT residue | 18 GB after 9 heavy give-ups -> idle restart | residue accounted per tag (reclaim8); prevent parking in teardown (reclaim11) |
| "footprint" abort at 41 GB with ~22 GB resident; kernel OOM from a stock process outside our accounting | prod Dec 2 | limits on real resident memory (RssAnon+RssShmem+swap), machine-aware via MemAvailable minus ~4 GB |
| 13-22 GB unattributed inside the allocator (live data on abandoned pages + fragmentation) | memprobe on 1 h trace | open at pause; owner tags for engine state planned. **Never resumed: caused 14 memory exits on lts-check-hz1 on Dec 18, with 15-27 GB of glibc memory outside per-check counts on top** ([postmortem](postmortem-hz1-memory-restarts.md)) |
| THP disabled by the engine (PR_SET_THP_DISABLE) | 1-2% IPC | `LF_KEEP_HUGE_PAGES=1`, default on |

Measured facts worth keeping: per-check memory of leanfast is <= stock (memprobe 5/5); the "2x stock memory" seen
on a box is concurrency plus the warm base. A heavy file alone: 31.0 GB own vs stock RSS 33.6 GB, 392 vs 792 s.

## 4. Giant files (Dec 6-7)

- On the 1 h slice one runaway stream (stock: killed at 1,392-1,515 s) sets the makespan; leanfast cut it 2-3 times
  under the 35 GB hard limit and its restarts made it slower than stock.
- `runaway_cap_gb` (`LF_RUNAWAY_CAP_GB`; final rc137, no retry; default min(20 GiB, 40% RAM), prod 40) cut a 25-check
  giants mini-slice from 1,515 s (rc9w) to 663 s vs stock 1,419 s, 0 wrong (at a 15 GB cap that was a bench artifact).
- giant-stack2 was published and **withdrawn 4 minutes later**: pressure cuts below the cap became final rc137 + 24 h
  quarantine. giant-stack3: strict T250 failed (2 starved solo retries) and the 1 h slice held admission 26 min
  (p95 1,800 s vs 560 s) because an "unattributed reservation" plus 12.7 GB of warm index sets outside the 2 GiB
  budget kept admission shut. giant-stack4 broke 11 tests. giant-stack5 (solo retry holds new work after 10 s,
  unattributed admission charge off by default) was queued for the gate; **outcome unverified** (the gating session
  went offline Dec 7; no later release appears).
- Release rule for scheduler/memory changes: strict T250 clean **and** a 1 h slice with p95 <= ~500 s and no
  > 600 s start waits. Cargo e2e tests need `LEANFAST_TEST_LEAN` set, or Lean tests silently skip.

## 5. Cancellation and threads

- Lean cancellation is cooperative. Force-stopping a thread hung the process 2 times in 380, so the ladder ends in
  a watchdog restart; a thread that ignores cancel is "given up" (limit 3 -> exit 75 + restart).
- **Scheduler stack overflow (Dec 6):** `lf-sched` overflowed 3 s after a 718 s check ended. Cause: Lean 4.33's
  `IO.CancelToken.onSet` runs synchronous continuations inline and nested on whichever thread sets or frees the token;
  the elaborator chains child tokens, so a deep chain ran on a 2 MiB non-Lean stack. Fix: all token sets/drops on a
  dedicated Lean-registered `lean-cancel` thread (lock-free inbox); test `tests/test_token_chain.py` (100k chained
  tokens). **Rule: never run Lean code or drop a possibly-last Lean reference on non-Lean threads.** 256 MiB stacks
  were a stopgap only.

## 6. Correctness bugs found (all fixed before or right after the switch)

- Stale replay of commands that read proofs (custom axiom audit, `#eval decide` through a lemma whose proof became
  `sorry`) -> false accept when an `OMASubmission_<pid>` name recurred (pid reuse, 7-day store). Proof-reading
  commands are now keyed on the full chain.
- User `initialize IO.Ref` state leaked across checks -> such files run isolated and uncached.
- Stale dependency keys (same-size rebuild, mtime-preserving rebuild, `include_str`) -> inode/ctime stamps, deep
  static-root walk, `include_str` keyed.
- **Heartbeat flip (Dec 2):** prebuilt index sets skipped stock's index-init allocations, which count as heartbeats;
  a `maxHeartbeats 20000` + `apply?` file passed in leanfast (rc0 + sorry) and failed in stock. Fix: charge stock's
  init heartbeats on a file's first use of each prebuilt tree (rc9w); it cost ~+2 s p50 on short files. rc9t was in
  production with this divergence until Dec 6.
- Lake-compiled `.olean`s differed in `sineQuaNon` entries (global symbol-frequency ref held another header's index
  set); fixed with a thread-local export scope and padded extension arrays.
- Recursion-depth verdicts (Dec 6): three files faulted on "maximum recursion depth has been reached". Stock and
  leanfast gave byte-identical exit-1 output (Lean's recursion counter, not stack), so the API now returns them as
  normal rejects; "deep recursion"/stack overflow stay faults because they depend on stack size. The heaviest of the
  three took 588 s in leanfast vs 1,484 s stock.

## Lessons

1. Fix the reference before believing a failure: uncapped stock, same machine, same parallelism, same deadline.
2. Attribute memory per check from the allocator; whole-process figures kill innocent neighbours.
3. A stop that does not stop is worse than no stop: make every long-running loop (interpreter, kernel, teardown) poll cancel.
4. Retries need their own admission budget; otherwise heavy retries either starve or block everyone.
5. Any cache key must cover everything the result reads (proofs, initializers, file stamps, heartbeats).
6. A leak that grows per stopped check needs a long soak: count memory exits per hour over hours, idle restarts
   included, and require memory to return to the fresh-start baseline once idle (Dec 18 postmortem).
7. Memory no per-check count sees (glibc, GMP limbs, abandoned pages) must be reported as its own figure, and a
   memory exit must not blame a check that holds a small share of the footprint.
8. An open memory issue needs an owner who outlives a pause; a release or a new host install must name the open
   issues it accepts.

## Sources
Memory `leanfast-heldout-h2.md`, `leanfast-h2-results.md`, `leanfast-soak-findings.md`, `leanfast-rc9-series.md`,
`leanfast-rc9i-gate.md`, `leanfast-rc9o-rc9p.md`, `leanfast-rc9r-rc9s.md`, `leanfast-rc9t-rc9u.md`,
`leanfast-runtime-state-dec3.md`, `leanfast-sched-overflow.md`, `leanfast-jean-issues.md`, `leanfast-single-process.md`;
`/mnt/project-files/sched-stack/README.md`; threads "Make leanfast handle giant files faster", "Fix leanfast scheduler
stack overflow", "Return real verdicts for recursion-depth errors", "Rewrite Lean's runtime in Rust".
