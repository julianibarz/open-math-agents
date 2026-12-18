# leanfast profiling findings and speed levers

**Summary.** The warm server removed import (3.8-5.6 s per stock check) and exact repeats (0.13 s cache hits); after
that, the floor was real elaboration work: `decide` proofs (Meta whnf + kernel) and Mathlib tactics (nlinarith etc.).
Most remaining time at 16-way load was contention (task-manager herd, shared index builds, SMT sharing), not per-file
cost. Of a dozen levers, the big wins were structural (warm state, prebuilt indexes, deadlock fixes); native tactics,
kernel cache, parallel proof blocks and memo gave 0-25% each, and only some were ever shipped.

## 1. Where the time went (measured, Nov 28-29)

Method that worked: read the server's own per-check `queue_ms` / `run_ms` and the swarm reaper log **before**
profiling (they already separate waiting from work); then Lean's `-Dprofiler` on stock, then `sample`/perf on a solo
server. Ranked by seconds on the first valid slice (`/mnt/project-files/profile/profiling-report.md`):

| # | Cause | Cost | Fix |
|---|---|---|---|
| 1 | Server held all new checks while the swarm reaper was "high" | 9.3 s on the critical path | no hold under a benchmark reservation |
| 2 | Linter-registration decline sent a critical-chain check to stock | 8.5 s | rerun inside the engine (and later: never fall back to stock) |
| 3 | Runaway's memory charged to its neighbour -> neighbour cancelled | 26-30 s | per-check attribution, one victim at a time |
| 4 | Two `decide` proofs set the floor | 10-12 s each | kernel ~40%, decide's Meta.whnf ~30%, freeing ~15% |
| 5 | Warm work lost at a memory restart | ~11 s | warm state that survives restarts (SSD states) |
| 6 | One global import lock; FC headers imported in full | 1-2.5 s per collision | per-header lock, derived headers |
| 7 | First sight of a dep set: file reads + BLAKE3 on the connection thread | 2-4 s | persisted dep hashes (path, size, mtime) |
| 8 | `exact?` index built lazily per process | 1.5 s per header | build at warm-up |

What was ruled out: the engine is **not** slower than stock at elaboration solo (9.5 vs ~10 s; 9.8 vs 9.5 s).

## 2. Contention findings (16 vCPU box, Nov 29)

- **First-wave stall:** every check released at slice start lost 8.6-10 s in one command; solo they took 1-3 s.
  Cause: Lean's task manager (global mutex, `notify_all`, `mark_mt` under lock) plus ~6 engine tasks per command:
  120-160k voluntary context switches/s (2/s with one check). Counters: wake-ups 472-693k vs 82 real waits.
  Fixes: fewer engine tasks; patched runtime statically linked (`libleanshared` is `-Bsymbolic`, cannot be
  interposed; static link replaces `libleanrt.a` members); later a Rust task manager.
- **Index priming deadlock** (our code): background priming waited for its turn while a check waited on the derived
  state's promise; ~1 run in 3 hung. Fixed with "foreground marks the whole base chain asked" + a stall detector
  (`stall_s` 30 -> exit 70, restart). Test: `tests/test_prime_deadlock.py`.
- **Index build inside the slice:** the plain `import Mathlib` library-search index (11.2 s solo, 13-24 s loaded, ~80
  chunk tasks flooding the FIFO pool) made the median swing 12.7-23 s. Pre-building it at warm-up (dedicated
  `LEANFAST_PRIME_THREADS`, harness sends `_leanfast_indexes.lean` at end of warm-up) gave the 2.88x result.
- **Burst on SMT:** the gate chain alone took 10.8 s, 13.5 s inside the slice: ~20 runnable threads on 8 cores x 2 SMT,
  each at ~0.4 of idle speed. Least-attained-service scheduling modelled: best online policy 13.53 vs FIFO 13.65 s,
  oracle 13.25 s. **Lever closed:** the chain shrinks only by making its own work faster.

## 3. Freeing and allocation (Nov 29)

- Freeing = 18-20% of busy samples on decide-heavy checks, but mimalloc itself only ~3.5%. ~50% of freeing is the
  C++ kernel's `type_checker::state::~state` in `environment::add_theorem` (cache teardown after every theorem, on
  the critical path); ~20% async task-state drop; ~25% Meta churn. Lean 4.33.1 already uses mimalloc v2.2.3.
- **Verdict: no new general allocator** (`/mnt/project-files/profile/allocator-research.md`). Per-check arenas are
  unsafe in one process (exact RC, rc==1 in-place updates, objects escape into caches). Options: arena in a Rust
  kernel, or defer teardown to the same thread's idle time.
- Later (Dec 2): heavy given-up checks sat in that same teardown (`leanrt_kc_emap_free`; 148 s CPU for one 36.5 GB
  check). reclaim11 makes a *cancelled* teardown stop within ~1024 entries (1-5 ms vs 306-484 ms); the normal
  teardown could not be made faster exactly (instruction-bound; order, prefetch, bulk free, arena all measured out).

## 4. Speed levers: results

| Lever | Result | Status / why |
|---|---|---|
| Warm header + no import + result cache | the base 2-3x | shipped |
| Prebuilt `exact?`/`rw?` index sets per header | removed 1.5 s/header and the 13-24 s in-slice build | shipped; but see heartbeat flip below |
| Native code for Mathlib/Batteries/Aesop tactics (8,690 modules, `--load-dynlib`) | 1.23-1.36x on tactic files, 15-25% off the chain, CPU -9% | behind a switch; never 10% end to end under prod limits -> not shipped (the owner's rule: extras ship only if >= 10% faster end to end) |
| Kernel cache (kcache, Rust/C++) | ~2% on VM; prod config 14% decl-cache hits, 6.8 s saved over 37 answers | **not shipped**: more memory, 3 extra misses, slower wall under pressure |
| Declaration / decide caches | 2% | off by default |
| Parallel `decide` evaluation (whnf-cache seeding) | inexact: passed at maxRecDepth 380-397 where stock needs 398 | rejected (changes verdicts) |
| decide-par (kernel beside evaluation) | 14.63 vs 13.35 s, +13% CPU | off |
| par-proof (independent `have := by nlinarith` blocks in parallel) | vieta_step 3.2 -> 1.4-2.1 s; p50 1.3 vs 2.1 s; +3 GB leak (IO.Ref cycle) fixed | never in a release line; never shortened makespan |
| Tactic memo across versions | 20.97 vs 14.1 s (perf bug), then 0.4 s saved | closed: big nlinarith calls not storable |
| Instance-synthesis cache | 13.04 -> 13.09 s, CPU -0.9% | closed (ceiling 1.5-2.5%) |
| Neutral replay (#check/#print don't break reuse) | no gain on the gate | kept off |
| LAS scheduling | model: no policy beats FIFO on makespan | closed |
| Larger thread pool (64 on 16 vCPU) | 55.5 vs 19 s | harmful |
| Rust task manager (v3) | equal time (10.88 vs 10.88 s), 4x fewer context switches, +3% CPU | adopted as runtime base |
| Warm state on SSD (mmapped `.lfimg` images + index sets) | mapped 13.60-13.64 s vs heap 13.64-14.13 s: no slowdown; first check after restart 261 ms (warm page cache) vs 14-16 ms in memory | branch `states`; WILLNEED no gain |
| Lake-served module compiles | 30 modules 38.8 vs 28.7 s (1.35x); 1.1x in practice | built, not enabled on lts-check-1 |

Projection that never materialized: memo + par-proof + neutral replay -> chain ~5-6 s. The floor at solo speed was
~5x on the gate slice (one `by decide` over 115 values: stock 5.08 s tactic + 5.04 s kernel).

## 5. Rust runtime rewrite and its speed gate

- the owner (Nov 28) asked for Lean's C/C++ runtime in Rust, lock-free, data-oriented. Delivered piece by piece as a
  drop-in static archive replacing `libleanrt.a` members (tasks, IO.Ref, RC cold path, freeing, Nat/Int ports, an
  allocator `lr-alloc` with per-check tags, kernel caches in `libleancpp.a`). Stages live in
  `/mnt/project-files/runtime-design/bin/<stage>/` with README, SHA256SUMS and `check-stage.sh`.
- **Equivalence gate for every runtime stage:** `runtime/link/test.sh 150` (heartbeats identical, `compare.py` 150
  Lean test files: 149 same, 1 nondeterministic in stock itself), differential symbol tests with mutants, stop-safety
  tests. **maxHeartbeats counts allocations**, so any allocation change must be heartbeat-neutral or it flips verdicts.
- **Speed gate:** callgrind instruction counts on `kdecide.lean`, `bench_mvars.lean`, `interp_search.lean`, same host
  and same libleanrt, A/B pairs. Accepted deltas were small (+0.27% for kernel cancel; +0.6-0.7% flagged for kcache
  tag memory). Wall-time A/B on the gate slice before adoption ("adopt on win or tie").
- Census of Mathlib oleans (416 files): pointers 51% of bytes, 63% of objects are 32 B, 83% single-parent, >= 18%
  bytes duplicated across files: input for layout ideas that were never built.
- What the runtime work actually bought: not speed, but **stoppability and memory reclaim** (see memory-reliability.md).

## 6. Rules of thumb

1. Read the server's own queue/run timings and the reaper log before attaching a profiler.
2. Profile solo and loaded; if solo matches stock, the problem is contention, not the code path.
3. "Interpretation" in Lean's profiler is mostly nested compiled work; interpreter overhead was only 0.7-1.0 s/check.
4. Any lever that changes heartbeats, recursion depth or evaluation order changes verdicts near limits: gate it on
   exact heartbeat equality, not just exit codes.
5. Measure memory cost with every speed lever (kernel cache and par-proof both looked fast and cost GBs).
6. A lever that does not move the end-to-end number under production limits does not ship, however good in isolation.

## Sources
`/mnt/project-files/profile/{profiling-report.md,allocator-research.md}`, `/mnt/project-files/leanfast/lockfree-audit.md`,
`/mnt/project-files/lockfree-review/`, `/mnt/project-files/research/ssd-cache-sota.md`,
`/mnt/project-files/runtime-design/bin/*/README.txt`; memory `leanfast-profiling.md`, `leanfast-freeing-cost.md`,
`leanfast-10x-levers.md`, `leanfast-native-tactics.md`, `leanfast-burst-scheduling.md`, `leanfast-par-proof.md`,
`leanfast-ssd-states.md`, `leanfast-rust-runtime.md`, `leanfast-lockfree-review.md`, `prior-art-turbo-lean.md`;
threads "Profile the checking server", "Redesign leanfast for lock-free throughput", "Research faster memory
allocation for Lean", "Rewrite Lean's runtime in Rust", "Research state-of-the-art SSD cache design".
