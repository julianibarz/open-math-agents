# leanfast: the fast Lean checking server (Nov 28 - Dec 16, 2026)

**Summary.** leanfast is a single-process Rust server (`leanfastd` + thin client `leanfast`) that embeds Lean 4.33.1's
elaborator, keeps Mathlib and header states warm, caches results, and polices memory per check. On the fixed 5+5 min
trace slice it reached 2.88x (Nov 29), 5.73x with every experimental lever on (Nov 30), and 2.0-2.8x for the shipped
builds (Dec 2-6); on a 1 h slice the shipped build used ~2.4x less CPU and halved p50 latency, but makespan gained only
~3-13% because one giant file pins it. It served the swarm from Nov 30 and LtS's checking API (lts-check-1) from Dec 5
to Dec 15, with 0 known wrong verdicts in production. The biggest lesson for LtS: **the checker was never LtS's
throughput bottleneck** -- imports/lake builds, GitHub, and the merger were.

Read the sub-files for detail:

| File | What is in it |
|---|---|
| [leanfast-checker/benchmarking.md](leanfast-checker/benchmarking.md) | Gate definitions (2x / 10x, 0 wrong, 0 timeouts where stock answers), trace record/replay, warm-up, determinism rules, machines, every headline number |
| [leanfast-checker/findings.md](leanfast-checker/findings.md) | Profiling results and every speed lever tried: what worked, what failed and why |
| [leanfast-checker/memory-reliability.md](leanfast-checker/memory-reliability.md) | Soak / held-out gates, memory limits and runaway checks, cancellation, giant files, scheduler stack overflow, recursion-depth verdicts, correctness bugs |
| [leanfast-checker/releases.md](leanfast-checker/releases.md) | Release candidates rc1..rc9w and variants, ship flow, rollback, production stats, lake serving, options/no-retention |
| [leanfast-checker/lts-integration.md](leanfast-checker/lts-integration.md) | lts-check-1, shadow/parity, why it was switched off Dec 15, and the "checker was not the bottleneck" lesson |
| [leanfast-checker/postmortem-hz1-memory-restarts.md](leanfast-checker/postmortem-hz1-memory-restarts.md) | Dec 18 postmortem: 14 memory exits on lts-check-hz1, the three old gaps behind them, why no gate caught them |

## Architecture in one paragraph

One process (the owner's decision, Nov 28): sockets, caches, scheduling, Lean's elaborator on a thread pool, and a
patched/partly-Rust Lean runtime, all sharing one loaded Mathlib environment. Paths for a request: whole-file result
cache (BLAKE3 of bytes + toolchain + deps + options) -> warm header state + per-command reuse -> full elaboration in
the engine. There is **no fallback to stock Lean, ever** (the owner, Nov 28): memory stops answer "killed" (exit 137),
engine declines run isolated in-server, a down server makes the client wait and resend. Memory is policed by the
server itself (idle / soft / hard / abort limits, per-check live bytes from the Rust allocator `lr-alloc`), with a kill
ladder: cooperative cancel -> give up the thread -> watchdog restart. Code: the private leanfast repo
(`host/`, `rust/`, `embed/`, `runtime/`, `linux/`, `tests/`); a public snapshot repo (leanfast-public).

## Timeline (UTC)

| Date | Event |
|---|---|
| Nov 28 | Trace recorder on the swarm Mac; phase-0 then v2/v3 design (one process, Rust kernel ideas); first stock replay baselines; Mac tests 1.49-1.77x, all invalid (noisy shared Mac) |
| Nov 29 ~05:30 | Timed benchmarks moved to a dedicated 16 vCPU Linux box; stock baseline 32.80 s (5+5 slice) |
| Nov 29 ~07:00 | 16-way "first-wave stall" diagnosed: Lean task manager notify_all herd (120-160k ctx switches/s) |
| Nov 29 10:00 | **2x bar met: 2.88x** (median 11.40 s), after fixing an index-priming deadlock and pre-building the `exact?` index |
| Nov 29 11:30 | First blind held-out run (H2) FAILS: 11 memory restarts, leanfast walls 3x stock |
| Nov 29 12:45 | Native Mathlib tactic code measured: only 1.23-1.36x on tactic-heavy files (not 2x) |
| Nov 29 23:55 | Full experimental stack (native + kernel cache + par-proof) 5.28x |
| Nov 30 03:30 | **Best official: 5.73x** (6.21 s vs stock 35.61 s), all experimental levers on |
| Nov 30 08:30 | External correctness issues (stale replay, stale keys) -> false accepts found and fixed; mutation recheck added to the gate |
| Nov 30 18:30 | rc9n passes soak gate (0 wrong, 0 timeouts where stock answers, 0 memory restarts) |
| Nov 30 22:04 | **Swarm switched to leanfast** (rc9n on the swarm's Lean server) |
| Dec 1-2 | rc9p/rc9r/rc9t in prod: median 2 s, p90 3-5 s per check; #eval cancel, memory reclaim, heartbeat-charge fixes |
| Dec 2 | Shipped-build benchmark: 5+5 slice 2.84x; 1 h slice 0.83x makespan under prod memory limits (cut/retry of a giant) |
| Dec 3 16:19 | Benchmarking paused for budget |
| Dec 5 | lts-check-1 (HTTPS checking API for lefttosolve.com) live on leanfast rc9t |
| Dec 6 | rc9w shipped (0 wrong; rc9t had a heartbeat-flip false accept); 1 h slice 1.13x makespan / 1.50x total work; lf-sched stack overflow fixed |
| Dec 7 | Lake-serve, no-retention, giant-file branches; giant-stack2 published and withdrawn in 4 min; 1 h slice final (2.4x less CPU) |
| Dec 12 | no_retention leak (crash copies) fixed; result-cache off switch |
| Dec 15 16:02 | lts-check-1 stopped (the owner stopped paying; LtS turned off every leanfast path) |
| Dec 16 | Parity watcher unloaded; leanfast's future home is LtS's own infra |
| Dec 18 | lts-check-hz1 (LtS's host) on 0.2.0-rc9w-lake-noret: 14 memory exits in 7 h from memory left by stopped checks and glibc memory outside per-check counts, known since Dec 2 and unowned since the Dec 3 pause ([postmortem](leanfast-checker/postmortem-hz1-memory-restarts.md)) |

## Top lessons (details and evidence in the sub-files)

1. **Measure the whole pipeline before optimizing the checker.** In LtS, import builds (28,057 s build vs 4,151 s
   Lean on 300 cold files), a global build lock, GitHub rate limits and the merger bounded throughput; the checker
   was ~half idle.
2. **Gate on a fixed, replayed trace with a valid reserved machine**, stock and server alternated, warm state built
   from the preceding trace window. Any other number (Mac, loaded VM, live durations) was noise.
3. **Correctness gates beat speed gates**: 0 wrong, 0 timeouts where stock answers, blind held-out set, mutation
   recheck of same-name edits. Speed levers that changed verdict margins (heartbeats) were bugs, not wins.
4. **Memory, not CPU, was the production problem.** Count real resident memory per check from the allocator, cut the
   grower not the neighbour, reclaim what cancelled checks leave, and never let a cancelled thread keep running.
5. **Most speed came from not doing work** (warm header, no import, result cache, prebuilt indexes); per-tactic tricks
   (native code, decl/kernel caches, instance cache, LAS scheduling) gave 0-25% each and several were dropped.
6. **One giant file sets the makespan.** Report p50/p95, total CPU and "without giants" next to makespan.
7. **Publish = deploy** once a consumer auto-installs; only publish fully gated releases and keep a one-command rollback.
8. **Short gates from a fresh server miss slow leaks.** Soak for hours at production limits, count idle restarts as
   memory restarts, check that memory returns to baseline once idle, and give every known open issue an owner that
   survives a pause (Dec 18 postmortem).

## Sources

Threads: "Measure leanfast speedup vs stock", "Design trace recorder and 10x replay", "Rewrite Lean's runtime in
Rust", "Profile the checking server", "Redesign leanfast for lock-free throughput", "Research faster memory allocation
for Lean", "Research state-of-the-art SSD cache design", "Research agent swarms for code optimization", "Set up more
benchmark machines", "Make leanfast handle giant files faster", "Serve lake build compiles through leanfast", "Fix
leanfast scheduler stack overflow", "Upstream per-request options and no-retention mode", "Return real verdicts for
recursion-depth errors", "Profile the Lean check queue", "Ship check.sh parity checks on lts-check-1". Project memory
`leanfast-*.md`, `lean-replay-*.md`, `lts-parity-server.md`, `lts-checking-api.md`. Files under
`/mnt/project-files/{profile,leantrace,runtime-design,research,lockfree-review,sched-stack}/`.
