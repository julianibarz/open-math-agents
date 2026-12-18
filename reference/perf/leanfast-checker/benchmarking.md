# leanfast benchmarking: gates, trace replay, determinism, machines, numbers

**Summary.** Speed was measured by replaying a recorded trace of real swarm checks (5 min warm-up untimed, next 5 min
timed) on a reserved 16 vCPU Linux machine, stock and server alternated, gate = makespan of the checks that finished
live. Bars: 2x to switch the swarm, 10x as the optimization goal; correctness bars (0 wrong, 0 timeouts where stock
answers) came to dominate. Early Mac numbers were all invalid; the first trustworthy stock baseline was 32.80 s.

## 1. Gate definitions (the owner's decisions, Nov 28-29)

- **10x gate (goal):** a trace slice replays in <= 1/10 of stock's replay time on an already-warm server. Started as
  "10 min slice in 1 min"; the working protocol became `--warm 5 --slice 5`.
- **2x bar (switch-over):** back-to-back stock/server replays of the same slice; >= 2x end to end -> ask LtS to switch.
  LtS's own bar: >= 2x median wall on their benchmark box and 0 verdict mismatches on a held-out set they control.
- **What counts:** only checks that **finished live** (`finished_live`: ok or error). Checks killed or timed out live
  are replayed at their recorded duration (+5%, >= 10 s) as a timeout and reported separately (`killed_live`). Why:
  one abandoned 720 s `#eval` was 79% of a stock run and would hide the real speed-up. Do not add server give-up
  limits to win the gate (offered, rejected).
- **Correctness bars (from Nov 29 on, stricter over time):** 0 wrong verdicts (exit code + error positions + axioms
  line vs stock); 0 timeouts where stock answers; 0 memory-driven restarts in soak; blind held-out run (never read or
  tune on the held-out files); mutation recheck (same-name edits vs stock) after false accepts were found Nov 30.
- **Short feedback first** (the owner, Nov 28): the first number is always the short 5+5 test against the existing stock
  figure; never queue long validations ahead of it; do not rerun stock when a valid stock figure for the slice exists.

## 2. Trace record and replay

- Recorder: `leantrace.py` (Python 3.9 stdlib, launchd agent on the swarm Mac), passive and read-only toward the
  swarm; records each Lean invocation (cwd, argv, env allow-list, file bytes, dep blobs, live duration, rc).
  Live durations were 2-6x replay durations (machine overloaded live): **gate against stock replay, never against
  recorded live durations.**
- Replayer: `leanreplay.py` (`/mnt/project-files/leantrace/`, Linux mode `leanplat_linux.py`). `export` makes a
  self-contained bundle (events + blobs, a few MB); `run --bundle X --warm 5 --slice 5 --arm stock|server --map SRC=DST
  --job-mem-gb N`. Streams (agent pid + problem) are replayed in order: each entry is released when the previous one
  in its stream ends, so serial edit chains stay serial.
- Options that changed the numbers (use the same in both arms and state them in every table):
  - `--warm-kill-after 60 --warm-kill-scope all --stop-when-gate-done`: a run went from ~13 min to ~90 s.
  - `--exit-wait event` (vs `tick`, 0.25 s polling): tick added 0.53-0.75 s to a 5-entry chain in both arms. From
    Nov 29 all gate jobs use event mode; stock re-measured in event mode (34.59 s that day).
  - `--server-subcmd serve` so `status` calls are not counted as server restarts.
- Warm state (the owner, Nov 28): the 5 min warm part must build the result cache **and** the search indexes (`exact?`
  discrimination tree was 1.5 s cold per header). Compute warm-up once and hot-load it: `snapshot -o SNAPDIR` then
  `run --warm-snapshot SNAPDIR` (fresh copy of the store per run; refuses mismatched bundle/build/config). Needs
  `--ready-field indexes.ready --ready-timeout 600` or reps time out waiting for hot load (seen Dec 2).
  Until Nov 30 every official run used live warm-up in one process with a fresh store; a reused store gives
  result-cache hits and invalidates the run (rc1-g2..g4 on Nov 29).
- Key trace statistics to report: exact-repeat share r, unchanged-prefix share p, warm-header share w. Model:
  fast/stock = (1-r)[s(1-w) + (1-s)(1-p)]; 10x needs roughly r=0.2, p=0.88. Reality in production: 0 whole-file cache
  hits (722/723 texts distinct), 17% of commands reused -- the agents rarely resubmit identical text.

## 3. Determinism rules ("very important", the owner Nov 28)

1. Every timed run, both arms, inside a fixed slice of cores and memory nobody else uses; proof that the slice was
   free recorded per run (per-second idle CPU, memory, pressure, swap); run INVALID if saturated, swapping, or the
   swarm's reaper level went high. On macOS this cannot be enforced (Mac: 6 cores / 14 GB slice, still invalid:
   agents' Python processes were outside the cap).
2. So timed runs moved (Nov 29 ~05:25Z) to a dedicated 16 vCPU AMD EPYC / 64 GB Linux box lent by LtS, with no swarm
   compiles during benchmarks. Same Lean 4.33.1, same formal-conjectures commit. Server must start without lake's
   `LEAN_*` vars for replay (recorded checks carry none).
3. Stock configuration matters: on 16 vCPU, 16 jobs x 1 thread = 32.80 s, 8x2 = 33.30 s, 4x4 = 45.13 s. Use the best
   stock split as the baseline.
4. Stock drifts ~2x with load on a shared machine and ~6% day to day on the box: alternate stock/server, re-measure
   stock with every reference change (e.g. stock with FC modules present 35.61 s vs 34.59 s absent).
5. GCP VMs (n2d-16 EPYC Milan) were ~30% slower than the box (stock 41.6-43.4 s): **same-machine comparisons only**;
   gate numbers come only from the reference box unless a VM is shown equivalent. AMD GCP VMs have no perf counters
   (vPMU only on C4/C4A/M4/A4X).
6. A larger thread pool is harmful: thread_budget 64 on 16 vCPU gave 55.5 s vs 19 s (640 CPU-s for 30 CPU-s of work).
7. Wrap any multi-core box job in a lock (`flock` on a shared lock file) and run jobs through a queue
   (`boxq`) with per-job timeouts and deterministic watchdogs (cron/systemd), not LLM polling (the owner's rule).

## 4. Machines and cost (Nov 29 - Dec 7)

- Reference box (LtS's Helsinki CCX43, 16 vCPU, 64 GB): all official gate numbers. perf, valgrind, heaptrack, bpftrace,
  hyperfine installed; HW counters work (LLC/dTLB unreliable). gdb could not attach (ptrace_scope 1).
- GCP bench VMs `lf-bench-*` (n2d-16 Milan for timing/soak, c4-16 Intel for perf counters), label owner=leanfast, one
  watcher script that stops idle VMs and enforces a spend cap (hard limit $1,000 Nov 29-Dec 6; ~$554 spent by Dec 3).
  Max 3 running after Nov 30 ("kinda expensive"); paused Dec 3; 3 VMs again Dec 6-7 for the final benchmarks.
- Lessons: never auto-delete an unreachable VM (one was deleted with its disk after a forced reschedule); save
  results off-VM before any delete (lost a tactic log and three T250 halves to self-deleting VMs); a watcher that is a
  child of an interactive session dies with it (detach it or use launchd/cron); same-shape VMs in other regions are
  fine for relative A/B.

## 5. Headline numbers (5+5 slice unless stated; stock 32.80 s tick / ~34.3-35.6 s event)

| Date (UTC) | Build | Result | Notes |
|---|---|---|---|
| Nov 28 | Mac tests 4-6 | 1.49-1.77x | all invalid (load, swap) |
| Nov 29 06:43 | f9aba5f box run d | 19.00 s = 1.73x | first valid; 9 s first-wave stall |
| Nov 29 10:00 | box-m1 945db57 + runtime p0a | **11.40 s median = 2.88x** | 2x bar met; v1 10.84 / v2 11.64 / v3 11.40 |
| Nov 29 12:45 | RC1 release binary | 10.84 s = 3.03x | 24/24 identical |
| Nov 29 17:30 | rc3 event mode | 10.34 s = 3.17x (vs 32.80) | 3.35x same-mode |
| Nov 29 18:35 | kcache v1 + native tactics | 8.02 s = 4.09x | CPU -9% |
| Nov 29 23:55 | full stack (native, kcache, par-proof, trim) | 6.55 s = 5.28x | HWM 16 GB vs 13.6 |
| Nov 30 03:30 | comb6 full stack, FC present | **6.21 s = 5.73x** vs 35.61 s | p50 1.08 vs 6.86 s; best ever |
| Dec 2 00:53 | rc9s as shipped | 12.07 s = 2.84x vs 34.30 | +native 10.44 s = 3.29x |
| Dec 6 | 3 reps, n2d VMs, prod limits | rc9t 2.62x, rc9w 2.01x (42.3 s stock) | rc9w slower on short files (heartbeat charge) |

1 h slice (506-518 checks, prod memory limits, 16 vCPU / 48 GB reservation):

| Date | Arms | Makespan | p50 | p95 | Other |
|---|---|---|---|---|---|
| Dec 2 | stock / rc9s / rc9s+native | 1,469 / 1,778 / 1,830 s (0.83x) | 17.5 / 8.4 s | 418 / 286 s | prod hard limit 35 GB cut and restarted a mid-size check; it set the makespan |
| Dec 6 | stock / rc9t / rc9w (3 VMs rotated) | 2,087 / 1,839 / 1,876 s (1.13x / 1.11x) | 21.7 / 8.9 / 10.7 s | 535 / 227 / 291 s | total work 1.50x; without 5 giants 1.88x; rc9t 3/3 reps wrong on one heartbeat file |
| Dec 7 final | stock / rc9w / rc9w-lake | 1,938 / 1,881 / 1,880 s | 24.4 / 13.5 / 14.0 s | 560 / 343 / 385 s | core-s 32.8k vs 13.8k (2.4x less CPU); 0 wrong; makespan pinned by one giant timing out |

How to read these: makespan on the 1 h slice is bounded by arrival times and by the single slowest file; report total
CPU, p50, p95 and "without giants" alongside it. 10x was never reached; the 5.73x build carried experimental levers
that never shipped (see findings.md).

## Sources
Memory `leanfast-gate-definition.md`, `lean-trace-design.md`, `lean-replay-baselines.md`, `lean-replay-test6.md`,
`leanfast-warmup-requirement.md`, `leanfast-box-runs.md`, `leanfast-box-results-nov29.md`, `leanfast-burst-scheduling.md`,
`leanfast-par-proof.md`, `leanfast-gcp-bench-vms.md`, `benchmark-server.md`, `leanfast-rc9r-rc9s.md`,
`leanfast-dec6-releases.md`; `/mnt/project-files/leantrace/LINUX-BOX.md`; threads "Design trace recorder and 10x
replay", "Measure leanfast speedup vs stock", "Set up more benchmark machines".
