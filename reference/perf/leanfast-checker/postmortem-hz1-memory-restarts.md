# Postmortem: leanfast memory restarts on lts-check-hz1 (Dec 18, 2026)

Blameless. Times UTC. Written while the fix is in progress in a separate thread; this file does not describe the fix.

## Summary

On Dec 18 the leanfast server on LtS's checking host lts-check-hz1 (release 0.2.0-rc9w-lake-noret) left for a fresh
process 14 times between 10:24 and 17:28 (exit status 75, "memory"). At each exit the running checks held 0.3-0.6 GB
each by the server's own count, while the process footprint was 45-46 GB. Every exit cut the running checks, and the
same two inputs were rerun and cut again.

**No single recent change introduced this.** The failure is three old gaps that add up, all present in every release
since Dec 2, and the same failure was already seen and diagnosed in production on Dec 2. The mitigation work started
then was stopped by the Dec 3 budget pause and never resumed; the release that later shipped (rc9w) was branched
before it.

## What filled the memory

| Part | Size at the 17:xx exits | Where it came from |
|---|---|---|
| Live data on "abandoned" allocator pages | 10-16 GB (of 11-20 GB abandoned) | memory left by checks stopped for memory, which the runtime's reclaim cannot free |
| glibc malloc "used" | 19-27 GB; still 15 GB at an idle restart with nothing running | memory outside the runtime's allocator, so outside every per-check count. Most likely GMP big-number limbs; being measured by the fix thread |
| Free space inside used pages | 2-9.5 GB | fragmentation |
| Running checks, by their own count | 0.3-0.6 GB each | |

## Root cause, by part

1. **Stopped checks leave live memory behind.** leanfast runs every check as threads in one process (design decision,
   Nov 28). Stopping a check cancels its threads; the allocator's wholesale reclaim (runtime commit c18833c, Nov 29,
   thread "Rewrite Lean's runtime in Rust") frees only blocks that were single-threaded. Blocks marked
   multi-threaded (environment, info trees, task results) stay, and their pages are abandoned. reclaim8 (aa0e2c6,
   Dec 2) documented this as "not done"; reclaim10's trial deletion (a9d597d, Dec 2) was safe but freed about 0 on
   real stops, so it stayed off. Measured then: about 1.9 GB kept per heavy stop. hz1 stopped 239 checks for memory
   on Dec 18, far more than any gate run.
2. **Memory outside the per-check count.** GMP limbs and other non-Lean allocations go to glibc. The runtime thread
   built routing of GMP and C++ `new` onto the counted allocator (alloc-route, e7102de, Nov 30, stage reclaim6, noted
   "server adopts after the switch"). The next stage that shipped, reclaim8, was built on reclaim5, not reclaim6, so
   routing left the shipped line without a decision being recorded. Every later runtime (reclaim9, reclaim11, used by
   rc9w and hz1's build) lacks it. Its own test (reclaim.md section 14) used a workload with no big numbers.
3. **Blame lands on bystanders.** When most of the footprint belongs to no running check, the memory exit still names
   "the largest" running check of at least 256 MB as the driver (memory_drivers, 6122c96, Nov 30, leanfast server
   thread). A 0.4 GB check was named, struck, and with `memory_victim_answer` "retry" rerun into the next exit.

Release path to hz1: rc9w (branch point d77601a, Dec 2 08:00, before the Dec 2 memory findings) shipped Dec 6; the
lake and no-retention changes (af67f48 Dec 7, a2a58b0 Dec 12) touch no memory code. The Host thread built
0.2.0-rc9w-lake-noret on a dev VM on Dec 12 for the retention fix, outside the T250 gate, and installed it on hz1 from
the deploy kit (227b8d7) at about 01:00 Dec 18 with the kit's default limits (soft 28 / hard 34 / abort 40 GB on a
64 GB machine).

## Timeline

| When | Event |
|---|---|
| Nov 28 | One process for all checks (no per-check process to kill) |
| Nov 29 23:50 | Allocator reclaim of a stopped check: single-threaded blocks only (c18833c) |
| Nov 30 07:35 | Owner's soak bar includes ZERO memory-driven restarts |
| Nov 30 07:44 | Memory exit names "the largest" running check as driver (6122c96) |
| Nov 30 08:52 | GMP/C++ routing onto the counted allocator built (e7102de, reclaim6) |
| Dec 2 00:52 | reclaim8 built on reclaim5: routing dropped from the shipped line; multi-threaded residue listed as not done |
| Dec 2 16:36-17:40 | Same failure in production (rc9t on the swarm server): exits at 41 GB footprint with ~22 GB resident |
| Dec 2 19:30 | Diagnosed: 6-12 GB live on abandoned pages + 4-11 GB fragmentation; glibc 2 -> 8.5 GB in production |
| Dec 2-3 | Mitigation rounds rc9x, rc9y, rc9z, rc9z-owners (Codex): partial gains, regressions, none gated |
| Dec 3 16:19 | Benchmarking paused for budget; the memory work stops with it |
| Dec 6 21:15 | rc9w ships (branched Dec 2, before the findings). 21:37: ship flow = build + tests + one T250 half, 0 wrong, 0 timeouts; restarts no longer a criterion |
| Dec 12 13:10 | 0.2.0-rc9w-lake-noret built and installed on lts-check-1 (retention fix, no T250 run) |
| Dec 18 ~01:00 | hz1 installed with that release and default limits |
| Dec 18 10:24-17:28 | 14 memory exits; Host thread collects heap notes; fix thread starts 17:28 |

Whether lts-check-1 had the same exits Dec 7-15 is unknown: its logs are on the stopped VM's disk.

## Why the gates did not catch it

- **The gates were too short and started fresh.** T250 halves (50 files), H2 (250 files) and the 1 h slice each start
  a new server. The leak grows with the number of stops over hours; the Dec 6 1 h slice showed 0 restarts.
- **The leak's signature was accepted.** rc9t's and rc9w's H2 runs each had 1 idle restart (over the idle limit with
  nothing running). Idle restarts were not counted as memory restarts, but memory that stays with nothing running is
  exactly this leak.
- **The restart criterion fell out of the ship flow.** Nov 30's bar was 0 wrong, 0 timeouts where stock answers, 0
  memory restarts. The Dec 6 fast-ship flow kept the first two only.
- **A known open issue had no owner.** The Dec 2 diagnosis was recorded as "open at pause". When benchmarking resumed
  (Dec 5-6) the plan gated rc9w for speed and correctness; nobody carried the memory work, and installing on a new
  host did not check open issues.
- **Runtime stages were adopted without the server's workload.** Stage notes said "not done here: the engine
  end-to-end run and the server's workload". A feature dropped between stages (routing) was not recorded as dropped.
- **Gate inputs differ from hz1's.** T250 comes from the swarm trace; hz1 serves LtS site and batch files with many
  4-13 GB stops and big-number files.
- **No production alert on restarts.** On hz1 the exits were found by reading logs, not by an alert.

## Process changes

1. Ship gate counts memory exits per hour **including idle restarts**, over a soak long enough to stop at least 50
   checks for memory (about 6 h of replay at production limits), from one server start.
2. After that soak, drain and wait: with nothing running, footprint must return to within 2 GB of a fresh start.
   Report attributed, abandoned-live, glibc and fragmentation separately.
3. Keep a KNOWN-ISSUES list in the leanfast repo with an owner per item. Every release and every new host install
   names the open items it accepts. A pause hands each open item to a named thread.
4. A runtime stage is adopted only after an engine end-to-end run on the server's workload, and a stage note must say
   which earlier features it drops.
5. Before installing on a new host, run the gate on a sample of that host's real inputs, at its limits.
6. Every production server alerts when memory exits exceed 1 per hour.
7. A memory exit never names a check holding a small share of the footprint; it logs the unattributed share instead.

## Sources

leanfast repo (private): sched.rs `memory_drivers`, `bin/rc-p7-once-nat-kc5-reclaim11/README*.txt`, branch `runtime`
`runtime/docs/reclaim.md` sections 2, 14, 16, 18; branches rc9t, rc9w, rc9x-rc9z, rc9z-owners, noret-crash. Heap notes
and abort logs from hz1 (Dec 18). Project memory `leanfast-rc9t-rc9u.md`, `leanfast-runtime-state-dec3.md`,
`leanfast-dec6-releases.md`, `lts-checking-api.md`.
