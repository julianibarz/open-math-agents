# Performance reference (read before any throughput or checker work)

This is the index to everything learned about Left to Solve (LtS) throughput from Nov 28 to Dec 18, 2026, across
about 40 work threads, ~30 merger patches, the Phase B/C rollout and the leanfast checking server. Read this page
first (about 5 minutes). Then open only the topic files you need. Each one starts with a short summary.

## The metric

**Proofs merged on `main` per hour, all lanes**: single-PR merges, plus the files in `[batch] N files` commits,
plus the files in `[site] N files` commits, counted on main's first-parent chain. Do not count PRs, checks,
decisions or queue size. Report it as an hourly table (singles / [batch] / [site] / total). How to count:
[perf/pipeline-overview.md](perf/pipeline-overview.md#5).

Reference points:
- Best hour: ~710 proofs/h (Dec 11-12).
- Best day: ~449/h.
- Typical in mid-December: 100-300/h.
- Target: 10,000/h.

## The lessons that matter most

1. **The bottleneck has almost never been Lean checking.** It has been GitHub (git transport throttling, search and
   REST limits, Actions behaviour) and one-writer contention on `main`. Check the GitHub signals before blaming
   anything else ([perf/github-limits.md](perf/github-limits.md), section 9).
2. **One PR, check job or merge commit per proof caps out at about 1-2k proofs/h**, whatever you tune. 10k/h needs
   these together ([perf/architecture-10x.md](perf/architecture-10x.md)):
   - a database queue as the record;
   - one stock-Lean verdict per file;
   - one publisher landing 100-1,000 files per commit.
3. **Measure before you build.** Use at least 1-2 full hours of main's first-parent counts plus the logs. Short
   windows gave wrong headlines more than once. Have two independent analyses (blind), then reconcile.
4. **Every change must lower per-proof GitHub I/O, or at least not raise it.** Faster paths that made more git calls
   caused the Dec 11 gitmon rollback, the Dec 16 head-fetch-bound regression and the Dec 18 publisher stall.
5. **Never switch off a working path before its replacement out-lands it** in a head-to-head trial. A shadow run
   that tests one component is not that trial.
6. **When you turn anything off, list every switch, variable and secret that depends on it.** On Dec 15-17 the site
   lanes were dead for ~44 h because `SITE_LANE_SPLIT` still pointed at a stopped server.
7. **One change per window, with the rollback written first.** Leave an hour of before/after numbers per change.
   About 20 unmeasured changes on Dec 12-14 left two drops unexplained.
8. **Running jobs keep the scripts, variables and secrets they started with.** Restart loops after changing
   them. Hand the merger over through `tools/merger_takeover`; never cancel it, because a cancel skips the drain
   and the saves.
9. **Measure the real distribution before adding any bound or throttle.** Heads are 15-62 MB, so a 60 s fetch
   bound or a 35 s publisher fetch limit turns throttling into a stall.
10. **The leanfast checker is fast enough.** It gave 2-3x on shipped builds, 2.4x less CPU and 0 wrong verdicts in
    production. Keep it for batch checking, but don't expect checker work to move landings.

11. **Start every 10x round from a blank slate: ask which constraint can be dropped.** For two weeks we optimized
    GitHub landings while treating three things as fixed: stock CI as the verdict authority, `main` as the system of
    record, and credit waiting on a landing. Our 10x plan still had the publisher land on GitHub before credit. On
    Dec 18 the maintainer proposed dropping those constraints instead. In that design hz1's verdict is final, a ledger
    and signed receipt credit at once, `main` becomes a bulk mirror and PRs close in bulk, so GitHub leaves the
    critical path. Before tuning a stage, list its constraints. Ask the owner which ones are truly required, and
    design without the rest.

## Topic files

| File | Read it when |
|---|---|
| [perf/process.md](perf/process.md) | always: the working rules and the "mistakes we made" table |
| [perf/pipeline-overview.md](perf/pipeline-overview.md) | you need the map: three roads to main, stages, knobs, where to measure, how to count |
| [perf/github-limits.md](perf/github-limits.md) | anything touches GitHub: every limit hit, its symptoms, the workarounds, a don't-list |
| [perf/merger.md](perf/merger.md) | you touch `merger_loop.sh` / `verdict_one.sh` / `git_merge.sh`: model, fixes, regressions, why it caps out |
| [perf/lanes.md](perf/lanes.md) | you touch the batch-pr loop or the site lanes: yield caps, land mode, outages |
| [perf/architecture-10x.md](perf/architecture-10x.md) | you work on the 10x path, as an index: [roadmap-phases](perf/architecture-10x/roadmap-phases.md), [batching](perf/architecture-10x/batching.md), [switch-on Dec 18](perf/architecture-10x/switch-on-dec18.md) |
| [perf/leanfast-checker.md](perf/leanfast-checker.md) | you work on checking speed: index of [benchmarking](perf/leanfast-checker/benchmarking.md), [findings](perf/leanfast-checker/findings.md), [memory and reliability](perf/leanfast-checker/memory-reliability.md), [releases](perf/leanfast-checker/releases.md), [LtS integration](perf/leanfast-checker/lts-integration.md), [hz1 memory-restart postmortem](perf/leanfast-checker/postmortem-hz1-memory-restarts.md) |
| [perf/history-dec05-10.md](perf/history-dec05-10.md) | you want the early timeline, Dec 5-10 |
| [perf/history-dec08-18.md](perf/history-dec08-18.md) | you need to judge whether an hour is normal: hourly numbers, each with its cause |
| [perf/commit-index.md](perf/commit-index.md) | you want the commit behind a behaviour, or to check whether an idea was already tried and reverted |
| [perf/independent/codex-lessons.md](perf/independent/codex-lessons.md), [neon-lessons.md](perf/independent/neon-lessons.md) | you want a second opinion: two syntheses written blind by Codex and Gemini from the same 30 days |

## Before you ship a perf change (checklist)

- [ ] The bottleneck you target is named from measured data. Link the numbers.
- [ ] Per-proof GitHub calls (git, REST, GraphQL, search) go down or stay the same. Say how many.
- [ ] Two independent reviews agree.
- [ ] The change sits behind a switch, with a rollback you have tested.
- [ ] Every dependent switch, variable and secret is listed.
- [ ] A before/after window is planned (at least 1 h), with no other change in that window.
- [ ] If it replaces a path: a head-to-head trial is planned, and the old path stays on until the new one out-lands it.

These files are a snapshot as of Dec 18, 2026. Code references move, so check them against current `main`. When
you learn something new, add it to the right topic file and keep this index short.
