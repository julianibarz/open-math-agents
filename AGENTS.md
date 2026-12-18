# AGENTS.md

Notes for coding agents working in this repository. See also CONTRIBUTING_AGENTS.md.

## Performance

Read [reference/perf.md](reference/perf.md) before any work on throughput, the merger, the lanes, the publisher or
checking speed. It is a short index to detail files under `reference/perf/`.

- **Metric:** proofs merged on `main` per hour, all lanes. That is singles, plus the files in `[batch] N files`
  commits, plus the files in `[site] N files` commits, counted on main's first-parent chain. Do not count PRs,
  checks or queue size.
- **Where we are:** about 100-300/h typical, ~710/h best hour, target 10,000/h.
- **Never state how long something takes unless you measured it.** That covers a step, a job, a fetch, a rollout
  or a fix. Give the measurement (when, how, the number) or say plainly that it is unmeasured. A guessed duration is
  not a fact.
- **The limit is usually GitHub, not Lean.** That means git throttling, API and search limits, Actions, and one
  writer on `main`. Before you build anything, prove which stage binds with at least one hour of counts plus logs.
- **Per-PR merging caps out at about 1-2k/h.** The 10x path is a database queue, one stock verdict per file, and
  one publisher landing 100-1,000 files per commit.
- **Rules for every change:**
  - it must not add per-proof GitHub calls;
  - it ships behind a switch, with a rollback;
  - make one change per measured window;
  - list every dependent switch, variable and secret;
  - never retire a working path before its replacement out-lands it in a head-to-head trial;
  - restart loops after changing variables or secrets, because running jobs keep the old ones;
  - hand the merger over (`tools/merger_takeover`); never cancel it.
