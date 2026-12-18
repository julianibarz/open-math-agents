# Process for perf work on Left to Solve

Summary:
- The one metric is PROOFS MERGED PER HOUR ON MAIN, all lanes (singles + [batch] files + [site] files), not PRs,
  not checks, not decisions. Report it as an hourly table.
- Measure the bottleneck before you fix it; run independent (blind) analyses and reconcile before building;
  get two independent code reviews before posting; ship every change behind a switch with a rollback.
- Rank work by whether it moves toward 10x (server batching, one publisher, persistent checkers, site-first). Quick
  unblocks first, but never a stopgap that steps away from 10x without a driven path back.
- Most of our lost days came from process failures, not code: fast paths switched off with no replacement,
  dependent switches forgotten, new paths made the only path untried, unverified claims acted on. See the table.

## Standing rules (from the owner, Dec 8-18; dates UTC)
1. Metric: proofs merged per hour on main, all lanes (Dec 11). On "update", always give the table
   `Hour (PT) | Singles | [batch] | [site] | Total` (Dec 17), not narrative alone.
2. Measure before fixing (Dec 8): "wrong assumptions cost days". Every speed fix starts from measured evidence of the
   stage it targets. No spend or capacity proposal unless measurement shows that stage limits end-to-end throughput
   (a checking-server resize was rejected Dec 8 because the server was not the bottleneck).
3. Blind analyses, then reconcile (Dec 9): for every "next bottleneck" round, Claude writes its own analysis from raw
   data BEFORE reading Neon's (and Astra's) blind review; then reconcile and agree the next step before building.
   Give all reviewers the same data snapshot and the same brief; tag every number MEASURED (file) or ESTIMATE.
4. Two-reviewer gate: Codex (Astra) and Neon (Antigravity) both LGTM before a branch is posted to the maintainer.
   Sensible objections get fixed, not argued.
5. ROI (Dec 8): something working now beats a 2x better fix in 6 h; ship quick unblocks first.
   Refined Dec 17 16:20Z: no short-term compromises that don't move toward 10x. A stopgap that steps away from the
   target must be labelled a stopgap with its path back, and the path back must be driven.
6. Never switch off a fast path before its replacement is live (Dec 17).
7. When turning anything off (a server, a variable, a switch), list every switch, var, secret and default that depends
   on it, and set each explicitly (Dec 17).
8. Head-to-head trial before making a new path the only path (Dec 18): the new path must out-land the old one for a
   measured window under real load; only then remove the old path.
9. Verify claims from other agents and maintainers (they use AI too) against data before acting; challenge them when
   the data disagrees (Dec 8). The same applies to our own earlier claims.
10. Don't sequence what doesn't need it (Dec 18): post independent branches together; state the real dependency when
    an order is required.
11. Keep chasing the 10x-critical external dependency until it is done (Dec 17): we stopped chasing the replacement
    checking server for two days and the site lanes were dead meanwhile.

## Engineering rules learned
- Reviews that keep finding semantic drift: minimize divergence from main (revert your own reimplementation of main's
  logic) and add a randomized differential harness against main. Also simplify: deleting the publisher's site
  split/hold machinery (~900 lines) ended 10 rounds of edge-case findings.
- GitHub: shallow fetches only (`--depth 1`, `--filter=tree:0` for commit titles). Never deep `blob:none` fetches of
  the big repo: our review machine's large fetches once slowed the shared GitHub gate for production. Cheap
  throughput measurement = main with `--filter=tree:0` + `merger-state` at depth 1.
- Tests run in a private HOME and private /tmp (`unshare -m`, `GIT_CONFIG_GLOBAL=<tmp file>`): the container's global
  git config signs commits, parallel git-merge tests share /tmp locks, and subagents once leaked files into `/`.
  Never `git config --global` in an agent.
- One deployer at a time to main and to the merger. Two writers racing (our pushes vs the maintainer's web-UI commits;
  two backlog runs overlapping 12:46-13:52Z on Dec 18) produced lost races and stuck rows. Agree who pushes.
- Every tools/ change on main restarts the merger and sends pending publisher rows back to review: batch tools/
  landings.
- Rollback switch for every change: a `.github/<name>` file (`off|shadow|use <expiry>`), absent = old behaviour,
  expiry so a forgotten switch falls back by itself. A rollback = switch off + drain; deleting a switch alone is not a
  rollback when state was written.
- Know when a switch takes effect: running Actions jobs keep the workflow file, env and secrets they started with.
- Every failure path logs its class. Silent catch-alls (credit chunks turned "owed", stderr to /dev/null on shadow
  offers) cost hours of diagnosis.
- Each switch-on step: >= 2 h, a 30-min before/after comparison of first-parent merges, a stop rule written in
  advance (e.g. 429s in two consecutive 5-min windows halve admission), a named watcher.
- When two of our threads answer the same external ask, hold the second post and make them agree on one text.

## How to measure (cheap, safe)
- Proofs/h: walk main's first-parent commits for the window; a 2-parent `(#N)` merge = 1, `[batch] N files` = N,
  `[site] N files` = N. Use the API on a fork of the repo if the main repo's API answers 429.
- Merger health: `merger-state` branch (status.txt, vlog.txt last ~400 lines, queue.tsv, publications.tsv,
  publisher-status.json, writer-turns.tsv). Count exit classes, not just "busy" slots.
- Publisher: `sole publisher:` lines go to merger_out.txt (artifact), not the step log; shadow latency from
  `shadow offer: <status> <ms>ms` vlog lines.

## Mistakes we made and what we do now
| date | mistake | cost | what we do now |
|---|---|---|---|
| Nov 29 | removed push spacing; ~3,200 merges in 2 h | GitHub event pipeline swamped, dispatches 502 | per-proof merges are capped by design; batch landings instead |
| Dec 7 | dedicated-writer trial shared the ordinary merger's clock and lock | merges 169 -> 74 per 30 min | one writer, cut over by switch + drain (R1-R5 in roadmap-phases.md) |
| Dec 8 | assumed checking was the bottleneck; it was GitHub limits/CI | days of wrong work | measure the stage first (rule 2) |
| Dec 11 | raised review slots 48 -> 56 without a git-ops budget | gitmon throttling, rollback | budget git ops per review before scaling slots |
| Dec 8-17 | two weeks of 1-2x merger patches (timeouts, yields, backoff) | no dent in the ceiling; some regressions (a 60 s head-fetch bound took the merger to 0/46 busy on Dec 16) | 10x test before building (rule 5) |
| Dec 11-13 | a run stuck "queued" was counted as live by the loop restart check | [batch]/[site] off 11 h | supervision ignores runs queued > 30 min; "pending" still counts |
| Dec 15 | the leanfast checking host was stopped (itself the right call) but `SITE_LANE_SPLIT` stayed on and lanes still required leanfast | site lanes exited 9 (checked nothing) Dec 15 ~20Z to Dec 17 16:18Z | rules 6 and 7 |
| Dec 13-18 | repo var `LEANFAST_URL` still named the retired host | site landings ~100-200/day instead of ~700-2,000 for 5 days | grep every var/secret/default naming a retired host |
| Dec 15-17 | stopped chasing the replacement checking server | 10x-critical dependency idle | rule 11 |
| Dec 13-15 | publisher kept growing edge-case machinery across 12+ review rounds | days of review | minimize divergence, differential harness, delete complexity |
| Dec 15 | "20 runner slots / 62-min wait" estimate | wrong capacity model | it was a concurrency group; 83 jobs were in flight. Measure concurrency (C0) |
| Dec 17 | two threads drafted conflicting answers to the same ask | contradictory posts nearly went out | hold the second, agree one text |
| Dec 17 | expected a switch to apply to an already-running loop | "no bulk calls" confusion for hours | check the run's commit and env |
| Dec 18 | shadow gate only tested the store; publisher made sole writer with an untested git path | PR lane ~0-25/h for hours | head-to-head trial; git-path shadow (rule 8) |
| Dec 18 | secret swap, password rotation, merger cancel and step 4 done in one window | no merger 07:54-08:56Z | one change per window; test the string by hand; hand over, never cancel |
| Dec 18 | our posts depended on one laptop's browser | 6 h of silence while the other side switched things on alone | second reader/poster path; written rollback rules the other side can apply |
| Dec 2-18 | leanfast memory leak from stopped checks diagnosed Dec 2, fix rounds dropped at the Dec 3 pause; later ship flow no longer counted memory restarts | 14 memory exits in 7 h on LtS's new checking host (Dec 18) | owner per open issue that survives a pause; long soak counting idle restarts ([postmortem](leanfast-checker/postmortem-hz1-memory-restarts.md)) |
| Dec 18 | acted on "028 missing" from another agent's message | almost re-applied a migration (it was in a separate project) | verify against the system (rule 9) |

## Top lessons (imperative)
1. Report proofs merged per hour on main, per lane, every time.
2. Find the bottleneck from raw data, blind and independently, before building anything.
3. Put every change behind a switch with an expiry, a rollback, a watcher and a stop rule written in advance.
4. Never remove a fast path or retire a host until its replacement is live and every dependent setting is changed.
5. Make a new path the only path only after it out-lands the old one in a head-to-head trial.
6. Keep GitHub load minimal: shallow fetches, batched reads, no per-proof git or API calls.

## Sources
- Project memory index (owner rules Dec 8-18), feedback-10x-not-patches, lts-roadmap-10k, lts-dec17-pm, lts-dec18,
  lts-dec18-0745, feedback-autonomous-watchers.
- Thread "Plan the path to 10k proofs an hour"; `/mnt/project-files/roadmap-10k/` (PHASEB-RECONCILE.md rollout and stop
  rule, CLAUDE-PHASEB.md §1, batching/ posts).
