# leanfast and Left to Solve: lts-check-1, shadow parity, switch-off, and the bottleneck lesson

**Summary.** From Dec 5 to Dec 15 leanfast answered "does this Lean file compile" for lefttosolve.com through an HTTPS
checking API on a dedicated 16 vCPU / 64 GB GCP VM (lts-check-1). It delivered correct verdicts (official rejects,
parity with main's check.sh, 0 known wrong answers) but it was **never the binding constraint on LtS throughput**:
import builds, a global build lock, GitHub API limits, and the merger were. It was stopped Dec 15 16:02Z when the owner
stopped paying for it; LtS turned off every path that called it, and leanfast's future home is LtS's own infra.

## 1. What lts-check-1 was

- Gateway `lts-api` (Rust axum + SQLite) in front of `leanfastd`: `POST /v1/batches` -> 202, per-file results,
  long-poll `GET /v1/batches/{id}/events?after=N&wait=30`, HMAC auth both ways, per-key caps, `/v1/capacity`.
  Callers were GitHub-hosted runners (repo vars `LEANFAST_URL`, `SITE_REMOTE_WAVES`, `BATCH_REMOTE`,
  `LEANFAST_SHADOW`; client `tools/leanfast.py` in open-math-agents).
- Scope (the owner, Dec 5): the server only answers compile/no-compile; **rejected = genuine Lean error only**, anything
  else (timeout, kill, server error, missing import) = fault, which LtS re-checks officially. Limits >= CI
  (6 GB / 1,800 s per file, 1,200 s module build).
- `lts-check` wrapper: syncs main every 2 min, lake-builds imported OMAStatements/OMAReductions modules on demand in
  a sandbox, runs main's `tools/lint.py` like check.sh, then the leanfast client. Later (parity r6, Dec 6) it also ran
  the shortest-proof, guard and axiom checks pinned to the commit's snapshot, so a server accept matched check.sh.
- Retention (LtS's rule): erase file contents at final state, keep only sha256 + verdict + log.
- Security issues were found and fixed privately (red-team reviews, Dec 5 and Dec 12); details are not in this repo.

## 2. Throughput on lts-check-1: where the time really went

| Date | Observation | Number |
|---|---|---|
| Dec 5 | Global lock around `lake build` (even a no-op build 4.5 s) | 60-150 files/h with CPU 93% idle |
| Dec 5 | Fix: skip lock + lake when all imports have `.olean`+`.trace`; union builds for waiters | built imports 1-5 s |
| Dec 5 | Load test, 300 real files, 9 workers, cold imports | 294 files/h, p50 91 s, p95 228 s; **build 28,057 s vs Lean 4,151 s** |
| Dec 5 | Same, warm imports | ~1,205 files/h (755/h end to end), p50 4.1 s, p95 55 s |
| Dec 5-7 | Prebuild of ~61k statement/reduction modules (idle priority, yields to checks) | ~27 h of CPU on one box; helper on a swarm machine caused a global OOM there (rule: nothing of ours on swarm machines) |
| Dec 6 | Shadow run, 350 jobs | 311 acc / 33 rej / 5 faults, p50 65 s, p95 316 s, leanfastd peak 48 GB of 50 GB cap |
| Dec 6 | machine inventory | lts-check-1 49% mean busy |
| Dec 9 | `BATCH_REMOTE=1` (batch-check asks our server) | net loss: 93.5% of server time spent on jobs the runners had already abandoned; merger then saturated |
| Dec 15 | lifetime totals at stop | 9,232 jobs done, 202 failed, 164 cancelled |

the owner's rule after Dec 8: **no resize or second checking VM unless timing logs show the server as the measured
limiting stage.** The Dec 9-11 bottleneck rounds (two blind independent analyses, reconciled) found the binding
stages were the merger (push pacing, group publication, refs fetches, slot-refresh disk deadlock), GitHub secondary
rate limits ("gitmon fail-fast:network"), filing-order deferrals of [batch]/[site] PRs, and check-proof runs GitHub
never created for most fork PRs. None was the Lean checker. See the merger / queue topic files for those fixes.

## 3. Shadow and parity

- Shadow mode: a separate shadow key whose batches skip the "already proved" shortest-proof check; results carry
  `shadow: true`, `parity: "shadow"`. An LtS workflow (`.github/workflows/leanfast-shadow-live.yml`,
  `tools/leanfast_shadow_live.py`, off switch `LEANFAST_SHADOW=off`) sent merged proofs from main to it.
  Lessons from building it: GitHub cron on a very busy repo almost never fires (use `workflow_run` triggers); history
  walks on a huge repo take minutes (use depth-1 tip + cursor); every network step needs an absolute deadline.
- Parity: the server only accepts if main's current `check.sh` sha is on its reviewed list (`parity_checksh`); a Mac
  watcher flagged new check.sh versions for review. Review rule: server accepts must never differ from CI; extra
  faults are fine.
- "14 false accepts" in shadow #2 turned out to be none: 5 never CI-checked, 8 later accepted or already proved, 1
  missing audit (later added to the wrapper). Always classify a "false accept" against CI's final record before
  calling it a checker bug.
- Recheck of all 85,250 merged files with an updated guard (Dec 10-13, two spot VMs, ~$130): 85,202 accepted, 0 guard
  rejects; the 48 others were main drift (21 broken imports, 17 compile under today's options, 8 newer lint, 2 too
  slow). Rerun timeouts alone at low load before calling them failures (196 of 198 passed).

## 4. Why it was switched off (Dec 15)

- Dec 13: the owner decided to stop paying for lts-check-1 on Tue Dec 15 and to move it onto LtS-paid infrastructure.
  Migration options (GCP image share, LtS's dedicated box, a Hugging Face Space) were prepared; LtS chose differently
  twice, so nothing was live on their side by the deadline.
- Dec 15 16:02Z: VM stopped (not deleted; disk, snapshot and scrubbed image kept). 16:28Z LtS set
  `SITE_REMOTE_WAVES=0`, `BATCH_REMOTE=0`, `LEANFAST_SHADOW=off`: no path calls leanfast. Dec 16: the owner chose to keep
  it off and unload the parity watcher.
- Dec 17-18: a published deploy kit (leanfast-public `deploy-kit/`) was installed on an LtS-owned
  dedicated server (after this topic's window; see the checking-API memory). An HF Space needs `unshare`/userns for
  the sandbox and refuses swap: not a drop-in home.
- Cost context: lts-check-1 was an on-demand n2d-16; total project infra was ~$92-150/day in early December.

## 5. Lessons for LtS throughput work

1. **Profile the whole request path first.** Import/lake builds cost 7x the Lean check on cold files; a global build
   lock capped the server at 60-150 files/h while CPU sat 93% idle. Prebuild dependencies off the request path.
2. **A faster checker does not raise merged proofs/hour** when the merger, GitHub API limits or filing order bind.
   Count proofs merged per hour on main (singles + [batch] files + [site] files), not checker latency.
3. **Remote checking can be a net loss:** runners that time out and abandon jobs leave the server doing dead work
   (93.5% in the Dec 9 trial). Cancel on client give-up, cap open jobs per key, and measure useful-work share.
4. **Capacity is not the answer by default:** add machines only when timing logs show the server is the limiting stage.
5. **Every production change needs a rollback switch and a measure window**, and only one deployer at a time per box.
6. **Keep the service portable**: a checker tied to one paid VM disappeared the day billing stopped. Ship an install
   kit and a from-scratch bootstrap early.

## Sources
Memory `lts-checking-api.md`, `lts-parity-server.md`, `lts-shadow-live.md`, `lts-bottleneck-dec10.md`,
`lts-unblock-dec8.md`, `lts-dec15.md`, `machine-consolidation.md`; threads "Ship check.sh parity checks on lts-check-1",
"Profile the Lean check queue", "Return real verdicts for recursion-depth errors"; LtS tree `/tmp/c1e`
(`tools/leanfast.py`, `tools/leanfast_shadow_live.py`, `.github/workflows/leanfast-shadow-live.yml`, `tools/site_batch_remote.sh`).
