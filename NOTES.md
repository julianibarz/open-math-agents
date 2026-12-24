Implemented site-gate direct landing, default OFF, on `claude/tenx-site-gate-direct` based on `00e4e3444c1`.

Files changed:

- `.github/workflows/site-gate.yml`: pass the opt-in switch to the plan and Claims step; bypass publisher control, PG availability and admission checks only when enabled.
- `tools/site_lane.sh`: direct gate workers clear publisher-only mode and skip publisher pre-claim checks; retain the gate control and refuse no-local checks or remote waves.
- `tools/site_batch.sh`: only a direct gate worker bypasses publisher routing, entering the existing ordinary `[site]` landing path, including merger yield and push spacing; re-check the gate on the final landing base before each push.
- `tests/test_site_gate_direct.sh`: offline regression coverage without a listening server or PyYAML; exercises extracted production scripts/functions with local git fixtures and stubs.
- `NOTES.md`: changes, validation and measurement instructions.

Switches and defaults:

| Setting | Behaviour |
| --- | --- |
| `SITE_GATE_DIRECT` unset / `0` / anything except `1` | Existing publisher-only gate behaviour, including publisher control, PG and admission requirements. |
| `SITE_GATE_DIRECT=1` with `SITE_LANE_GATE=1` | Ordinary `[site]` landing even when publisher-lanes is enabled. Ordinary lanes remain unchanged. |
| `SITE_GATE_WORKERS` | Default `0`; runner limits and reserves remain enforced. |
| `.github/site-gate` | Still requires `use <future Unix expiry>` on main, checked before every claim and every direct gate push; absent/off/expired/unreadable stops those actions. Unlanded files keep their place. |
| `SITE_REMOTE_WAVES` | Workflow remains fixed at `0`; hosted stock Lean only. Direct workers refuse remote-wave and no-local settings. |
| `SITE_GATE_BATCH_MAX` | Existing repo-variable wiring retained: default `100`, sized to fit a claim's checks in an hour at `LANES=2`. Larger values may leave files unchecked at the deadline (deferred, not lost). The server clamp, byte budget and whole-submission rules are unchanged. |

`tools/batch_lib.sh` needed no change: direct routing enters its existing push-gap/merger helpers. No receipt, signing, key, site, mirror, verdict or merger-turn implementation was changed. No live variable/control was enabled, and no repository commit, push or network access was performed. Local test fixtures create their own git history. No PR was created; an eventual `[infra]` PR requires a maintainer merge under this repository's rules.

Initial implementation validation used Bash with this PATH prefix, without installations:

```sh
export PATH=/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:/opt/homebrew/bin:$PATH
```

All test temporary files and logs were placed inside this worktree. Failure counts:

| Test | Before | After | Interpretation |
| --- | ---: | ---: | --- |
| `bash tests/test_site_gate_direct.sh` (new) | 18 | 0 | New tests run against exact HEAD source snapshots first: 18 expected missing-feature failures, all resolved. |
| `bash tests/test_site_gate.sh` (unchanged) | 97 | 97 | Pre-existing environmental failures; same failure labels. |
| `bash tests/test_site_lane.sh` (unchanged) | 228 | 228 | Pre-existing environmental failures; same failure labels. |
| `bash tests/test_publisher_lanes_site.sh` (unchanged) | 117 | 117 | Pre-existing environmental failures; same failure labels. |

The original suites cannot pass in this environment: the sandbox denies localhost server binding and process inspection, and the installed Python lacks PyYAML. These are not clean integration-test results. The new suite runs without those capabilities and covers OFF behaviour, direct plan/pre-claim bypass, gate controls, hosted/no-local/remote restrictions, runner caps, direct versus ordinary/publisher routing, merger yield, push gaps including `.github/lanes-push-gap`, and the existing server's 200-file/8-MB limits.

Passed: `bash -n tools/site_lane.sh tools/site_batch.sh tests/test_site_gate_direct.sh`; Bash syntax checks of all nine workflow block scripts; workflow YAML parsing with the installed Ruby Psych parser; `git diff --check`.

**Fix round after `d4c4e61`**

`tools/site_batch.sh` now calls `site_gate_on "$LIVE"` after `retip` and path reservations, immediately before each direct gate push. An absent/off/expired/unreadable switch uses the existing `lane_stopped` / cut-wave path; `land_finish` returns only unlanded files with their receipt numbers and queue positions preserved. The condition requires both gate flags to be `1`; ordinary lanes and non-direct gate routing are unchanged. The workflow restores the original 100-file/hour sizing comment and warns that larger claims may defer unchecked files at the deadline; variable wiring is unchanged. Measurement instructions below leave `SITE_GATE_BATCH_MAX` at `100`.

This round used the same GNU-tools-first PATH and worktree-local temporary fixtures, without installations or external network access. The expanded suite runs the real final push block, switch reader and return functions, with pushes stubbed. It covers switch failure on the final landing base before the first or a later push, already-landed files, cut waves, gate-on pushes and unchanged ordinary/non-direct behavior.

| Check | Before (`d4c4e61`) | After |
| --- | --- | --- |
| Expanded `bash tests/test_site_gate_direct.sh` | 11 expected regression failures against a source snapshot | Passed, 0 failures |
| `bash -n tools/site_lane.sh tools/site_batch.sh tests/test_site_gate_direct.sh` | Passed | Passed |
| All nine workflow block scripts (`bash -n`) and workflow YAML (Ruby Psych) | Passed | Passed |

The original direct suite also passed before expansion; `git diff --check` passed after the fix. The legacy `test_site_gate.sh` baseline again completed with 97 failures, with localhost binding denied and PyYAML missing. The `test_site_lane.sh` baseline was interrupted after localhost/process-access failures and BSD `sed` errors; it has no completed result this round. Those blocked suites were not rerun after the fix, and `test_publisher_lanes_site.sh` was not rerun this round. The earlier table records the initial implementation's runs, not new integration passes.

**1-worker 1-hour measurement steps for Guillaume**

1. After this patch reaches **main**, record the current variables and control-file state. Ensure no previous gate worker is still active. Set `SITE_GATE_DIRECT=1`, `SITE_GATE_WORKERS=1`, `SITE_GATE_MAX=1`, `SITE_GATE_LANES=2`, `SITE_GATE_MIN_QUEUED=1`, and `SITE_NO_LOCAL_LEAN=0`. Leave `SITE_GATE_BATCH_MAX` at `100`. Keep `SITE_GATE_MINUTES` unset/default `320`. Set/verify `SITE_GATE_RUNNER_LIMIT` against the actual account limit; retain the existing reserve and lane-count/split settings. Do not inflate the runner limit to get past the reserve. Put `.github/site-gate` on main in `use <future Unix expiry>` mode covering the measurement. Publisher-lanes, PG and publisher admission need not be enabled or changed.

2. Dispatch **`batch-pr.yml` on main with `lane=gate`**, not `site-gate.yml` directly (it is reusable, and the queue authorizes its caller). Leave `pr`, `site_release` and other optional inputs empty; `dry_run=false`, `credit_only=false`:

   ```sh
   gh workflow run batch-pr.yml --repo lefttosolve2/open-math-agents --ref main -f lane=gate
   ```

   Confirm the run is named `batch-pr site lane gate`, the plan reports exactly one worker, and its runner is GitHub-hosted. Record the run ID and worker job ID. Once that worker is running, set `SITE_GATE_WORKERS=0` to prevent subsequent runs from starting workers; this does not stop the existing worker.

3. Record **T0**, the worker's Claims step start timestamp from Actions job metadata; define **T1 = T0 + 3,600 seconds**. Setup time is separate and must be recorded from the actual job timestamps, not estimated. At T1, turn `.github/site-gate` off on main (or arrange its expiry for T1 beforehand). The worker stops before its next claim and re-checks the switch before each direct push; let an in-flight claim finish its checks and report, returning unlanded files in place, and record the actual drain end separately. Do not set `SITE_GATE_MINUTES=60`: the workflow subtracts a 3,700-second final-claim allowance plus elapsed setup, so that setting starts no claims. If the worker fails or stops early, report the shorter observed interval rather than calling it a full hour.

4. Afterwards, save the worker's **Claims log**, for example:

   ```sh
   gh run view RUN_ID --repo lefttosolve2/open-math-agents --job WORKER_JOB_ID --log > gate-worker.log
   ```

   `gate-report.txt` is a runner-local tee file, not an uploaded artifact in this workflow. Claim stderr is buffered until the claim ends, so use each message's embedded UTC `HH:MM:SS` and the known run date (handle midnight), not the later Actions upload timestamp. Restrict events to `[T0,T1)`.

   - **Checks/h:** count `PATH (receipt N) times: wall=...` lines as timed stock-Lean check attempts; retries count separately. This is the existing timing instrumentation, not claimed files or a count inferred from batch size. State this definition: lint-only rejections and faults without timing records are not timed Lean checks. Record final verdict/fault counts separately if desired.
   - **Landed files/h:** sum `N` from `landed N files in SHA` for this worker, deduplicated by SHA. Verify those commits are on main and their changed submission files match the count; reconcile any lost-push-response/recovered landing from this worker's claim IDs before reporting a total. Do not count other lanes' commits, accepted-but-unlanded files, or previously landed files rediscovered by a claim. The ending `claim C: N files, L landed` / lane summary is a cross-check, not the hourly count.
   - For an observed interval of `seconds`, rates are `count * 3600 / seconds`; for the full 3,600-second window they equal the counts. Exclude later drain checks/landings and report them separately. Record actual claim sizes, queue/backoff time, push-gap/merger waits and failures; the claim cap is soft because the byte budget and whole submissions still apply.

5. Switch back off: leave `SITE_GATE_WORKERS=0` and `.github/site-gate` off/expired until the worker drains; then set `SITE_GATE_DIRECT=0` or delete that variable. Restore the other measurement overrides to their recorded values (batch size defaults to 100). Changing a repo variable does not revoke a running worker's environment; the control file stops new claims and direct gate pushes. A future non-direct gate run again requires publisher-lanes, PG and open admission.

Open questions: confirm the real hosted-runner limit before enabling a worker; rerun the existing integration suites in an environment with localhost/process access and PyYAML; measure actual checks/h and landed files/h after deployment. No throughput number or setup/drain duration has been inferred from these offline tests.
