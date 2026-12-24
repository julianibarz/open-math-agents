Implemented site-gate direct landing, default OFF, on `claude/tenx-site-gate-direct` based on `00e4e3444c1`.

Files changed:

- `.github/workflows/site-gate.yml`: pass the opt-in switch to the plan and Claims step; bypass publisher control, PG availability and admission checks only when enabled.
- `tools/site_lane.sh`: direct gate workers clear publisher-only mode and skip publisher pre-claim checks; retain the gate control and refuse no-local checks or remote waves.
- `tools/site_batch.sh`: only a direct gate worker bypasses publisher routing, entering the existing ordinary `[site]` landing path, including merger yield and push spacing.
- `tests/test_site_gate_direct.sh`: offline regression coverage without a listening server or PyYAML; exercises extracted production scripts/functions with local git fixtures and stubs.
- `NOTES.md`: changes, validation and measurement instructions.

Switches and defaults:

| Setting | Behaviour |
| --- | --- |
| `SITE_GATE_DIRECT` unset / `0` / anything except `1` | Existing publisher-only gate behaviour, including publisher control, PG and admission requirements. |
| `SITE_GATE_DIRECT=1` with `SITE_LANE_GATE=1` | Ordinary `[site]` landing even when publisher-lanes is enabled. Ordinary lanes remain unchanged. |
| `SITE_GATE_WORKERS` | Default `0`; runner limits and reserves remain enforced. |
| `.github/site-gate` | Still requires `use <future Unix expiry>` on main, checked before every claim; absent/off/expired/unreadable stops claims. |
| `SITE_REMOTE_WAVES` | Workflow remains fixed at `0`; hosted stock Lean only. Direct workers refuse remote-wave and no-local settings. |
| `SITE_GATE_BATCH_MAX` | Existing repo-variable wiring retained: default `100`, may be `200`. The existing server clamp caps larger requests at `200`, with the unchanged `8,000,000`-byte budget and whole-submission rules. No new client clamp. |

`tools/batch_lib.sh` needed no change: direct routing enters its existing push-gap/merger helpers. No receipt, signing, key, site, mirror, verdict or merger-turn implementation was changed. No live variable/control was enabled, and no repository commit, push or network access was performed. Local test fixtures create their own git history. No PR was created; an eventual `[infra]` PR requires a maintainer merge under this repository's rules.

Validation used Bash with this PATH prefix, without installations:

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

**1-worker 1-hour measurement steps for Guillaume**

1. After this patch reaches **main**, record the current variables and control-file state. Ensure no previous gate worker is still active. Set `SITE_GATE_DIRECT=1`, `SITE_GATE_WORKERS=1`, `SITE_GATE_MAX=1`, `SITE_GATE_BATCH_MAX=200`, `SITE_GATE_LANES=2`, `SITE_GATE_MIN_QUEUED=1`, and `SITE_NO_LOCAL_LEAN=0`. Keep `SITE_GATE_MINUTES` unset/default `320`. Set/verify `SITE_GATE_RUNNER_LIMIT` against the actual account limit; retain the existing reserve and lane-count/split settings. Do not inflate the runner limit to get past the reserve. Put `.github/site-gate` on main in `use <future Unix expiry>` mode covering the measurement. Publisher-lanes, PG and publisher admission need not be enabled or changed.

2. Dispatch **`batch-pr.yml` on main with `lane=gate`**, not `site-gate.yml` directly (it is reusable, and the queue authorizes its caller). Leave `pr`, `site_release` and other optional inputs empty; `dry_run=false`, `credit_only=false`:

   ```sh
   gh workflow run batch-pr.yml --repo lefttosolve2/open-math-agents --ref main -f lane=gate
   ```

   Confirm the run is named `batch-pr site lane gate`, the plan reports exactly one worker, and its runner is GitHub-hosted. Record the run ID and worker job ID. Once that worker is running, set `SITE_GATE_WORKERS=0` to prevent subsequent runs from starting workers; this does not stop the existing worker.

3. Record **T0**, the worker's Claims step start timestamp from Actions job metadata; define **T1 = T0 + 3,600 seconds**. Setup time is separate and must be recorded from the actual job timestamps, not estimated. At T1, turn `.github/site-gate` off on main (or arrange its expiry for T1 beforehand). The worker stops before its next claim; let an in-flight claim finish and report, and record the actual drain end separately. Do not set `SITE_GATE_MINUTES=60`: the workflow subtracts a 3,700-second final-claim allowance plus elapsed setup, so that setting starts no claims. If the worker fails or stops early, report the shorter observed interval rather than calling it a full hour.

4. Afterwards, save the worker's **Claims log**, for example:

   ```sh
   gh run view RUN_ID --repo lefttosolve2/open-math-agents --job WORKER_JOB_ID --log > gate-worker.log
   ```

   `gate-report.txt` is a runner-local tee file, not an uploaded artifact in this workflow. Claim stderr is buffered until the claim ends, so use each message's embedded UTC `HH:MM:SS` and the known run date (handle midnight), not the later Actions upload timestamp. Restrict events to `[T0,T1)`.

   - **Checks/h:** count `PATH (receipt N) times: wall=...` lines as timed stock-Lean check attempts; retries count separately. This is the existing timing instrumentation, not claimed files or a count inferred from batch size. State this definition: lint-only rejections and faults without timing records are not timed Lean checks. Record final verdict/fault counts separately if desired.
   - **Landed files/h:** sum `N` from `landed N files in SHA` for this worker, deduplicated by SHA. Verify those commits are on main and their changed submission files match the count; reconcile any lost-push-response/recovered landing from this worker's claim IDs before reporting a total. Do not count other lanes' commits, accepted-but-unlanded files, or previously landed files rediscovered by a claim. The ending `claim C: N files, L landed` / lane summary is a cross-check, not the hourly count.
   - For an observed interval of `seconds`, rates are `count * 3600 / seconds`; for the full 3,600-second window they equal the counts. Exclude later drain checks/landings and report them separately. Record actual claim sizes, queue/backoff time, push-gap/merger waits and failures; requesting 200 does not guarantee 200 files per claim because the byte budget and whole submissions still apply.

5. Switch back off: leave `SITE_GATE_WORKERS=0` and `.github/site-gate` off/expired until the worker drains; then set `SITE_GATE_DIRECT=0` or delete that variable. Restore the other measurement overrides to their recorded values (batch size defaults to 100). Changing a repo variable does not revoke a running worker's environment; the control file stops new claims. A future non-direct gate run again requires publisher-lanes, PG and open admission.

Open questions: confirm the real hosted-runner limit before enabling a worker; rerun the existing integration suites in an environment with localhost/process access and PyYAML; measure actual checks/h and landed files/h after deployment. No throughput number or setup/drain duration has been inferred from these offline tests.
