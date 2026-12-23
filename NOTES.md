Implemented all six publisher-ON fixes locally on `claude/tenx-publisher-on-fixes`, HEAD `59ae453ae54`.

- Recovery can bootstrap an empty checkout without a fresh mirror. A persistent 330-second handoff deadline lets ordinary writers resume after control removal, including runner death or unavailable mirror/store. Recovery cannot renew that deadline or fence main after handoff; staged credit evidence remains available for later reconciliation.
- Stale or missing pull refs hold only the affected PR/batch rows. Live eligibility is read again on subsequent turns; held rows are excluded from the rebuilt turn without being returned to review. Other PRs and site rows proceed.
- Lane packs upload to the publisher inbox before admission. R2 uploads use the AWS S3 CLI, followed by a checksum-verified readback. Failed upload/readback leaves the request unchanged. Explicit shared/local inboxes also work; a private spool alone cannot admit work.
- New lane journals carry `push_confirmed_main` on the existing receipt ref, published atomically with main. Restart replays that remote journal even after SQLite loss and a later main advance. Unpublished plans and ancestry alone remain insufficient evidence.
- Batch/site landing checks use the real `lint.py --base-paths` policy against the sparse main tree and preceding landing files. Already-proved hits return the row through the normal `already-proved <path>` outcome; existing-file/shorter-proof exemptions remain.
- Publication-tip reads use three bounded Git attempts with jitter, then authenticated REST ref reads, including main. Mirror-mode backoff is capped at 30 seconds plus up to six seconds of jitter, and successful observations clear the persisted backoff.

Files changed:

- Runtime: `tools/writer_publish.py`, `tools/writer_mirror.py`, `tools/writer_handoff.py`, `tools/writer_finalize.py`, `tools/group_receipt.py`, `tools/merger_spacing.sh`.
- Tests: `tests/test_writer_mirror.py`, `tests/test_writer_mirror_r2.py`, `tests/test_writer_handoff.py`, `tests/test_writer_finalize.py`, new `tests/test_writer_publish_on.py`.
- Summary: `NOTES.md`.

Switches/defaults: all new runtime behavior remains behind `OMA_PUBLISHER_MIRROR=1`, OFF by default. Existing `OMA_MIRROR_FINAL_CREDIT` reporting gate is unchanged and OFF by default. No new enable switch. Legacy publication reads, receipt serialization and lane behavior retain their OFF paths.

R2 configuration: `OMA_LANE_OBJECT_DIR` is the producer spool; `OMA_LANE_OBJECT_URL` must point to the readable inbox prefix. HTTPS inboxes additionally require `OMA_LANE_OBJECT_ENDPOINT`, `OMA_LANE_OBJECT_BUCKET`, standard AWS credentials and the AWS CLI. `OMA_LANE_OBJECT_PREFIX` defaults to `publisher-inbox`. An explicit local/file URL supports shared storage and offline testing.

Offline Python results:

| Suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 20 | 0 | 0 |
| `test_writer_mirror_r2.py` | 68 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 31 | 0 | 0 |
| `test_writer_publish_on.py` | 6 | 0 | 0 |
| `run_publisher_offline.py` default suites | 169 | 74 | 0 |
| Additional credit/reserve/publisher E2E suites | 31 | 16 | 1 |
| **Total** | **364** | **90** | **1** |

The default runner covers publish, widen, admission, publication guard, recheck and group receipt tests. Its five HTTPS-server tests were excluded. The additional run excluded two socket/proxy tests and used the already-installed GNU coreutils. Database-dependent cases skipped because no PostgreSQL fixture/psql is available. The sole remaining failure is unchanged `test_writer_credit.DurableCreditTest.test_run_capped_also_stops_what_gnu_timeout_started`: approximately six seconds against a less-than-four-second limit. Initial extra-run socket binds were refused by the sandbox; the final run excludes them. Using GNU date resolved the initial reserve-test failure.

The five targeted suites used `TMPDIR="$PWD" GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 python3 -B -I tests/<suite>.py`. The default publisher runner used the same environment. Targeted total: **164 passed, none skipped or failed**.

Shell/static checks: `test_merger_spacing.sh`, `test_pending_publish.sh`, `bash -n tools/merger_spacing.sh`, Python syntax checks for all ten changed Python files, and `git diff --check` passed. Three shell suites (`test_publisher_shadow.sh`, `test_writer_trial.sh`, `test_writer_admission_shadow.sh`) were blocked by missing `flock`. `test_publisher_lanes.sh` was stopped after its GNU `sed -i` dependency failed on BSD sed. Publisher batch/site HTTP suites and the PostgreSQL migration suite were not run under the offline/tool constraints.

Open questions/limits: production R2 configuration and AWS CLI availability need deployment validation; live GitHub/R2/PostgreSQL integration was not exercised. Historical receipts with neither the new atomic confirmation field nor a surviving exact confirmation remain held; ancestry is not substituted for lost evidence.

No external network access, installations, worktree commit or push. Tests used disposable local Git fixtures. An eventual `[infra]` PR requires maintainer/manual merge.
