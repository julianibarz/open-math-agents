Implemented only round-7 P1 locally on `claude/tenx-publisher-on-fixes`; HEAD remains `fa43af45d24`.

Files changed:

- `tools/merger_loop.sh`: writes `publisher-handoff-until` only with `OMA_PUBLISHER_MIRROR=1`; removes a stale deadline at startup when unset/0. Dedicated-store startup still raises `writer-block-main`. Startup barrier cleanup still requires control OFF and no dedicated store.
- `tools/merger_spacing.sh`: enforces/expires the deadline only in mirror mode. Switch-off calls ignore stale deadlines; live control prevents shell expiry.
- `tests/test_merger_loop.sh`, `tests/test_merger_spacing.sh`, `tests/test_writer_mirror_r2.py`: cover Neon A/B/C for unset/0, stale-deadline removal/ignoring, control-ON protection, and mirror crash expiry. Updated the old Python expectation that switch-off expired the barrier.
- `NOTES.md`: this summary.

Switches/defaults: no new switches. `OMA_PUBLISHER_MIRROR` remains OFF by default. Mirror-only startup deadlines remain 330 seconds and are not renewed on restart. With the switch off, the dedicated-store barrier is released by `writer_publish.py`, without timer-based shell cleanup. `OMA_MIRROR_FINAL_CREDIT` remains OFF. `writer_publish.py` is unchanged, preserving the round-6 recovery fix.

Compared against `59ae453` using both revisions' startup/spacing code and real non-mirror publisher methods, with mocked store responses and simulated shell time: **6 lifecycle comparisons passed** (Neon A/B/C × switch unset/0). At startup the dedicated barrier is raised; after an hour of control ON followed by OFF, or after 331 seconds of legacy publisher ownership, the barrier/claims remain until publisher release. Normal-run deadline files are absent in both revisions. On restart with an old mirror deadline, `59ae453` leaves it inert; this fix removes it. Barrier/claims lifecycles match. Mirror regressions still confirm deadline creation, no restart renewal, and crash expiry with control OFF.

| Offline Python suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 32 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `run_publisher_offline.py` | 169 | 74 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_credit.py` (offline subset) | 26 | 13 | 1 |
| **Total** | **378** | **87** | **1** |

Python runs used `TMPDIR="$PWD" GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 OMA_TEST_HANDOFF_DB=0`, with `python3 -B -I`; lifecycle database tests were also disabled. The reserve suite passed after putting the already-installed GNU `date` on PATH (macOS `date` lacks `-d`). Credit ran with four socket/proxy cases excluded. The standard offline runner excluded five HTTPS-server cases.

The credit failure is unrelated to this change: `test_run_capped_also_stops_what_gnu_timeout_started` takes about 6 seconds against a <4-second assertion on this Mac. It reproduced in isolation; the tested credit implementation and test are unchanged from HEAD. Its descendant cleanup uses Linux `/proc`, unavailable here. Left outside this P1's scope.

All **4 requested merger shell suites passed**:

- `test_merger_loop.sh`: 20 startup/export cases + 3 checkpoint cases.
- `test_merger_spacing.sh`: existing spacing checks + 6 handoff cases.
- `test_merger_warm_restore.sh` and `test_pending_publish.sh`: passed.

Also attempted both additional writer shell suites: `test_writer_trial.sh` passed its trial-control checks but could not finish supervisor checks, and `test_writer_admission_shadow.sh` could not run its worker checks, because `flock` is not installed. No dependencies were installed.

Passed: shell syntax checks for changed tools/tests, in-memory compilation of the changed Python test, and `git diff --check`. All fixtures stayed inside the worktree. Disposable fixtures/logs and the generated `xcrun_db` cache were removed.

Open questions: none for P1. Offline limits: 87 PostgreSQL-dependent Python cases skipped, 9 socket/HTTPS cases excluded, and the two additional writer shell suites blocked as above; their live database phase was not run. Live PostgreSQL/GitHub/R2 integration was not exercised.

No network access, installations, repository commit/push, or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.
