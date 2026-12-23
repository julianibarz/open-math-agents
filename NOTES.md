Fixed only the round-4 P1 locally on `claude/tenx-proofs-shard-publisher`; HEAD remains `76433704d435399e84963e8f772d7162c249e5e1`. No network, installations, worktree commit/push, or PR creation. Git tests used disposable local repositories and file-only fixture commits/pushes.

Files changed:

- `tools/writer_publish.py`: removed the sharding override that discarded `--depth`. Non-mirror fetches again honor every caller's depth: observation, PR heads and OWNER default to 1; `landed()` keeps 512/2048 with its existing 25/60-second caps. No `--unshallow`. This is the only production-code change.
- `tests/test_writer_shard_credit.py`: added the shallow-at-c9, PR-forked-at-c2 external-merge regression. Observation, PR and OWNER fetches finish with `cat-file -e c0` failing. A selected landing's immediate parents can be fetched at depth 2 without acquiring c0. The existing publication regression still settles the newly landed row while holding an older row without local evidence.
- `tests/test_writer_shard_publish.py`: checks PR/OWNER depth 1, both recovery caps, and expanded switch-off fetch comparisons against `5cb9ea8`.
- `NOTES.md`: this summary.

Credit readiness remains unchanged from round 3: missing local parent/ancestor evidence holds only that row; it does not block publication or other credits. No historical fetch was added to credit processing. The regression's explicit parent repair fetches only the selected commit at depth 2.

Switches/defaults: only exact `OMA_PROOFS_SHARDED=1` enables the existing sharded path; unset, `0`, and other values are OFF. `OMA_SHARD_READ` does not enable it. No new switches; mirror behavior/defaults are unchanged. Switch-off Git calls, index payloads, trees and commit bytes match `5cb9ea8` in the baseline regressions. `tools/verdict_one.sh` and `tools/merger_turn.py` match both HEAD and `5cb9ea8` byte for byte.

Offline Python validation used `python3 -B -I`, file-only Git transport, blocked external transports, and disabled database fixtures. Counts below are unique cases after environment/harness corrections, excluding repeat runs and negative controls.

| Suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_credit_retries.py` | 22 | 0 | 0 |
| `test_group_receipt.py` | 3 | 0 | 0 |
| `test_publication_guard.py` | 6 | 0 | 0 |
| `test_publisher_e2e.py` | 0 | 1 | 0 |
| `test_publisher_e2e_lanes.py` | 0 | 2 | 0 |
| `test_publisher_recheck.py` | 0 | 35 | 0 |
| `test_publisher_widen.py` | 21 | 10 | 0 |
| `test_writer_admission.py` | 24 | 27 | 0 |
| `test_writer_credit.py` | 26 | 17 | 1 |
| `test_writer_finalize.py` | 43 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_layout.py` | 12 | 0 | 0 |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_publish.py` | 115 | 7 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_shard_admission.py` | 22 | 0 | 0 |
| `test_writer_shard_credit.py` | 18 | 0 | 0 |
| `test_writer_shard_publish.py` | 20 | 0 | 0 |
| `test_writer_shard_sync.py` | 5 | 0 | 0 |
| **Total: 21 Python suites** | **488** | **99** | **1** |

All 77 layout/shard cases pass, including 38 in the two changed suites. The older-fork test fails against the pre-fix `fetch_refs()` because observation fetches c0, confirming it detects this P1.

The sole remaining Python failure is the existing `test_run_capped_also_stops_what_gnu_timeout_started`: 6.01 seconds against a less-than-4-second assertion. It also fails at 6.01 seconds with `writer_credit.py` from `5cb9ea8`; that implementation is unchanged.

All four requested merger shell suites passed:

- `test_merger_loop.sh`: 36 cases.
- `test_merger_spacing.sh`: spacing checks plus 6 handoff cases.
- `test_merger_warm_restore.sh`: passed; no case count reported.
- `test_pending_publish.sh`: passed; no case count reported.

Additional passes: `test_batch_site_shards.sh`; `test_main_sync_facts.sh` with sharding OFF and ON (10 scenarios each, including Node parsing); in-memory compilation of the three changed Python files; shell syntax checks; protected-file comparisons; and `git diff --check`.

Validation environment corrections: installed GNU `date` was used for the retry/reservation suites; the main-sync fixture's explicit file-only lazy fetch was allowed; the publisher process-pool test was rerun successfully with its normal `__main__` guard after the temporary harness initially lacked that guard. No repository code was changed for these corrections.

Unavailable/excluded: 90 PostgreSQL and 9 transport/socket cases were skipped. Extra writer shell suites `test_writer_trial.sh` and `test_writer_admission_shadow.sh` were attempted but stop because `flock` is unavailable. No packages were installed. Live GitHub/R2/PostgreSQL integrations were not run.

Open questions: none for this P1. Historical credits without local evidence remain held per row. The existing timeout failure and missing test dependencies remain outside this fix.

An eventual `[infra]` PR requires maintainer/manual merge. No PR was created.
