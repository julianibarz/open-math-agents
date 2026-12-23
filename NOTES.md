Round 10 fixes are complete locally on `claude/tenx-publisher-on-fixes`; HEAD remains `ea1d524d042`.

Files changed:

- `tools/writer_publish.py`: lane-pack and both head-index catches propagate throttling to persisted backoff and end the pass. Site-blob throttling also propagates; queued reads stop, while already-running reads may finish. Successful tip reads preserve rate backoff while inputs remain pending, and final checks respect active cooldowns. Recovery checks each ref’s recorded before commit before treating a capped or shallow scan as unknown.
- `tools/writer_mirror.py`: REST throttling retains its rate classification and stops subsequent ref reads; adds the publisher User-Agent to `gh api`.
- `tools/writer_paths.py`: adds the publisher User-Agent to GraphQL `gh api` calls.
- `tests/test_writer_publish_r10.py`: 11 regressions covering one throttled lane request per pass, persisted head-index cooldowns, 300/600-second backoff across restarts, site/REST throttling, opt-in headers, switch-off behavior, and recovery through fence/release/drain on a 2,051-commit history. Deep landings succeed; genuinely unknown capped/shallow history still holds.
- `NOTES.md`: this report.

Switches/defaults: no new switches. All behavior changes require `OMA_PUBLISHER_MIRROR=1`, which remains OFF by default. Existing rate windows remain 300 seconds, then 600 seconds plus existing jitter; the 600-second base cap is unchanged. Unset/`0` retains legacy behavior.

Offline Python results, using `python3 -B -I` with file-only Git transport, lazy fetching disabled, database tests disabled, network guards, and installed GNU date:

| Suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 24 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 35 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_publish_r9.py` | 10 | 0 | 0 |
| `test_writer_publish_r10.py` | 11 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_publish.py` | 115 | 2 | 0 |
| `test_publisher_widen.py` | 21 | 10 | 0 |
| `test_writer_admission.py` | 24 | 27 | 0 |
| `test_publication_guard.py` | 6 | 0 | 0 |
| `test_publisher_recheck.py` | 0 | 35 | 0 |
| `test_group_receipt.py` | 3 | 0 | 0 |
| `test_writer_credit.py` | 26 | 13 | 1 |
| **Total** | **403** | **87** | **1** |

The sole failure is the previously recorded `test_run_capped_also_stops_what_gnu_timeout_started`: 6.008 seconds against a <4-second assertion on this Mac. Credit implementation is unchanged.

All four requested merger shell suites passed: `test_merger_loop.sh` (20 startup/export + 3 checkpoint cases), `test_merger_spacing.sh` (spacing checks + 6 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh`.

Both additional writer shell suites were attempted: `test_writer_trial.sh` passed trial-control checks but could not finish supervisor checks; `test_writer_admission_shadow.sh` could not run worker checks. Both require missing `flock`.

Offline exclusions: 87 PostgreSQL-dependent skips, five HTTPS-server tests and four credit transport/socket tests excluded. Live PostgreSQL/GitHub/R2 integrations were not run. In-memory compilation and `git diff --check` passed. Temporary test files/logs were removed.

Open questions: none for these fixes; the existing credit timing failure and missing `flock` remain outside scope. `tools/verdict_one.sh` and `tools/merger_turn.py` are unchanged. No network access, installation, repository commit/push or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.
