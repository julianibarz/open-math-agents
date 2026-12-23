Round 11 P1 fixes are complete locally on `claude/tenx-publisher-on-fixes`; HEAD remains `09cffc230773aebfb401379011cf974df1ee002a`.

Files changed:

- `tools/publication_guard.py`: classifies failed GraphQL transport status and rate diagnostics before JSON parsing, including empty/HTML stdout and stderr-only failures. Preserves rate classification for persisted backoff; adds the opt-in `oma-publisher` User-Agent. Other failed, malformed responses retain their process failure, and NOT_FOUND responses remain usable.
- `tools/writer_publish.py`: checks the other ref before holding on inconclusive recovery history. Proven absence on either ref returns not landed; landed=true still requires both refs. A throttled final check ends the turn before rebuilding remaining rows.
- `tests/test_writer_publish_r11.py`: 13 regressions covering single-request GraphQL throttling, persisted cooldown/restart behavior, both live-PR fallback paths, capped/shallow main history with journal absence through fence/release/drain, the reverse absence case, both-inconclusive Hold, and unchanged positive landing evidence. Unset/0 GraphQL commands, request bodies, results/errors and landing scan calls/results match `5cb9ea8` in direct comparisons.
- `NOTES.md`: this report.

Switches/defaults: no new switches. Behavior changes require `OMA_PUBLISHER_MIRROR=1`; the default remains OFF. Unset/`0` retains legacy behavior. Existing backoff windows and jitter are unchanged.

Offline Python results (`python3 -B -I`, file-only Git transport, lazy fetching disabled, database tests disabled, network guards, installed GNU date):

| Suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 24 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 35 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_publish_r9.py` | 10 | 0 | 0 |
| `test_writer_publish_r10.py` | 11 | 0 | 0 |
| `test_writer_publish_r11.py` | 13 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_publish.py` | 115 | 2 | 0 |
| `test_publisher_widen.py` | 21 | 10 | 0 |
| `test_writer_admission.py` | 24 | 27 | 0 |
| `test_publication_guard.py` | 6 | 0 | 0 |
| `test_publisher_recheck.py` | 0 | 35 | 0 |
| `test_group_receipt.py` | 3 | 0 | 0 |
| `test_writer_credit.py` | 26 | 13 | 1 |
| `test_publisher_e2e.py` | 0 | 1 | 0 |
| `test_publisher_e2e_lanes.py` | 0 | 2 | 0 |
| **Total** | **416** | **90** | **1** |

The sole failure is the previously recorded `test_run_capped_also_stops_what_gnu_timeout_started`: 6.007 seconds against a <4-second assertion on this Mac. Credit implementation is unchanged.

All four requested merger shell suites passed:

- `test_merger_loop.sh`: 20 startup/export + 3 checkpoint cases.
- `test_merger_spacing.sh`: spacing checks + 6 handoff cases.
- `test_merger_warm_restore.sh`: passed.
- `test_pending_publish.sh`: passed.

Both additional writer shell suites were attempted: `test_writer_trial.sh` passed trial-control checks but could not finish supervisor checks; `test_writer_admission_shadow.sh` could not run worker checks. Both require missing `flock`.

Offline exclusions: 90 PostgreSQL-dependent skips; five HTTPS-server tests and four credit transport/socket tests excluded. Live PostgreSQL/GitHub/R2 integrations were not run. In-memory compilation of the three changed Python files and `git diff --check` passed. Temporary test files/logs were removed.

Open questions: none for the P1 fixes. The existing credit timing failure and missing `flock` remain outside scope. `tools/verdict_one.sh` and `tools/merger_turn.py` are unchanged, including against `5cb9ea8`. No network access, installation, repository commit/push or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.
