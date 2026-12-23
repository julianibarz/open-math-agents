Round 12 P1 is fixed locally on `claude/tenx-publisher-on-fixes`; HEAD remains `de151012edb`.

Files changed:

- `tools/writer_mirror.py`: one shared rate classifier checks exit status, stdout, stderr and HTTP diagnostics before parsing or replacing failures. Covers 429, HTML 403, rate/secondary/abuse limits and Retry-After; preserves the existing conservative treatment of explicit HTTP 403. Git retries and REST fallbacks stop on rate, including timeout diagnostics. HTTP error bodies are bounded and closed.
- `tools/publication_guard.py`, `tools/writer_paths.py`: GraphQL uses the shared classifier before JSON parsing; path refresh preserves throttling instead of swallowing it.
- `tools/writer_publish.py`: Git reads, HTTP blob downloads, fetch classification and live GraphQL results use the shared classifier. Rate wins over transport failures and named-ref refusals, stops the pass and reaches the existing persisted backoff.
- `tests/test_writer_publish_r12.py`: 14 regressions covering all four reported reproductions, restart windows, reader coverage, optional-ref fallback, timeout precedence, HTTP diagnostics, successful-content/NOT_FOUND controls and switch-off comparisons against `5cb9ea8`.
- `NOTES.md`: this report.

Switches/defaults: no new switches. Changes require `OMA_PUBLISHER_MIRROR=1`; unset/`0` preserves legacy behavior. The existing 300/600-second rate backoff and jitter are unchanged. Direct baseline comparisons verify unchanged command arguments, outputs and errors with the switch unset/`0`.

All four reported reproductions fail against the pre-fix HEAD functions and pass with the fix. Restart tests verify one read pass at 0, 300 and 900 seconds, persisted rate classification, and no reads before each cooldown expires.

Offline Python suites ran with `python3 -B -I`, file-only Git transport, lazy fetching disabled, database tests disabled, network guards and installed GNU date:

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
| `test_writer_publish_r12.py` | 14 | 0 | 0 |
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
| **Total** | **430** | **90** | **1** |

The sole failure is the previously recorded `test_run_capped_also_stops_what_gnu_timeout_started`: 6.005 seconds against a <4-second assertion on this Mac. Credit implementation is unchanged.

All four requested merger shell suites passed:

- `test_merger_loop.sh`: 20 startup/export + 3 checkpoint cases.
- `test_merger_spacing.sh`: spacing checks + 6 handoff cases.
- `test_merger_warm_restore.sh`: passed.
- `test_pending_publish.sh`: passed.

Both additional writer shell suites were attempted: `test_writer_trial.sh` passed trial-control checks but could not finish supervisor checks; `test_writer_admission_shadow.sh` could not run worker checks. Both require missing `flock`.

Offline exclusions: 90 database-dependent skips, five HTTPS-server tests and four credit transport/socket tests excluded. Live PostgreSQL/GitHub/R2 integrations were not run. In-memory compilation of all five changed Python files, shell syntax checks and `git diff --check` passed. Temporary test files/logs were removed.

Open questions: none for this P1. The existing credit timing failure and missing `flock` remain outside scope. `tools/verdict_one.sh` and `tools/merger_turn.py` are unchanged, including against `5cb9ea8`. No network access, installation, commit, push or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.
