Round 9 implemented locally on `claude/tenx-publisher-on-fixes`; HEAD remains `5cb9ea8adcc`.

Files changed:

- `tools/writer_mirror.py`: adds `oma-publisher/1 (+lefttosolve)` to mirror-mode downloads (`:213`), covering manifest, bundles, head index and lane readback/hydration. HTTP failures retain a safe backoff classification without logging URLs or headers.
- `tools/writer_publish.py`: adds the same User-Agent to site blobs (`:2352`); warms the private checkout from the existing background publisher loop while control is off (`:3156`, `:3193`); changes incomplete mirror recovery scans to Hold (`:568`).
- `tests/test_writer_mirror.py`, `tests/test_writer_publish_r9.py`: add 11 regressions for real local bundle bootstrap/refresh, all five HTTP request types, rate limiting across restarts, control-on cooldown, switch-off byte parity against HEAD, empty-prefix refusal, and recovery safety.
- `tests/test_writer_mirror_r2.py`: updates the idle-refresh expectation.
- `NOTES.md`: this report.

Switches/defaults: no new switches. Behavior changes require `OMA_PUBLISHER_MIRROR=1`, which remains OFF by default. Unset/`0` retains identical request headers/body bytes and idle/control-on step file bytes and publication calls in the HEAD comparison. Empty `OMA_LANE_OBJECT_PREFIX` remains refused; its default remains `publisher-inbox` (`tools/writer_handoff.py:397`, `:402`).

Warm-up runs after the existing drain, under private checkout ownership (`tools/writer_publish.py:2967`). It imports bundles without live-ref synchronization, publication, barriers/deadlines, staging, or receipt/journal settlement. Existing handoff recovery remains separate. Refreshes wait 60 seconds after completion and honor persisted fetch backoff; 403/429 use the existing 300/600-second cooldown plus jitter (`tools/writer_publish.py:3033`, `:3199`, `:3641`). The restart regression makes exactly seven requests in a simulated throttled hour. Existing bounds remain: 15-second/32-MB manifest reads, at most 128 bundles, 900 seconds per bundle download and a 20-GB bundle cache (`tools/writer_mirror.py:205`, `:248`, `:404`, `:427`).

Recovery answer: **No, the 2,048-commit limit is not legacy-only.** Both modes use 512 commits initially and 2,048 for deep recovery (`tools/writer_publish.py:564`, `:575`, `:599`); only legacy mode fetches inside `landed()` (`:578`). At HEAD, mirror mode could incorrectly return False when the bounded scan stopped before an expected commit. Now capped or shallow scans raise **Hold** (`:586`); unavailable history/timeouts also Hold (`:595`). Complete scans can still prove absence, and found commits still confirm landing. The regression verifies that an incomplete scan leaves the attempt staged without fencing or settlement. The scan cap itself is unchanged.

| Offline Python suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 24 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 35 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_publish_r9.py` | 10 | 0 | 0 |
| `run_publisher_offline.py` (includes writer publish/admission) | 169 | 74 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_credit.py` (offline subset) | 26 | 13 | 1 |
| **Total** | **392** | **87** | **1** |

The unchanged credit failure is `test_run_capped_also_stops_what_gnu_timeout_started`: 6.007 seconds against a <4-second assertion on this Mac, matching the previous NOTES.md failure.

All four requested merger shell suites passed: `test_merger_loop.sh` (20 startup/export + 3 checkpoint cases), `test_merger_spacing.sh` (spacing checks + 6 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh`.

Both additional writer shell suites were attempted. `test_writer_trial.sh` passed trial-control checks but could not finish supervisor checks; `test_writer_admission_shadow.sh` could not run worker checks. Both are blocked by missing `flock`.

Tests used `python3 -B -I`, worktree-local temporary files, file-only Git transport, disabled lazy fetching and database flags, and installed GNU date for reserve/credit. In-memory compilation and `git diff --check` passed. Temporary test files/logs were removed.

Offline limits: 87 PostgreSQL-dependent cases skipped; five HTTPS-server and four credit transport/socket cases excluded. Live PostgreSQL/GitHub/R2 integration was not run. Open questions: none; histories beyond the scan bound intentionally remain held.

`tools/verdict_one.sh` and `tools/merger_turn.py` are untouched. No network access, installations, repository commit/push or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.
