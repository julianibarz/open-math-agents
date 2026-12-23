Implemented only round-8 P1 locally on `claude/tenx-publisher-on-fixes`; HEAD remains `969ca059878`.

Files changed:

- `tools/writer_finalize.py`: persists a rowid scan position and fixed sweep boundary in SQLite metadata. Each bounded pass advances past held receipts in chronological order; later sweeps retry them. New arrivals cannot indefinitely extend a sweep. The finalized checkpoint remains separate and cannot advance past held receipts; receipt identity and idempotency are unchanged.
- `tests/test_writer_finalize.py`: adds three regressions covering 2,000 held historical receipts plus one confirmed receipt, retries despite new arrivals, and deadline interruption with a lost acknowledgement.
- `NOTES.md`: this summary.

Switches/defaults: no new switches. This change requires `OMA_PUBLISHER_MIRROR=1`, `OMA_MIRROR_FINAL_CREDIT=1`, and `OMA_MAIN_WRITER=sole-publisher`. Both mirror switches remain OFF by default. Existing limits remain 2,000 receipt attempts and a 45-second pass deadline.

The fresh-runner regression finalizes the new receipt on pass two, retries all 2,000 held receipts on pass three, and finalizes them once after confirmation arrives. The checkpoint then advances. The same regression fails against unchanged HEAD, reproducing starvation. Existing ordered-replay, lost-acknowledgement, idempotency and checkpoint tests pass.

| Offline Python suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 35 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `run_publisher_offline.py` (includes writer publish/admission) | 169 | 74 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_credit.py` (offline subset) | 26 | 13 | 1 |
| **Total** | **381** | **87** | **1** |

The existing credit failure is `test_run_capped_also_stops_what_gnu_timeout_started`: 6.006 seconds against a <4-second assertion on this Mac, matching the previously documented failure. Its implementation and test remain unchanged.

All four requested merger shell suites passed: `test_merger_loop.sh` (20 startup/export + 3 checkpoint cases), `test_merger_spacing.sh` (spacing checks + 6 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh`.

Both additional writer shell suites were attempted: `test_writer_trial.sh` passed its trial-control checks but could not finish supervisor checks; `test_writer_admission_shadow.sh` could not run worker checks. Both are blocked by missing `flock`.

Python checks used `python3 -B -I`, worktree-local temporary files, file-only Git transport, disabled lazy fetching, and disabled database-test flags. Reserve/credit used the already-installed GNU `date`. In-memory Python compilation and `git diff --check` passed. Temporary fixtures, logs and the generated `xcrun_db` cache were removed.

Open questions: none for P1. Offline limits: 87 PostgreSQL-dependent cases skipped; five HTTPS-server and four credit transport/socket cases excluded. Live PostgreSQL/GitHub/R2 integration was not run.

No network access, installations, repository commit/push, or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.
