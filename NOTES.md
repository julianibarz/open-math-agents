Implemented round 5 part 2 locally on `claude/tenx-publisher-on-fixes`; HEAD remains `c90ff803588`.

- Recovery repairs missing live history with one 35-second-bounded main fetch before reconciliation. Fetch failures use the persisted backoff; a 429 stops immediately without REST fallback. Successful ref advertisement alone no longer resets a failed recovery fetch's backoff. Regression covers control deletion, a stale bundle, two throttled attempts across restart (300/600 seconds), and successful reconciliation/draining.
- Site twin checks use main plus previously accepted rows in filing order, both during selection and build rechecks. The first proof survives; later twins return with the normal `already-proved` reason. Prerequisite checks retain the full proposed site group. One regression covers both paths.
- Finalization scans oldest journal first and retries receipts in journal/lane order. An atomic `publisher-finalized.cursor` advances only after the scanned interval is fully finalized and is saved/restored with merger state. Replacement runners replay only newer entries, idempotently; a lost FINAL reply leaves the checkpoint unchanged. One regression covers multiple journals, numeric lane ordering, replacement runners, and duplicate acknowledgments; shell checks cover checkpoint transport with the switch unset/0/1.
- Preserved part 1: immediate 429 stop, persisted 300-to-600-second backoff with 0–20% jitter, the 330-second handoff deadline and switch-off cleanup/expiry, and lane object endpoint/bucket/prefix exports.

Part-2 files: `tools/writer_publish.py`, `tools/writer_finalize.py`, `tools/merger_loop.sh`, `tests/test_writer_mirror_r2.py`, `tests/test_writer_finalize.py`, `tests/test_writer_publish_on.py`, `tests/test_merger_loop.sh`, and `NOTES.md`. Other retained part-1 files: `tools/writer_mirror.py`, `tools/merger_spacing.sh`, and `tests/test_merger_spacing.sh`.

Switches/defaults: no new switches. `OMA_PUBLISHER_MIRROR` remains OFF by default; part-2 behavior requires `1`. `OMA_MIRROR_FINAL_CREDIT` remains OFF; finalization additionally requires its existing opt-in and sole-publisher context. Part-1 switch-off behavior is unchanged.

| Offline suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 77 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 32 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `run_publisher_offline.py` | 169 | 74 | 0 |
| **Total** | **348** | **74** | **0** |

Python suites ran with `TMPDIR="$PWD" GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 OMA_TEST_HANDOFF_DB=0 python3 -B -I tests/<suite>.py`.

Shell suites: **4 passed, 0 failed** — `test_merger_loop.sh` (4 startup/export cases plus 3 checkpoint cases), `test_merger_spacing.sh` (existing spacing checks plus 4 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh`. Also passed: `bash -n` for both changed shell tools/tests, in-memory syntax compilation of all six changed Python files, and `git diff --check`.

Open questions: none. Offline limits: 74 PostgreSQL-dependent cases skipped; five HTTPS-server cases excluded. Live PostgreSQL/GitHub/R2 integration was not exercised. All requested offline suites ran.

No network access, installations, commit, push, or PR creation for this worktree. Tests used disposable local fixtures; the generated `xcrun_db` cache was removed. An eventual `[infra]` PR requires maintainer/manual merge.
