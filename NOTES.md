Implemented only the two round-6 P1 fixes locally on `claude/tenx-publisher-on-fixes`; HEAD remains `63a7d60df722`.

- `tools/merger_loop.sh`: stale-barrier cleanup runs after durable-store detection and only with control OFF and no dedicated store. Dedicated-store startup raises the barrier regardless of the mirror switch, with a non-renewing 330-second deadline even when the old barrier lacked one. Live control never clears it.
- `tools/writer_publish.py`: recovery fetches only MAIN and, when needed, JOURNAL refs, never unpushed expected OIDs. `landed()` requires only the observed commit locally and returns false when the expected commit is absent from its first-parent history.
- `tests/test_merger_loop.sh`: covers switch unset/0/1, blocked ordinary transport until inspection, deadline-less stale barriers, expiry without renewal, and control ON with/without a dedicated store.
- `tests/test_writer_mirror_r2.py`: adds a real local Git regression with unpushed M1/J1 absent from origin and the replacement runner after ordinary main/journal advancement. It verifies ref-only fetching, not-landed decisions for main and journal, fencing, release, and all-lane drain; store/fence responses are mocked.
- `NOTES.md`: this summary.

Switches/defaults: no new switches. `OMA_PUBLISHER_MIRROR` remains OFF by default; the Python recovery changes require `1`. The restored startup barrier requires `OMA_DEDICATED_WRITER_STORE=1` independently of the mirror switch. Stale cleanup requires control OFF and no dedicated store. `OMA_MIRROR_FINAL_CREDIT` remains OFF.

| Offline Python suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 32 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `run_publisher_offline.py` | 169 | 74 | 0 |
| **Total** | **349** | **74** | **0** |

Python suites ran with `TMPDIR="$PWD" GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 OMA_TEST_HANDOFF_DB=0 python3 -B -I tests/<suite>.py`.

Shell suites: **4 passed, 0 failed** — `test_merger_loop.sh` (16 startup/export cases plus 3 checkpoint cases), `test_merger_spacing.sh` (existing spacing checks plus 4 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh`. Fixtures stayed under the worktree via `TMPDIR="$PWD"`.

Also passed: `bash -n` for the changed shell tool/test, in-memory syntax compilation of the changed Python tool/test, and `git diff --check`.

Open questions: none. Offline limits: 74 PostgreSQL-dependent cases skipped; five HTTPS-server cases excluded. Live PostgreSQL/GitHub/R2 integration was not exercised. All requested offline suites ran.

No network access, installations, repository commit/push, or PR creation. Disposable test fixtures, logs, and the generated `xcrun_db` cache were removed. An eventual `[infra]` PR requires maintainer/manual merge.
