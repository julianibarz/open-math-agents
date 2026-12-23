Fixed the remaining P1 locally on `claude/tenx-publisher-on-fixes`; HEAD remains `d28a71c`.

After handoff expires with control off, fresh live main/journal/owner refs matching the staged pre-push refs now allow conditional retirement of that exact sole-publisher attempt. The next pass drains staged and unrelated rows: PRs return to review; batch/site rows receive `returned publisher-off`. No barrier renewal, remote ref mutation, or new fence occurs. Unavailable live reads retain the attempt and log the deferral. Landed attempts still confirm normally.

Files changed: `tools/writer_publish.py`, `tests/test_writer_mirror_r2.py`, and `NOTES.md`.

Switches/defaults: all new behavior requires `OMA_PUBLISHER_MIRROR=1`, still OFF by default. No new switches; `OMA_MIRROR_FINAL_CREDIT` remains unchanged and OFF by default. Six comparisons against `59ae453`, each with the mirror switch unset and `0`, matched exactly: remote calls/results, receipt bytes, lane policy, control-off stepping, settlement and recovery.

The four-pass/two-hour regression reproduced zero drain calls before the fix and now retires on the first pass and drains on the second. Targeted checks also cover unavailable live reads, changed refs, unacknowledged store settlement, and landed recovery.

| Offline suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 21 | 0 | 0 |
| `test_writer_mirror_r2.py` | 73 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 31 | 0 | 0 |
| `test_writer_publish_on.py` | 7 | 0 | 0 |
| `run_publisher_offline.py` | 169 | 74 | 0 |
| **Total** | **340** | **74** | **0** |

Python suites ran with `TMPDIR="$PWD" GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 python3 -B -I tests/<suite>.py`; the offline runner also used `OMA_TEST_HANDOFF_DB=0`.

Also passed: `bash tests/test_merger_spacing.sh`, `bash tests/test_pending_publish.sh`, `bash -n tools/merger_spacing.sh`, syntax compilation of both changed Python files, and `git diff --check`.

Open questions/limits: none for the requested P1. PostgreSQL-dependent cases could not run offline; five HTTPS-server cases were excluded. Store retirement was tested with mocks, not live PostgreSQL. Live GitHub/R2 integration was not exercised. Reviewed P2 findings remain untouched.

No network access, installations, worktree commit or push. Tests used disposable local Git fixtures. An eventual `[infra]` PR requires maintainer/manual merge.
