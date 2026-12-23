Fixed all three reviewed P1s locally on `claude/tenx-publisher-on-fixes`; HEAD remains `9ec24b2`.

- Empty lint base-path lines are ignored, so batch/site statement rows no longer abort sibling processing.
- Expired handoffs release ordinary writers while continuing store checks and reconciliation, then draining once the attempt settles. Clean settlement, release and drain remove the deadline; a later outage gets a fresh 330-second grace period. Cached tips are cleared during handoff. Unresolved attempts retain their evidence without renewing the expired barrier or issuing a new fence.
- Bundle refresh completes the sparse checkout for a cold recovery repo with unborn HEAD, allowing publication to resume.

Files changed: `tools/writer_publish.py`, `tools/writer_mirror.py`, `tests/test_writer_publish_on.py`, `tests/test_writer_mirror.py`, `tests/test_writer_mirror_r2.py`, and `NOTES.md`. Regression coverage was added for each P1 and reproduced the failures before the fixes.

Switches/defaults: behavior changes require `OMA_PUBLISHER_MIRROR=1`, still OFF by default. No new switches; `OMA_MIRROR_FINAL_CREDIT` remains unchanged and OFF by default. Six default-off comparisons against `59ae453` matched exactly, including remote calls/results, receipt bytes, lane checking, control-off stepping and settlement files.

| Offline suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 21 | 0 | 0 |
| `test_writer_mirror_r2.py` | 71 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 31 | 0 | 0 |
| `test_writer_publish_on.py` | 7 | 0 | 0 |
| `run_publisher_offline.py` | 169 | 74 | 0 |
| **Total** | **338** | **74** | **0** |

Python suites ran with `TMPDIR="$PWD" GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 python3 -B -I tests/<suite>.py`. The offline runner covers publish, widen, admission, publication guard, recheck and group receipt tests. Its 74 PostgreSQL-dependent cases skipped; five HTTPS-server cases were excluded under the no-network constraint.

Also passed: `bash tests/test_merger_spacing.sh`, `bash tests/test_pending_publish.sh`, `bash -n tools/merger_spacing.sh`, syntax compilation of all five changed Python files, and `git diff --check`.

Open questions/limits: no remaining P1 questions. Reviewed P2 findings remain untouched as requested. Live GitHub/R2/PostgreSQL integration was not exercised.

No network access, installations, worktree commit or push. Tests used disposable local Git fixtures. An eventual `[infra]` PR requires maintainer/manual merge.
