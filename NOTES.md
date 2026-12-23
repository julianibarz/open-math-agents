Fixed both requested P1s and the trivial retirement-to-drain P2 locally on `claude/tenx-publisher-on-fixes`; HEAD remains `6a59918`.

Expired control-off recovery keeps the ordinary-writer barrier down, fences only `merger-writer-owner`, re-reads live refs and reconciles any landing, then retires through the existing `release_fenced(owner, observed[JOURNAL])` function and its database attempt-age hold. Ordinary `main` advancement no longer prevents draining. Failed live reads or fences retain the attempt and log the deferral. The expired deadline stays until drain completes, preventing barrier renewal across an intervening exit, restart or store failure.

Files changed: `tools/writer_publish.py`, `tests/test_writer_mirror.py`, `tests/test_writer_mirror_r2.py`, and `NOTES.md`.

Switches/defaults: changes require `OMA_PUBLISHER_MIRROR=1`, still OFF by default. No new switches; `OMA_MIRROR_FINAL_CREDIT` remains OFF by default. Six differential probes against `59ae453`, each with the mirror switch unset and `0`, matched byte-for-byte: remote calls/results, receipt bytes, lane policy, control-off stepping, settlement and recovery (five recovery outcomes).

Regressions passed: unchanged refs and ordinary-main advancement both retire then drain staged and unrelated rows; an in-flight atomic push that beats the fence is retained then confirmed with credit, never retried; a late atomic push after fencing is rejected by the owner lease with all refs unchanged. The race tests use a real local bare Git remote and a paused receive-pack; database effects are mocked. Failure/acknowledgement and retirement-to-drain restart cases also passed.

| Offline suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 74 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 31 | 0 | 0 |
| `test_writer_publish_on.py` | 7 | 0 | 0 |
| `run_publisher_offline.py` | 169 | 74 | 0 |
| **Total** | **343** | **74** | **0** |

Python suites ran with `TMPDIR="$PWD" GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1 OMA_TEST_HANDOFF_DB=0 python3 -B -I tests/<suite>.py`.

Also passed: `bash tests/test_merger_spacing.sh`, `bash tests/test_pending_publish.sh`, `bash -n tools/merger_spacing.sh`, syntax compilation of all three changed Python files, and `git diff --check`.

Open questions/limits: no outstanding questions for the requested fixes. All requested offline suites ran; 74 PostgreSQL-dependent cases were skipped and five HTTPS-server cases excluded. Live PostgreSQL/GitHub/R2 integration was not exercised. The unrelated fetch-missing P2 remains untouched.

No network access, installations, worktree commit or push. Tests used disposable local Git fixtures. An eventual `[infra]` PR requires maintainer/manual merge.
