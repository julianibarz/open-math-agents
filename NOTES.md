Fixed only the two round-3 P1s locally on `claude/tenx-proofs-shard-publisher`; HEAD remains `b84de7aa8f90efef9f1625f5668c3d3f2d458d9f`. No network access, installations, worktree commit/push, or PR creation. Git tests used disposable local fixtures, including file-only fixture commits and pushes.

Files changed:

- `tools/writer_publish.py`: non-mirror observation fetches only missing main commits. Enabled fetches use neither `--depth` nor `--unshallow`, preserving the existing shallow boundary and parents of new commits.
- `tools/writer_credit.py`: checkout readiness requires the observed main commit locally, not a non-shallow repository. Existing parent/ancestor checks hold individual rows with insufficient history.
- `tools/main_sync.py`: invalid/non-canonical proof paths are ignored instead of allowing `LayoutConflict` to abort sync. Valid canonical entries with the same stem remain unaffected. Both valid layouts still hold only their own stem, including identical blobs.
- `tests/test_writer_shard_credit.py`, `tests/test_writer_shard_publish.py`: shallow non-mirror observation, publication and credit regressions; exact switch-off observation/fetch comparisons against `5cb9ea8`.
- `tests/test_writer_shard_sync.py`, `tests/test_writer_finalize.py`: misplaced paths added then deleted, unaffected canonical stems, and continued sync/finalization of unrelated receipts.
- `NOTES.md`: this summary.

`tools/verdict_one.sh` and `tools/merger_turn.py` match HEAD byte for byte.

Switches/defaults: only exact `OMA_PROOFS_SHARDED=1` enables these changes; unset, `0`, and other values remain OFF. `OMA_SHARD_READ` does not enable them. No new switches; existing mirror/final-credit defaults are unchanged. `OMA_PUBLISHER_CREDIT_REPO` remains an internal checkout pointer. Switch-off comparisons against `5cb9ea8` pass for Git calls, admission/index payloads, trees and commit bytes.

Offline Python validation used `python3 -B -I`, file-only Git transport, blocked external transports, and disabled database fixtures. Counts are unique completed tests, excluding interrupted/repeated runs and the separate baseline failure reproduction.

| Suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 43 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_credit.py` offline subset | 26 | 13 | 1 |
| Publisher group: publish, widen, admission, guard, recheck, receipts | 169 | 74 | 0 |
| `test_writer_layout.py` | 12 | 0 | 0 |
| `test_writer_shard_admission.py` | 22 | 0 | 0 |
| `test_writer_shard_publish.py` | 18 | 0 | 0 |
| `test_writer_shard_credit.py` | 17 | 0 | 0 |
| `test_writer_shard_sync.py` | 5 | 0 | 0 |
| `test_credit_retries.py` | 22 | 0 | 0 |
| **Total: 19 Python suites** | **485** | **87** | **1** |

The sole Python failure is the existing `test_run_capped_also_stops_what_gnu_timeout_started`: 6.01 seconds against a less-than-4-second assertion. It also fails at 6.00 seconds with `writer_credit.py` from `5cb9ea8`. The timed implementation is unchanged.

All four requested merger shell suites passed: `test_merger_loop.sh` (36 cases), `test_merger_spacing.sh` (spacing checks plus 6 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh` (the latter two report no case counts). Additional passes: `test_main_sync_facts.sh` (10 scenarios each with sharding OFF and ON, including Node parsing), `test_batch_site_shards.sh`, in-memory compilation of all changed Python files, shell syntax checks, and `git diff --check`. The 81,000-name pure-move regression passes.

Unavailable/excluded: 87 PostgreSQL cases skipped; five publisher HTTPS cases and four credit transport/socket cases excluded. Extra writer shell suites `test_writer_trial.sh` and `test_writer_admission_shadow.sh` were attempted but cannot complete without `flock`. Full `test_main_sync.sh` requires a local HTTP server and was not run. Live GitHub/R2/PostgreSQL and external accept-mirror integration were not run.

Open questions: none new for these two P1s. Historical credits lacking local evidence remain held per row. Previously documented shared-parser/worker rollout dependencies and unrequested P2 performance/mode-hardening work remain outside this round.

An eventual `[infra]` PR requires maintainer/manual merge. No PR was created.
