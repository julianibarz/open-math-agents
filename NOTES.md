Build F round 7 addresses the two Neon P1s. Branch remains `claude/tenx-publisher-mirror`; HEAD remains `6dc8c0b6f5f`. No commit or push.

Files changed:

- `tools/writer_handoff.py`: packs new loose objects and geometrically merges small packs, preserving a large base until smaller packs total at least half its size. Git writes the pack and index together. Compaction has a separate 900-second budget, a persistent one-hour retry delay, and resumable installation from completed packs. Timeouts leave publication available within the existing hard capacity limits; interrupted scratch packs are cleaned without removing active downloads.
- `tools/writer_publish.py`: a drained mirror publisher stays alive while publication control is off, without repeated barrier pulses or authentication setup. Re-enabling control refreshes its observation. Staged attempts and unreadable recovery state still retain the barrier.
- `tests/test_writer_handoff.py`, `tests/test_writer_mirror_r2.py`, `tests/test_writer_finalize.py`: regressions cover incremental packing, interrupted installation, real subprocess timeout/cleanup, retry persistence, idle control-off behavior, recovery, and re-enabling control.
- `NOTES.md`: this summary.

Switches: all changed behavior requires `OMA_PUBLISHER_MIRROR=1`, still OFF by default. `OMA_MIRROR_FINAL_CREDIT` remains OFF by default. No new switches. Against upstream `dc3e425`, six switch-off startup cases and eight publisher-step cases produced byte-identical outputs/traces. With mirror mode off and publication control off/expired, startup selects legacy `Publisher` and does not touch the barrier.

Offline validation: **324 passed, 74 skipped; five HTTP fixtures excluded.** Python commands used `python3 -B -I`; Git transport was restricted to local files.

| Check | Result |
| --- | --- |
| `tests/test_writer_handoff.py` | 31 passed |
| `tests/test_writer_mirror_r2.py` | 58 passed |
| `tests/test_writer_finalize.py` | 29 passed |
| `tests/test_writer_mirror.py` | 18 passed |
| `tests/run_publisher_offline.py` | 169 passed, 74 PostgreSQL-dependent checks skipped |
| `node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs` | 19 passed |
| AST parsing of five changed Python files; `bash -n tools/oma.sh tools/merger_loop.sh tools/batch_lib.sh tools/site_batch.sh`; `git diff --check` | Passed |
| Switch-off comparisons against `dc3e425` | 14 cases passed |

Measured using disposable local fixtures and 1,022,226 objects readable through this worktree: direct pack-and-index creation took **15.884 seconds**, producing a **2,210,632,394-byte** base pack. Incremental compaction with that base, 128 small packs, and one loose object took **1.253 seconds**, leaving two packs and the base unchanged. The 900-second budget also allows over twice the review's projected 370–405-second four-core indexing cost; the new path avoids that separate indexing pass.

Not run: live GitHub/R2/D1 or HTTP integrations; PostgreSQL-dependent checks; full client/lane shell harnesses (HTTP fixtures, sparse data, and missing `psql`, `flock`, and PyYAML); npm/TypeScript checks (`node_modules` absent; installations prohibited).

Open questions/limits: four-vCPU CI timing and full-bundle peak disk usage remain unmeasured. Interrupted pack generation restarts after backoff; completed pack installation resumes without repacking. Existing hard capacity limits still hold admission when exhausted. P2s remain outside scope.

No network, installations, PR creation, or worktree commit/push. An eventual `[infra]` PR requires maintainer/manual merge.
