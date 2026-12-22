Build F round 6 fixes both P1s from the round-5 reviews. Branch remains `claude/tenx-publisher-mirror`; HEAD remains `9702225fbeb`. P2s are unchanged.

Files changed:

- `tools/merger_loop.sh`, `tools/writer_publish.py`: mirror mode keeps the persistent checkout, confirmation database, and `SolePublisher` when publication control expires or turns off. Recovery refresh/maintenance runs outside the shared publication lock. Unsettled fences and lock contention retain the attempt and log a bounded retry.
- `tools/writer_finalize.py`: SQLite confirmation failures become retryable holds before attempt retirement, including open, insert, and commit failures.
- `tools/writer_handoff.py`: routine compaction reuses existing deltas instead of recomputing the entire history; existing compression, durability, and resource bounds remain.
- `tests/test_writer_mirror_r2.py`, `tests/test_writer_finalize.py`, `tests/test_writer_handoff.py`: regressions cover startup routing, recovery retries and lock release, durable confirmation through later Build C finalization, and compaction with a delta-packed base plus new objects.
- `NOTES.md`: this summary.

Switches: all behavior changes require `OMA_PUBLISHER_MIRROR=1`; it remains OFF by default. `OMA_MIRROR_FINAL_CREDIT` also remains OFF by default. No new switches. With mirror mode unset or `0`, six admission outputs and four startup outputs/invocations matched upstream `dc3e425` byte-for-byte. All three changed Python modules have identical disabled AST paths to round 5.

Offline validation: **317 passed, 74 skipped; five HTTP fixtures excluded.** Python commands used `python3 -B -I`; Git transport was restricted to local files.

| Check | Result |
| --- | --- |
| `tests/test_writer_mirror_r2.py` | 55 passed |
| `tests/test_writer_handoff.py` | 27 passed |
| `tests/test_writer_finalize.py` | 29 passed, including control-off recovery followed by sibling Build C finalization after main advances |
| `tests/test_writer_mirror.py` | 18 passed |
| `tests/run_publisher_offline.py` | 169 passed, 74 skipped; five HTTP fixtures excluded |
| `node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs` | 19 passed |
| Six changed Python files parsed; `bash -n tools/merger_loop.sh tools/batch_lib.sh tools/site_batch.sh`; `git diff --check`; switch-off comparisons | Passed |

Real-tree fixtures compressed from 16,891,040 bytes to 2,112,538 bytes from loose objects and 2,112,570 bytes from separate packs, preserving every tree byte-for-byte.

Not run: live GitHub/R2/D1 or HTTP integrations; PostgreSQL-dependent checks; the full lane shell harness (`psql`, `flock`, and PyYAML unavailable); npm/TypeScript checks (`node_modules` absent and installations prohibited).

Open questions/limits: full-repository compaction runtime and peak temporary disk usage remain unmeasured. Following Neon's statement that R4 never shipped, routine compaction does not repair an already-undelta-packed single base pack; regressions now model separate incoming packs and a delta-packed base. Previously lost exact confirmation evidence cannot be reconstructed from ancestry after main advances.

No network, installations, worktree commit or push, or PR creation. Tests used disposable local Git fixtures. An eventual `[infra]` PR requires maintainer/manual merge.
