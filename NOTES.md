Build F round 5 fixes both distinct P1s from the Neon and Codex round-four reviews. Branch remains `claude/tenx-publisher-mirror`; HEAD remains `fd3ce61ed17`. P2s are unchanged.

Files changed:

- `tools/writer_mirror.py`, `tools/writer_publish.py`: live main-tip observations durably save exact push confirmation before caching refs or settling attempts. Recovery requires a live observation before retiring a cached attempt. Capture works during soak, expired control, missing local objects, post-fence recovery, and lost confirmation replies. Build C reporting remains outside the publication lock.
- `tools/writer_handoff.py`: compaction uses normal delta compression (window 10, depth 50), one thread, and 64 MiB limits for the search window and delta cache. Delta recomputation also repairs packs created without deltas. Byte pressure now triggers compaction before capacity rejection; durable replacement still precedes deletion.
- `tests/test_writer_mirror_r2.py`, `tests/test_writer_handoff.py`: regressions cover both P1s, confirmation-write failures, adoption/rejection recovery, disabled behavior, and real-tree compression from loose and previously packed objects.
- `NOTES.md`: this summary.

Switches: `OMA_PUBLISHER_MIRROR` and `OMA_MIRROR_FINAL_CREDIT` remain OFF unless exactly `1`; no new switches. Confirmation capture requires mirror mode but does not require final credit. Six PR/batch/site admission outputs matched upstream `dc3e425` byte-for-byte with the switch unset and `0`; all five changed functions' disabled AST paths match round four.

Real-tree measurement: eight variants of the actual 5,021,019-byte `HEAD:proofs` tree occupied **16,891,040 bytes** without deltas, versus **2,112,538 bytes** after compaction from loose objects and **2,112,570 bytes** from previously packed objects. Seven deltas occupied 1,130 bytes total; every tree remained byte-identical and readable.

Offline validation: **312 passed, 74 skipped; five HTTP fixtures excluded.** Python commands used `-B -I` and Git transport was restricted to local files.

| Check | Result |
| --- | --- |
| `python3 -B -I tests/test_writer_mirror_r2.py` | 52 passed |
| `python3 -B -I tests/test_writer_handoff.py` | 26 passed |
| `python3 -B -I tests/test_writer_finalize.py` | 28 passed, including sibling Build C interoperability |
| `python3 -B -I tests/test_writer_mirror.py` | 18 passed |
| `python3 -B -I tests/run_publisher_offline.py` | 169 passed, 74 skipped; five HTTP fixtures excluded |
| `node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs` | 19 passed |
| Switch-off comparisons; five changed Python files parsed; shell syntax for `merger_loop.sh`, `batch_lib.sh`, `site_batch.sh`; `git diff --check` | Passed |

Not run: live GitHub/R2/D1 and HTTP integrations; PostgreSQL-dependent checks; full lane shell harness (`psql`, `flock`, PyYAML unavailable); npm/TypeScript build (`node_modules` absent, installations prohibited).

Open questions/limits: full-repository compaction duration and peak temporary disk usage remain unmeasured. Previously lost exact confirmation evidence cannot be reconstructed from ancestry after main advances; preserve `.git/publisher-finalization.sqlite3` with the private repository.

No network, installations, worktree commit or push, or PR creation. Tests used disposable local Git fixtures. An eventual `[infra]` PR requires maintainer/manual merge.
