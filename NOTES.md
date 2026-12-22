Build F round 4 addresses all four distinct P1s from the Codex and Neon round-three reviews, including the Build C round-seven contract. Branch remains `claude/tenx-publisher-mirror`; HEAD remains `232e6b61dc5`.

Files changed:

- `tools/writer_finalize.py`: a rejected, unstarted index delta is replanned from complete server state with a fresh observation and sync ID. Accepted partial syncs retain their identity. Durable SQLite confirmation records supply `push_confirmed_main == L` to each receipt passed to `finalize_landed`; missing confirmation holds only that receipt.
- `tools/writer_handoff.py`: bounded compaction now triggers at 10,000 object-storage files, including loose-only repositories. Inventory permits bounded recovery up to twice the file cap; admission still enforces the original cap afterward. Verified, durable packs precede `prune-packed`, preserving pending and unreferenced objects.
- `tools/writer_publish.py`: held PR/batch rows return independently so ready siblings can proceed. Successful push results and exact remote observations persist confirmation before store settlement; planned/cached tips cannot create confirmation.
- `tests/test_writer_finalize.py`, `tests/test_writer_handoff.py`, `tests/test_writer_mirror_r2.py`: regressions cover rejection/restart, loose-object capacity and interrupted compaction, held-row isolation, durable push evidence, and missing-confirmation isolation.
- `NOTES.md`: this summary. The pre-existing `NOTES-INBOX.md` edit was preserved.

Switches and defaults: `OMA_PUBLISHER_MIRROR` and `OMA_MIRROR_FINAL_CREDIT` remain OFF unless exactly `1`. Finalization also requires sole-publisher ownership/context. Confirmation capture runs in mirror mode even while final credit is disabled. No new switch or enabled default.

Offline validation: **306 passed, 74 skipped; five HTTP fixtures excluded.**

| Check | Result |
| --- | --- |
| `python3 -B -I tests/test_writer_finalize.py` | 28 passed, including current sibling Build C interoperability |
| `python3 -B -I tests/test_writer_handoff.py` | 25 passed |
| `python3 -B -I tests/test_writer_mirror_r2.py` | 47 passed |
| `python3 -B -I tests/test_writer_mirror.py` | 18 passed |
| `python3 -B -I tests/run_publisher_offline.py` | 169 passed, 74 skipped; five HTTP fixtures excluded |
| `node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs` | 19 passed |
| Switch-off comparison against `dc3e425` | Six PR/batch/site admission JSON comparisons byte-identical, with switch unset and `0` |
| Changed publication paths with mirror branches disabled | AST unchanged from HEAD |
| Six changed Python files parsed; `bash -n tools/merger_loop.sh tools/batch_lib.sh tools/site_batch.sh`; `git diff --check` | Passed |

Not run: live GitHub/R2/D1 or HTTP-server integration; PostgreSQL-dependent tests; full lane shell harness (`psql`, `flock`, PyYAML unavailable); npm/TypeScript build (`node_modules` absent and installs prohibited).

Open questions/limits: production-scale compaction time and temporary disk requirements remain unmeasured. Preserve `.git/publisher-finalization.sqlite3`: pre-upgrade receipts or lost confirmation records cannot be reconstructed from ancestry after main advances beyond L. Those receipts remain independently pending until exact confirmation evidence is available. P2 findings remain outside this round.

No network, installations, worktree commit, external push, or PR creation. Tests used disposable local Git fixtures. An eventual `[infra]` PR requires maintainer/manual merge.
