# Build F round 3

Implemented all seven distinct P1 findings across CODEX-REVIEW.md and NEON-REVIEW.md. Branch: `claude/tenx-publisher-mirror`; HEAD remains `6ac2e0b38007b00fec7506e09d4b301d60ccbfb6`. No network, installations, worktree commits, or external pushes. Tests used disposable local Git fixtures.

Changed files:

- `tools/writer_publish.py`: live eligibility checks now release closed, retargeted, draft, moved, or explicitly missing PR/batch offers even when the index omits them. Shared GraphQL handling accepts structured NOT_FOUND responses and preserves RATE_LIMITED backoff. Periodic spool retirement uses a complete pending-digest query, never a frontier subset.
- `tools/writer_mirror.py`: main-tip lag no longer invalidates a fresh head hint; live main/head checks and publication leases remain required. One owned-checkout lock scanner covers Git root, ref, reflog, and object metadata locks. Startup cleanup and between-turn restart detection share it; advisory lock inodes remain intact.
- `tools/writer_handoff.py`: completed spool packs and hydration markers retire automatically after the existing one-hour grace, with bounded deletions per pass. Repository packs compact before the pack-count ceiling, preserving all objects, including pending/unreferenced objects; the replacement is verified and fsynced before old packs and derived indexes retire. Handoff locks are nonblocking. Git auto-maintenance is disabled in mirror/handoff commands so it cannot race this maintenance. Partial-clone batches hand over checked blobs when history is incomplete, leaving complete history to the existing single bounded publisher fetch; no lane fetch paths changed.
- `tools/writer_finalize.py`: SQLite saves the exact bounded index delta before sending. Restart and lost-ack retries retain the sync ID/chunks and resume from the server sequence. An older target finishes before a newer target is indexed; foreign pending syncs are never reset. Receipt finalization remains independent and idempotent.
- `tests/test_writer_mirror.py`, `tests/test_writer_mirror_r2.py`, `tests/test_writer_handoff.py`, `tests/test_writer_finalize.py`: added failure/restart, live-state, partial-clone, capacity/compaction, retirement, and sync-resume coverage; updated superseded assertions and the Build C mock acknowledgement.
- `NOTES.md`: this summary.

Switches and defaults:

- `OMA_PUBLISHER_MIRROR` remains OFF unless exactly `1`; all new publisher/handoff behavior is behind this gate.
- `OMA_MIRROR_FINAL_CREDIT` remains OFF unless exactly `1`; finalization also requires mirror mode and active sole-publisher ownership.
- No new switch and no switch enabled. Legacy branch bodies and lane fetch files are unchanged. The existing switch-off request-byte check and legacy offline regressions pass.

Offline checks:

| Check | Result |
| --- | --- |
| `python3 -I tests/test_writer_mirror.py` | 18 passed |
| `python3 -I tests/test_writer_mirror_r2.py` | 44 passed |
| `python3 -I tests/test_writer_handoff.py` | 22 passed |
| `python3 -I tests/test_writer_finalize.py` | 24 passed |
| `python3 -I tests/run_publisher_offline.py` | 243 run: 169 passed, 74 skipped; 5 HTTP fixtures excluded |
| `node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs` | 19 passed |
| Python AST parsing | All 8 changed Python files passed |
| `bash -n tools/merger_loop.sh tools/batch_lib.sh tools/site_batch.sh` | Passed |
| `git diff --check`; comparison of lane fetch/support files against HEAD | Passed; those files unchanged |

Not run: PostgreSQL/service integration, live GitHub/R2/D1 and HTTP-server fixtures (offline restriction); full lane shell harness (`psql`, `flock`, PyYAML unavailable); npm/TypeScript build (`node_modules` absent, installs prohibited).

Open questions/limits: production-scale compaction cost and live service interoperability remain unmeasured. Compaction needs temporary disk space and retains the existing byte/object bounds; it does not prune history or pending objects. Deployment still needs durable finalization state and the matching Build C interface. Existing P2 findings remain outside this round, including cold mirror dependence, historical finalization backlog/conflicts, and the index metadata blob budget. A foreign pending sync still belongs to its producer/recovery process.

No PR opened. An eventual `[infra]` PR requires maintainer/manual merge.
