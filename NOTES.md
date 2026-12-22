Build F round 8 fixes the remaining Neon P1. Branch remains `claude/tenx-publisher-mirror`; HEAD remains `8e8c437e52b`. No worktree commit or push.

Files changed:

- `tools/writer_handoff.py`: compaction accepts only regular loose-object files with valid object IDs. Under checkout ownership, cleanup removes regular `tmp_obj_*` files in two-hex object directories and `tmp_pack_*` files in the pack directory older than one hour, before capacity accounting and direct compaction. Cleanup also runs during retry backoff; it does not follow symlinks. Real objects remain preserved.
- `tests/test_writer_handoff.py`: adds the reviewer's exact leftover-file regression, stale/fresh and age-boundary coverage, capacity recovery during backoff, direct compaction cleanup, and symlink safety; expands switch-off byte/mtime checks. The regression reproduced the original compaction error before the fix and passes afterward.
- `NOTES.md`: this summary.

Switches: all changed behavior requires `OMA_PUBLISHER_MIRROR=1`, still **OFF by default**. No new switches. `OMA_MIRROR_FINAL_CREDIT` remains OFF by default. Fresh scratch files still count toward capacity; they are never passed to compaction as object IDs.

Offline validation: **328 passed, 74 skipped; five HTTP fixtures excluded.** Python suites used `python3 -B -I`; Git transport was restricted to local files.

| Check | Result |
| --- | --- |
| `tests/test_writer_handoff.py` | 35 passed |
| `tests/test_writer_mirror_r2.py` | 58 passed |
| `tests/test_writer_finalize.py` | 29 passed |
| `tests/test_writer_mirror.py` | 18 passed |
| `tests/run_publisher_offline.py` | 169 passed, 74 PostgreSQL-dependent checks skipped |
| `node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs` | 19 passed |
| Switch-off comparison against HEAD `8e8c437` | 16 cases: identical results, file bytes, and mtimes with the switch unset or `0` |
| AST parsing of both changed Python files; individual `bash -n` checks of `tools/oma.sh`, `tools/merger_loop.sh`, `tools/batch_lib.sh`, `tools/site_batch.sh`; `git diff --check` | Passed |

Not run: live GitHub/R2/D1 or HTTP integrations; PostgreSQL-dependent checks (`psql` unavailable); full client/lane shell harnesses (HTTP fixtures, sparse data, missing `flock` and PyYAML); npm/TypeScript checks (`node_modules` absent; installations prohibited).

Open questions: none for this P1. Other review P2s remain outside scope.

No network or installations. An eventual `[infra]` PR requires maintainer/manual merge.
