Fixed both reviews’ shared P1: recovery commits each completed PR immediately. Durable attempt timestamps rotate interrupted PRs without changing their observations, paths or holds. Complete-list validation stays intact. The regression with ten 2,999-file rename PRs completes 3, 3, 3, then 1 PR across deadline-limited runs.

Files changed:

- `tools/pr_ledger.py`: incremental commits, persistent retry rotation and a 400-request recovery-step cap.
- `tests/test_pr_ledger_unknown.py`: six new offline regressions; 17 total.
- `tests/test_pr_ledger_store.py`: PostgreSQL regression for rotation, unchanged observations/paths, migration idempotence and rollback.
- `supabase/pending-review/041_pr_ledger_unknown_retry.sql` and `041_pr_ledger_unknown_retry_rollback.sql`: optional scheduling table and rollback.
- `supabase/pending-review/README.md` and `docs/pr-ledger-put.md`: migration/grant prerequisites, recovery behavior and release guidance for unreadable PRs on any base.
- `NOTES.md`: this summary.

Switches and defaults: `OMA_LEDGER_UNKNOWN_PATHS` remains **off by default**; only `1` enables recovery. `OMA_LEDGER_UNKNOWN_REREADS` defaults to **10**, accepts **1–200**, and is ignored when disabled. The **400-request** cap applies only to enabled recovery. Before enabling, apply migration 041 over 039/040 and grant the writer SELECT/INSERT/UPDATE on its table. No migration was applied here; no workflow enables the switch.

Offline validation:

- `python3 -m unittest discover -s tests -p 'test_pr_ledger.py'`: **219 passed**, one optional simulation skipped.
- `OMA_TEST_SIM=1 python3 -m unittest discover -s tests -p 'test_pr_ledger.py' -k 59k`: **passed** separately.
- `python3 -m unittest discover -s tests -p 'test_pr_ledger_unknown.py'`: **17 passed**.
- `node --experimental-strip-types --no-warnings --test tests/acceptledger12.test.mjs`: **106 passed**.
- **24 switch-off differential cases** matched HEAD `a314c98` byte for byte for results, stdout and database/GitHub calls. All other existing top-level code and SQL remain byte-identical outside the recovery helpers; existing constants are unchanged.
- Python compilation, `bash -n tools/oma.sh` and `git diff --check`: **passed**.
- PostgreSQL suite: **71 skipped**; no local `psql`/fixture database. Real PostgreSQL migration, grants and writes remain unverified.
- Full `bash tests/test_oma.sh` unavailable with the absent sparse-checkout `data/` fixture. Install-dependent TypeScript/site checks were not run.

Open questions: PostgreSQL validation remains outstanding. Neon P2-1 (recovery cadence) and P2-2 (concurrent merged-release/retirement handling) remain outside this P1 fix; P2-3’s release wording is corrected.

No network, installs, commits or pushes. An eventual `[infra]` PR requires a maintainer merge.
