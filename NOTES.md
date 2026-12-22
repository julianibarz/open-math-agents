Fixed the P1: live `unknown-paths` PRs are reread by number on any base, oldest first, once per cycle. Readable lists clear the global publication hold; observed closures and off-main merges release it. Main merges retain final-blob/verified-main safety. Already-recorded merged unknown PRs can refresh and rotate through the queue.

Files changed:

- `tools/pr_ledger.py`: gated, bounded recovery queue and merged-unknown record refresh.
- `tests/test_pr_ledger_unknown.py`: 11 offline regressions covering retarget/recovery/closure/merge, selection predicates, rotation, limits, failure handling, scheduling, and switch-off behavior.
- `tests/test_pr_ledger_store.py`: two PostgreSQL lifecycle regressions.
- `docs/pr-ledger-put.md`: operator recovery/release path and configuration.
- `NOTES.md`: this summary.

Switches and defaults: `OMA_LEDGER_UNKNOWN_PATHS` remains **off by default**; only `1` enables collection and recovery. `OMA_LEDGER_UNKNOWN_REREADS` defaults to **10**, accepts integers **1–200**, and is ignored when the switch is off. Invalid limits fail the enabled step. No workflow enables either setting; no schema or wire changes.

Validation:

- `python3 -m unittest discover -s tests -p 'test_pr_ledger.py'`: 219 passed; one optional simulation skipped.
- `OMA_TEST_SIM=1 python3 -m unittest discover -s tests -p 'test_pr_ledger.py' -k '59k'`: that 59,000-PR simulation passed separately.
- `python3 -m unittest discover -s tests -p 'test_pr_ledger_unknown.py' -v`: all 11 passed.
- `node --experimental-strip-types --no-warnings --test tests/acceptledger12.test.mjs`: all 106 passed.
- Direct comparison against `08f06d6`: all 152 switch-off cases matched byte for byte for rows/errors, SQL, GitHub reads, budgets, site posts, and stdout; existing constants unchanged.
- Python syntax checks, `bash -n tools/oma.sh`, and whitespace checks passed.
- `python3 -m unittest discover -s tests -p 'test_pr_ledger_store.py' -v`: all 70 skipped; no `psql` or configured local fixture database. Real PostgreSQL writes/triggers remain unverified here.
- Full `bash tests/test_oma.sh` was not run: its fixture requires the absent sparse-checkout `data/` tree. No install-dependent checks were run.

Open questions: Neon review follow-up is still pending; its additional P1s, if any, are not addressed here.

No commits or pushes. An eventual `[infra]` PR requires a maintainer merge.
