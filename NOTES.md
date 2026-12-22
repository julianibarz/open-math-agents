Reapplied the missing parts of `a728f6d` onto main `dc3e425` on
`claude/tenx-ledger-unknown-paths-v2`. #335418's full REST page-30 probe and
`too-many-files` classification are preserved.

Files changed:

- `tools/pr_ledger.py`: adds the opt-in `unknown-paths` fallback for null/short or otherwise
  unreadable/incomplete lists, including failed cap probes. Partial paths are discarded.
  Throttling, budget/deadline stops, other transport failures and exhausted pin retries still fail.
- `tests/test_pr_ledger.py`: seven regressions covering the fallback, default-off behavior,
  cap precedence, catch-up/by-number states, publication holds and recovery through a seed.
- `docs/pr-ledger-put.md`: documents the switch, global hold and recovery rules.
- `NOTES.md`: this summary.

Switch: `OMA_LEDGER_UNKNOWN_PATHS=1` enables the fallback; **OFF by default** (unset or any
other value). No workflow enables it. Every seed/delta is held while an unknown-path PR is
live, using the existing `hidden` gate and contract-12 invalidation. Disabling the switch
does not clear stored reasons. Normal complete-read, close and verified-main retirement
rules govern recovery; publication still requires an acknowledged seed. No schema or receiver changes.

Offline checks:

- `python3 tests/test_pr_ledger.py UnknownPathsTest`: 7 passed.
- `OMA_LEDGER_UNKNOWN_PATHS=0 OMA_TEST_SIM=1 python3 tests/test_pr_ledger.py`: 220 passed,
  including the optional 59,000-PR simulation; no skips.
- `node --experimental-strip-types --no-warnings --test tests/acceptledger12.test.mjs`: 106 passed.
- `git diff --check`: passed. AST comparison confirmed `at_file_cap` is unchanged from HEAD.
- `OMA_TEST_HANDOFF_DB=0 python3 tests/test_pr_ledger_store.py`: 68 skipped; PostgreSQL
  integration could not run because `psql` is unavailable.

Full TypeScript/dependency-install checks and production/network validation were not run.
No shell or TypeScript files changed. No network access, installs, commits or pushes.

Open questions: none for implementation. Enabling the switch remains an operational decision;
PostgreSQL and production validation remain outstanding.

An eventual `[infra]` PR requires a maintainer merge under repository rules.
