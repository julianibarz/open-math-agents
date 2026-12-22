Fixed the round-4 P1: selection and attempt rechecks now share one rule covering every live PR-level reason. Changing `unknown-paths` to `too-many-files` cannot strand an OPEN record. Recovery orders by persisted last attempt, initially immutable `first_seen`, then PR number; fresh observations cannot postpone it. Completed PRs still commit immediately.

For N queued unresolved PRs, each gets a reread attempt within N recovery cycles that can start at least one attempt. This bounds attempts, not successful full reads during an outage. The regression keeps six rows OPEN across twelve deadline-interrupted cycles, checks every six-cycle window, and verifies completed records survive each interruption.

Files changed this round:

- `tools/pr_ledger.py`: shared eligibility and deterministic attempt ordering.
- `tests/test_pr_ledger_unknown.py`: four regressions covering reason changes before selection and during the attempt recheck, deadline fairness, and fresh arrivals/observations.
- `tests/test_pr_ledger_store.py`: PostgreSQL regression for cap-reason transition, closure and publication recovery.
- `docs/pr-ledger-put.md`: scheduling rule, cycle bound and existing migration prerequisites.
- `NOTES.md`: this summary.

Switches/defaults: `OMA_LEDGER_UNKNOWN_PATHS` remains **OFF by default**; only `1` enables the behavior. `OMA_LEDGER_UNKNOWN_REREADS` remains **10**, range **1–200**, ignored while off. The enabled recovery step retains its **400-request** cap and migration 041 prerequisite. No new switch, migration or workflow change.

Offline validation:

- Recovery suite: **21 passed**.
- Ledger suite: **219 passed**, one optional simulation skipped; the **59k-PR simulation passed separately**.
- Contract-12 Node suite: **106 passed**.
- Switch-off differential checks against `dc3e425`: **120 collection cases and 16 record-SQL cases matched byte for byte**. Code outside the recovery helpers/shared SQL remains AST-identical to starting HEAD `3ebdb4e`.
- All four new recovery regressions fail by assertion with the old scheduling helpers, confirming they detect the defects.
- Python compilation, `bash -n tools/oma.sh`, and `git diff --check`: **passed**.
- PostgreSQL suite: **72 skipped**; local `psql`/fixture database unavailable. The new PostgreSQL regression remains unverified.
- Full `bash tests/test_oma.sh` unavailable because sparse-checkout `data/` fixtures are absent. Install-dependent TypeScript/site checks were not run; `node_modules` is absent and installs are prohibited.

Open questions: real PostgreSQL execution remains outstanding before enabling the switch. No remaining P1 identified in this change; unrelated P2 work remains deferred.

No network, installs, commits or pushes. An eventual `[infra]` PR requires maintainer merge.
