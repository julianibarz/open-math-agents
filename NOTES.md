Fixed all three P1s and both reported P2 findings.

Files changed:

- `tools/shard_proofs.py`: recoverable index preparation, atomic journal publication, lock inheritance by surviving Git children, original-baseline lookup across intervening commits/merges, exact case-sensitive branch resolution, failed ref-update cleanup, and repository-wide untracked-file checks.
- `tests/test_shard_proofs.py`: expanded to 38 offline tests, including interruptions at every executed publication line, partial index/journal writes, proof-loss detection after a partial run, case-variant ref rejection, and Git-child lock retention after parent termination.
- `SHARD-MOVE-NOTES.md`: updated operation, recovery, regression results and real-HEAD counts.
- `NOTES.md`: this summary.

Switches/defaults remain unchanged: dry-run is the default; `--apply`, `--verify` and `--list-moves` are off by default. Defaults are `--kind proofs`, `--ref HEAD`, and `--batch 16`. `--base` supplies an explicit verification baseline but cannot override a recorded migration baseline. All behavior changes require the existing opt-in apply/verify switches.

Checks:

- `python3 -I tests/test_shard_proofs.py`: **38 passed**.
- `python3 -I tools/shard_proofs.py --dry-run --ref HEAD`: **passed** at `b582acc31bb967b33eb462928d353926016307c5`; **81,132 moves**, **256/256 buckets**, **281–367 files per bucket**, **16 batches**, **zero collisions or duplicates**.
- Python AST syntax checks and `git diff --check`: **passed**.
- No requested check was blocked. Unrelated TypeScript/site, Lean, Bash and Node suites were not run for this Python-only change.

Open questions: none for these fixes. Legacy unowned locks or torn legacy journals still require manual inspection. Maintainers must complete the existing rollout gates before a real migration. Any `[infra]` PR requires maintainer/manual merge.

Branch `claude/tenx-shard-proofs-move` and HEAD `b582acc` remain unchanged. No network, dependency installs, real migration, worktree commit, push or PR creation occurred. Test commits were confined to disposable repositories.
