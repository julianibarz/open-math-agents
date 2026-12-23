Fixed only the two round-3 P1s.

Files changed:

- `tools/shard_proofs.py`: full-tree listings from every directory, rejection of empty proof listings against a populated baseline, exact `HEAD` spelling, checks of every worktree, and refusal of case-variant checkout/tracking records before recovery and at publication guards. Upstream resolution uses the exact branch ref.
- `tests/test_shard_proofs.py`: regressions for subdirectory counts/verification, dropped proofs, HEAD/branch casing, linked worktrees and tracking config.
- `SHARD-MOVE-NOTES.md`: updated operation, regression results and real-HEAD counts.
- `NOTES.md`: this summary.

Switches/defaults are unchanged: dry-run is the default; `--apply`, `--verify` and `--list-moves` are off. Defaults remain `--kind proofs`, `--ref HEAD` and `--batch 16`. Tree reads are corrected in all modes; mutation remains gated by `--apply`.

Tests and checks:

- `python3 -I tests/test_shard_proofs.py`: **42 passed** (212.342 seconds); six targeted regression/audit tests also passed.
- Real-HEAD dry-runs from the root and `tools/`: **both passed**, with byte-for-byte identical output: **81,132 moves**, **256/256 buckets**, **281–367 files per bucket**, **16 batches**, **zero collisions or duplicates**.
- Real-HEAD `--verify --ref HEAD --base HEAD` from both locations: identical expected refusal, **81,132 flat `.lean` entries remain** (exit 1).
- Python AST parsing and `git diff --check`: **passed**.
- No requested offline check was blocked. Unrelated TypeScript/site, Lean, Bash and Node suites were not run for this Python-only change.

Open questions: none for these fixes. A future `[infra]` PR requires manual maintainer merge; existing rollout prerequisites remain in place.

Branch `claude/tenx-shard-proofs-move` and HEAD `26bd1209119e37048a0ceedb1ebc7a2e05c23c43` remain unchanged, matching the brief's heading rather than its stale publisher-mirror reference. No network, dependency installs, real migration, worktree commit or push. Test commits were confined to disposable repositories.
