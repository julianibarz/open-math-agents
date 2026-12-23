# Work summary

Implemented the local, blob-free tree migration with collision checks, ordered
batch commits, resume/deduplication, baseline verification and ref/index guards.

Files added:

- `tools/shard_proofs.py` — stdlib migration CLI using Git plumbing.
- `tests/test_shard_proofs.py` — 28 offline synthetic-repository tests.
- `SHARD-MOVE-NOTES.md` — operation, recovery, limitations and real-tree counts.
- `NOTES.md` — this summary.

Switches/defaults: dry-run is the default; mutation requires `--apply` (off by
default). Defaults are `--kind proofs`, `--ref HEAD`, and `--batch 16` hex folders.
`--verify` and `--list-moves` are off by default. `--base` supplies an explicit
verification baseline when a migration trailer is unavailable. Existing writer
switches and other kinds remain unchanged. Applying to a checked-out branch
requires the entire selected directory to be excluded by sparse checkout;
alternatives are a bare repository or an unchecked-out local branch. Apply
requires POSIX locks (macOS/Linux).

Validation:

- `python3 -I tests/test_shard_proofs.py -v`: **28 passed**.
- `python3 -I tools/shard_proofs.py --dry-run --ref HEAD`: **passed** at
  `dc3e4257183b25cb8707272623ff7f855c0c03b8`. **81,132 moves**, **256 buckets**,
  **281–367 files per bucket**, **16 planned commits**, **zero collisions or
  duplicates**. No proof blobs were needed.
- Python syntax compilation and added-file whitespace checks: **passed**.
- TypeScript/site and Lean suites were not run; no dependencies/toolchains were
  installed. Unrelated Bash/Node suites were not run for this Python-only change.
  No requested Python check remains blocked.

Open questions: no implementation blockers. Maintainers still need to satisfy
the design's dual-read/writer/credit rollout gates and pause writers before an
actual migration. Remote divergence cannot be checked offline. Hard termination
before the recovery journal exists can require inspection of a stale index lock;
details are in `SHARD-MOVE-NOTES.md`.

The existing branch is `claude/tenx-shard-proofs-move` (the brief also mentioned
`claude/tenx-publisher-mirror`). It was not switched. HEAD remains `dc3e425`.
No network, dependency installs, real migration, worktree commit or push occurred;
test commits exist only in disposable repositories. No PR was opened. This
`[infra]` change and the eventual multi-file migration require maintainer/manual
merge.
