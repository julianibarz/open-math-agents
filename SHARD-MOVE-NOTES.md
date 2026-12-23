# Proof tree migration

`tools/shard_proofs.py` implements the move portion of `SHARD-DESIGN.md`, with
the brief's requested batching instead of the design's single bulk commit.
The layout is `<kind>/<sha256(utf8(full_stem))[:2]>/<full_stem>.lean`.
Only the final `.lean` suffix is removed before hashing; dots, `.R<n>` and
`.H<n>` components remain part of the stem. Hex prefixes are lowercase.

## Commands and defaults

Run from any directory inside the repository with Python 3.9 or newer and Git;
the examples below use paths relative to the repository root. No packages are
required. Applying uses POSIX advisory locks, supported on macOS/Linux.

```sh
# Read-only; these two commands are equivalent.
python3 -I tools/shard_proofs.py
python3 -I tools/shard_proofs.py --dry-run --ref HEAD --kind proofs --batch 16

# Optional complete path/blob diff. Default output has aggregate and bucket counts.
python3 -I tools/shard_proofs.py --list-moves

# Explicit mutation, for a future maintainer-run migration only.
python3 -I tools/shard_proofs.py --apply --batch 16 --verify

# Alternatively update an existing local branch not checked out elsewhere.
python3 -I tools/shard_proofs.py --apply --ref migration-branch --verify

# Read-only verification after applying.
python3 -I tools/shard_proofs.py --verify
python3 -I tools/shard_proofs.py --verify --ref migration-branch --base PRE_MOVE_COMMIT
```

- `--apply` defaults to **off**. Without it, no trees, commits, refs, index or
  worktree files are written. `--verify` alone is also read-only.
- `--kind` defaults to `proofs`; `statements` and `reductions` require explicit
  selection. A run touches only the selected kind's tree and its ancestors.
- `--batch` defaults to 16, accepts 1–256, and partitions the fixed ordered
  sequence `00` through `ff` into consecutive ranges. Empty/completed ranges
  create no commit. `--batch 256` requests one commit for all remaining buckets.
- `--ref` defaults to `HEAD`. Dry-run accepts a commit/tree-ish resolving to a
  commit; apply accepts only an existing direct local branch. Detached HEAD is
  read-only unless an explicit local branch is supplied. Apply requires an exact,
  case-sensitive full refname match after expanding a short branch name; case
  variants, ambiguous patterns, revision expressions and symbolic aliases fail
  before recovery or tree/commit creation.
- `--list-moves` and `--verify` default to off. Structural, collision and
  name/blob/mode conservation checks always run during apply, including a final
  check of the published ref. `--verify` additionally reports the attestation.
- No writer/reader integration or `.github/shard-layout` switch is changed.

## Safety and verification

Tree construction uses `ls-tree`, `mktree --missing`, `commit-tree` and
compare-and-swap `update-ref`. No blob content is read or checked out. Missing
blobs are allowed; missing necessary trees/commits cause failure. All Git
subprocesses disable lazy fetching, transport protocols, hooks, signing and
filesystem-monitor hooks. The tool never pushes or invokes a network command.
Every tree listing uses `--full-tree`, so snapshots include the entire tree even
from a subdirectory. Verification refuses an empty logical listing when the
baseline contains Lean entries.

Every `.lean` entry must be a regular file at a flat or correctly hashed
storage path. Wrong shards, nested Lean paths, blocked bucket directories,
target collisions, differing duplicate blobs, differing duplicate modes and
two logical names targeting one path cause a nonzero exit before publication.
Identical flat/sharded entries are reported as already moved; apply deletes
only the redundant flat entry. Modes are preserved along with blob IDs.
README and other non-`.lean` entries retain their paths, modes and object IDs,
including metadata nested inside existing buckets. Other top-level tree entries
retain their exact IDs.

Each batch commit names its hex range and has `Shard-Migration: <kind> v1`,
`Shard-Base: <original-commit>` and `Shard-Buckets:` trailers. Resume recognizes
the current tree and retains the original baseline from migration trailers
throughout the tip's ancestry, including across ordinary commits and merges.
Conflicting recorded baselines fail closed; a later trailer cannot reset the
baseline to a partially migrated tree.
Verification compares the complete logical-name/blob/mode mapping, requires
zero flat Lean entries, and checks metadata and all other root paths against
that baseline. Thus an accidental omission, extra logical name or changed blob
cannot pass. Explicit `--base` must be an ancestor and agree with any recorded
baseline. If no ancestor records a migration baseline, standalone verification
requires `--base`; it does not claim to verify historical blob identity against
the current tree itself. A new apply starting from a mixed layout includes
already sharded names in its baseline.

Apply refuses staged, tracked or untracked changes, symbolic target refs,
branches checked out in another worktree, and target refs behind or diverged
from their locally recorded upstream. It rejects case variants of `HEAD`, branch
arguments, worktree checkout refs, and branch tracking config. All worktrees are
enumerated with `git worktree list --porcelain -z` before recovery and at each
publication guard; upstream resolution uses the exact validated branch ref.
These alias checks apply on every filesystem. No upstream fetch occurs; remote
state cannot be assessed offline. Ref movement during a run fails the atomic old-OID
check. Intervening changes that disagree with a recorded baseline also fail
verification; pause other writers for the migration. Untracked-file checks cover
the entire worktree even when invoked from a subdirectory.

For a checked-out target branch, exclude the **entire selected directory** from
the working tree with sparse checkout before applying. The script refuses a
materialized directory rather than leaving old files behind or fetching new
ones. It updates the sparse index with object IDs only, under the index lock,
and verifies the prepared index against the new commit before publication.
A bare repository or an unchecked-out `--ref` needs no index update.

A process lock prevents concurrent migration/recovery in the same worktree.
Git subprocesses inherit that lock, preventing recovery while an in-flight Git
command whose parent was killed is still running.
Index preparation uses a private `shard-proofs-prepare/` directory beside the
index. Its ownership marker is hard-linked to `index.lock` before copying the
index, so recovery can safely discard an interrupted copy or Git index update
even after abrupt process exit. The completed index and journal are flushed;
the journal is installed by atomic rename before ref publication. Partial journal
writes remain private and are discarded during recovery. A synchronous failed
ref compare-and-swap releases the owned lock when the new tip was not published.

Re-run the same `--apply --kind ... --ref ...` command to recover. Completed batches
remain committed, pending ranges continue, and a completed tree creates no
further commits. Recovery refuses externally changed published refs/indexes and
never removes another writer's lock. Complete journals from the previous script
version remain recoverable. Legacy unjournaled locks or torn legacy journals
still require manual inspection; ownership of such state cannot be inferred.

## Real HEAD dry-run (2026-12-23)

Commands: `python3 -I tools/shard_proofs.py --dry-run --ref HEAD` from the root,
and `python3 -I shard_proofs.py --dry-run --ref HEAD` from `tools/`.
Both exit statuses: **0**; complete stdout/stderr are byte-for-byte identical.
Only tree/commit identifiers and tree entries were needed.

| Measurement | Result |
| --- | ---: |
| HEAD | `26bd1209119e37048a0ceedb1ebc7a2e05c23c43` |
| Logical names / flat `.lean` files | 81,132 |
| Planned moves | 81,132 |
| Already sharded | 0 |
| Identical duplicates | 0 |
| Collisions or invalid paths | 0 |
| Buckets used | 256 / 256 |
| Smallest bucket | 281 |
| Largest bucket | 367 |
| Planned deletions / additions | 81,132 / 81,132 |
| Pending batches at the default size | 16 |

The command reports counts for all 256 buckets. This is a newer baseline than
the design note's 81,000-proof measurement. No real migration was applied.

## Offline validation

`python3 -I tests/test_shard_proofs.py`: **42 tests passed** (212.342 seconds). Coverage includes
read-only reports, collisions, identical duplicates, exact batch order, complete
and partial reruns, interruption before/after ref publication, altered-index
recovery refusal, concurrent migration/ref races, verification corruption,
README/metadata preservation, full dotted/reduction stems, UTF-8 names,
independent kinds, sparse index cleanliness, other refs, dirty/diverged refusal,
missing blobs in a partial repository, and an audited Git-plumbing command list.
Round 2 adds KeyboardInterrupt and abrupt-exit probes at every executed
publication line, partial index-copy and journal-write interruptions, recovery
of legacy journals, lock retention by an in-flight Git child after its parent is
killed, preservation of unrelated locks, sparse compare-and-swap
failure cleanup, original-baseline recovery across ordinary commits and merges,
rejection of dropped/changed proofs and reset baselines, exact-case/direct-ref
checks, and repository-wide untracked-file checks from a subdirectory. All
synthetic repositories are disposable temporary directories.

Round 3 adds identical root/nested dry-run and verification results for flat,
migrated and corrupted trees, including refusal after one or all proofs are
dropped. Apply regressions refuse `head`/`Head` even when a branch named `head`
exists, case-variant branch arguments and current checkouts, exact or
case-variant linked-worktree checkouts, and case-variant tracking config before
recovery. Exact-case upstream config still enforces the behind/diverged guard.
Checkout aliases are created with `symbolic-ref` so the regression covers the
same recorded Git state on both case-sensitive and case-insensitive filesystems.

Real-HEAD `--verify --ref HEAD --base HEAD` from both the root and `tools/`
returns the same expected exit **1**: **81,132 flat `.lean` entries remain**.
This unmigrated tree can no longer be falsely verified as zero logical names
from a subdirectory. The six targeted regression/audit tests also passed.

Python AST syntax and `git diff --check` checks passed. No dependency installs
were performed. TypeScript/site and Lean checks were not run for this Python-only
change. No Bash/Node source
changed, so unrelated Bash/Node suites were not run. No requested Python check
remains blocked.

## Rollout and review

The worktree was already on `claude/tenx-shard-proofs-move`, matching the brief's
heading rather than its later `claude/tenx-publisher-mirror` reference. The branch
and HEAD were left unchanged. Apply tests create commits only in disposable
synthetic repositories.

Before an actual rollout, maintainers must complete the design's dual-read and
writer/credit/audit integration and coordinate a writer pause. Migration trailers
provide an audit marker; this patch does not teach other tools to consume it.
The script change is an `[infra]` contribution requiring maintainer merge.
Actual multi-file proof migration commits also require manual maintainer merge;
they do not meet the single-new-file check-proof rule. No PR was created and no
issue number was supplied.
