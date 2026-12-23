# Proof tree migration

`tools/shard_proofs.py` implements the move portion of `SHARD-DESIGN.md`, with
the brief's requested batching instead of the design's single bulk commit.
The layout is `<kind>/<sha256(utf8(full_stem))[:2]>/<full_stem>.lean`.
Only the final `.lean` suffix is removed before hashing; dots, `.R<n>` and
`.H<n>` components remain part of the stem. Hex prefixes are lowercase.

## Commands and defaults

Run from the repository root with Python 3.9 or newer and Git. No packages
are required. Applying uses POSIX advisory locks, supported on macOS/Linux.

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
  read-only unless an explicit local branch is supplied.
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
the current tree and retains the original baseline from the tip's trailer.
Verification compares the complete logical-name/blob/mode mapping, requires
zero flat Lean entries, and checks metadata and all other root paths against
that baseline. Thus an accidental omission, extra logical name or changed blob
cannot pass. Explicit `--base` must be an ancestor and agree with any recorded
baseline. If the current tip has no migration trailer, standalone verification
requires `--base`; it does not claim to verify historical blob identity against
the current tree itself. A new apply starting from a mixed layout includes
already sharded names in its baseline.

Apply refuses staged, tracked or untracked changes, symbolic target refs,
branches checked out in another worktree, and target refs behind or diverged
from their locally recorded upstream. No upstream fetch occurs; remote state
cannot be assessed offline. Ref movement during a run fails the atomic old-OID
check. Intervening changes that disagree with a recorded baseline also fail
verification; pause other writers for the migration.

For a checked-out target branch, exclude the **entire selected directory** from
the working tree with sparse checkout before applying. The script refuses a
materialized directory rather than leaving old files behind or fetching new
ones. It updates the sparse index with object IDs only, under the index lock,
and verifies the prepared index against the new commit before publication.
A bare repository or an unchecked-out `--ref` needs no index update.

A process lock prevents concurrent migration/recovery in the same worktree.
A journal beside the index recovers interruptions immediately before or after
ref publication; re-run the same `--apply --kind ... --ref ...` command. Completed
batches remain committed, pending ranges continue, and a completed tree creates
no further commits. Recovery refuses externally changed refs/indexes. A hard
kill during index preparation before the journal is written can leave Git's
ordinary `index.lock`; inspect it and ensure no writer is active before removing
a stale lock. Torn journals fail closed. The tool never guesses ownership of an
unrecognized lock or overwrites conflicting recovery state.

## Real HEAD dry-run (2026-12-23)

Command: `python3 -I tools/shard_proofs.py --dry-run --ref HEAD`.
Exit status: **0**. Only tree/commit identifiers and tree entries were needed.

| Measurement | Result |
| --- | ---: |
| HEAD | `dc3e4257183b25cb8707272623ff7f855c0c03b8` |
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

`python3 -I tests/test_shard_proofs.py -v`: **28 tests passed**. Coverage includes
read-only reports, collisions, identical duplicates, exact batch order, complete
and partial reruns, interruption before/after ref publication, altered-index
recovery refusal, concurrent migration/ref races, verification corruption,
README/metadata preservation, full dotted/reduction stems, UTF-8 names,
independent kinds, sparse index cleanliness, other refs, dirty/diverged refusal,
missing blobs in a partial repository, and an audited Git-plumbing command list.
All synthetic repositories are disposable temporary directories.

Python syntax compilation and whitespace checks passed. No dependency installs
were performed. TypeScript/site and Lean checks were not run for this Python-only
change; their dependencies/toolchains were not installed. No Bash/Node source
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
