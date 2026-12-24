Completed, uncommitted on `claude/tenx-mirror-base-artifact`, based on HEAD `8ae980f9b95`. No branch switch, installs, commits or pushes. An eventual `[infra]` PR requires maintainer merge; none was opened.

Removed the temporary schema adapter. Byte comparisons now use the committed HEAD producer and real `mirror_manifest.py`, checking both the unchanged default R2 route and artifact builds against matching baseline inputs.

Changed files:

- `.github/workflows/mirror-base.yml`: opt-in artifact build, disk selection and direct upload from the output directory.
- `.github/workflows/mirror-base-publish.yml`: explicit later publication, provenance checks and disk selection.
- `tools/mirror_snapshot.sh`: artifact routes, disposable build repository and streamed R2 verification.
- `tools/mirror_artifact.py`: artifact validation, bounded streaming hash and free-space selection.
- `tools/mirror_publish_dir.sh`: publication and credential-free dry-run entry point.
- `tools/MIRROR.md`: usage, disk assumptions and limitations.
- `tests/test_mirror.sh`: artifact integration and transport/disk assertions; existing full-suite checks retained.
- `tests/test_mirror_artifact.py`: real-baseline parity, integrity, publication and disk regression coverage.
- `NOTES.md`: this summary.

Switches/defaults: dispatch still defaults to `store=r2`; schedules retain direct R2 publication. Artifact creation requires `store=artifact` or `OMA_MIRROR_STORE=dir`. `OMA_MIRROR_EPHEMERAL_BASE` defaults to `0`; the artifact workflow sets it to `1`. Publication requires an explicit workflow dispatch or `mirror_publish_dir.sh DIR`. Default R2 disk/transport behavior is unchanged.

All completed mirror tests used GNU coreutils first on PATH, Homebrew Bash and `/opt/homebrew/opt/util-linux/bin`. `flock` is installed there but missing from the original PATH. The clean baseline export contained 13 test/dependency files, each verified byte-identical to HEAD.

| Test | Result |
| --- | --- |
| Full suite before this follow-up, with restored baseline files | 2 failures |
| Full suite against clean HEAD export | Same 2 failures |
| Full suite after changes | Same 2 failures |
| Updated `--artifact-only` suite | Passed |
| Shell/Python syntax, both workflows' YAML parsing, `git diff --check` | Passed |

Every remaining full-suite failure is **(b), pre-existing on HEAD**:

1. `mktemp failure did not exit before trap/fixtures`: `test_ws_cache_fetch.sh` reaches the intercepted trap and returns 99 instead of 1. A separate check confirms `test_batch_setup.sh` has the same defect in both trees.
2. `generated bootstrap stale`: `mirror_workflow.py --check` cannot find its required `_map_throttled`, `git_told` and `git_wait` helpers in the committed `batch_lib.sh`.

No **(a), change-caused failures** remain. During development, a new parity assertion compared different Git repository starting states; it was corrected to compare identical starts against the real baseline, retaining exact byte equality. Initial exploratory runs that globally disabled local lazy fetching were interrupted and rerun with normal fixture settings. No test was weakened.

Artifact checks cover corruption/truncation, multipart publication, streaming size/hash/status/transport failures, unchanged manifest bytes, provenance, concurrency and stale-state guards. They also check source-clone removal before verification and disk selection/fallback/refusal.

Estimated artifact disk peak falls from **12.3 GB to about 8.2 GB plus overhead**: only the script-owned source clone is deleted before full bundle import/fsck; staging renames the bundle; publication hashes the R2 response without saving another bundle. The multipart part remains bounded to 64 MiB and hash reads to 1 MiB.

Neither `/mnt` nor `/` has an assumed amount of free disk on `ubuntu-latest`. Both artifact workflows log `df -h / /mnt`, prefer `/mnt/oma`, fall back to `$RUNNER_TEMP` (normally on `/`), and require **12 GiB free on one filesystem**. They never add the two capacities together. This leaves roughly 4.7 GB beyond the two-store estimate.

Open checks: actual hosted-runner free space, full-size peak usage, live Actions/R2 transfers and account artifact quotas remain unverified offline. `actionlint` is unavailable; no installation was attempted. Node/site tests are not applicable to these changes. Artifact retention remains three days; artifacts older than six hours need the existing incremental refresh.

An initial `git archive` unexpectedly attempted a lazy fetch and failed DNS; no external data was retrieved. Subsequent exports and tests restricted Git to local files.

Diff including new files: **9 files, +898/-21 lines**.

## 2026-12-24: base build timeout and unchecked checkpoint

Implemented on `claude/tenx-mirror-base-artifact` at `19fead36810`, without network access, installs, commits or pushes. An eventual `[infra]` PR requires maintainer merge; no PR was opened.

Files changed:

- `tools/mirror_snapshot.sh`: base-only auto threading, 256m packing window, strict import plus connectivity checking, longer slot, six phase logs, and build/check resume.
- `tools/mirror_artifact.py`: unchecked checkpoint metadata/validation and direct strict indexing of the bundle's pack.
- `.github/workflows/mirror-base.yml`: separate build, unchecked upload, check, and final upload steps; 355-minute job limit.
- `tools/mirror_workflow.py`: assertions for the hand-maintained base workflow and a standalone `--check-base` check. Its existing generator still owns only the batch bootstrap.
- `tests/test_mirror.sh` and `tests/test_mirror_artifact.py`: regression coverage for threading, unchanged incremental settings, slots, phase logs, split/resume, checksum/size/state rejection, malformed objects, missing links, failed checks, disk reuse, and rejection of unchecked input by the publisher.
- `NOTES.md`: this appended summary.

Base creation uses `pack.threads=0` and `pack.windowMemory=256m`. Base import passes the bundle's pack file descriptor directly to `git index-pack --stdin --strict --threads=0` with `pack.threads=0`, followed by `GIT_NO_LAZY_FETCH=1 git fsck --connectivity-only --no-dangling` in a fresh repository. Indexing hashes every object and checks object syntax and links; the final traversal checks connectivity from the installed main tip. There is no separate full fsck for bases.

The explicit index-pack fallback is intentional: Git's bundle-unbundle path does not forward `transfer.fsckObjects=true` as strict indexing. Local Git 2.54 tracing showed `index-pack --fix-thin --stdin`, and a real malformed-commit probe was accepted by unbundle with that setting but rejected by explicit `--strict`. Local Git documentation describes strict object/link checking and automatic delta threads; auto indexing can cap itself at three threads, so the estimate does not assume fourfold speedup.

Switches and defaults:

- `OMA_MIRROR_BASE_PHASE=build|check` is restricted to `--base` with `OMA_MIRROR_STORE=dir`. Unset (or `both`) runs the complete pipeline in one invocation, including the default R2 route. The artifact workflow sets the two phases explicitly.
- Build stops after bundle verification and saves `OMA_MIRROR_STATE/unchecked/base.bundle` plus `unchecked.json`, containing `status=unchecked`, tip, SHA-256, size and fetch timestamp. It emits no manifest. Check verifies this state, imports/checks the bundle without fetching or repacking, and only then produces the ordinary artifact and manifest.
- The separate `mirror-base-unchecked` upload has three-day retention, compression level zero, the existing pinned action SHA, and an `always()` condition gated by outputs set only after both checkpoint files exist. Final `mirror-base` upload requires successful checking. Existing artifact validation and publication reject the unchecked directory because it has no manifest.
- Checkpointing uses same-filesystem rename; indexing reads the pack in place; final staging reuses the bundle through the existing hardlink/rename mechanism. Tests confirm the checkpoint and final bundle share an inode. The 24 GiB workspace gate and existing allocation checks remain active.
- The base slot is 20,400 seconds (outer timeout 20,410 seconds); incremental remains 880, seed/publication remain 10,780, and the base fetch cap remains 3,600. Artifact build/check steps each allow 165 minutes, and the two uploads each allow 10: 350 minutes within the 355-minute job.
- Stderr reports `fetch`, `bundle-create`, `bundle-verify`, `unbundle`, `object-check`, and `connectivity`, with UTC timestamp, elapsed seconds since the current script invocation, and bytes. Import and object validation finish together because strict indexing combines them. Incremental, seed and publish-dir behavior is otherwise unchanged.

Offline checks used the already installed GNU coreutils, Homebrew Bash and util-linux on PATH. The comparison baseline was a frozen, byte-exact export of the required files from `19fead36810`.

| Check | Before | After |
| --- | --- | --- |
| `bash tests/test_mirror.sh` | 2 failures | Same 2 failures; 0 new |
| `python3 tests/test_mirror_artifact.py` | Passed, 0 failures | Passed, 0 failures |
| `python3 tools/mirror_workflow.py --check` | Failed | Same existing failure |
| `python3 tools/mirror_workflow.py --check-base` | Not available | Passed |
| Shell/Python syntax, workflow YAML parsing with Ruby Psych, `git diff --check` | — | Passed |

The two remaining full-suite failures are `mktemp failure did not exit before trap/fixtures` (the existing `test_ws_cache_fetch.sh` guard) and `generated bootstrap stale` (`batch_lib.sh` lacks helpers required by the existing generator). The brief reported 20 pre-existing failures; that count was not reproduced in this configured environment. No newly added test fails. Initial runs with the native macOS PATH encountered GNU utility incompatibilities; those runs are excluded from the comparable counts above. No unrelated baseline failure was changed. `actionlint` is unavailable and was not installed.

**Run-time estimate: roughly 90–180 minutes**, including the two artifact uploads. A planning breakdown is 40–70 minutes for fetch/create/verify versus the observed 78, 40–90 minutes for strict import plus connectivity versus the incomplete >101-minute old import/full-fsck phase, and 10–20 minutes for checkpoint hashing/staging and uploads. Fetch and disk I/O do not scale with thread count; packing/delta resolution can improve, and strict import avoids the repeated full-object scan. The old second phase has only a lower-bound measurement, so this range is a rough estimate, not a measured upper bound.

Open questions: full-size hosted-runner elapsed time, peak RAM/disk use, and artifact upload throughput still need a live run. Functional validation here used Git 2.54; Git 2.40 was not separately available for execution. No open implementation blocker remains.
