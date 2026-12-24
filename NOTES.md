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
