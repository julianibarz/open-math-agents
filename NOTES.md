# Build F: publisher mirror

Implemented behind `OMA_PUBLISHER_MIRROR=1`; unset/`0` retains the existing path. No project commit or remote push was made. Tests create disposable local repositories and push only to their local bare remotes.

## Changes

- `tools/writer_publish.py`, new `tools/writer_mirror.py`: verified bundle bootstrap and incremental imports, persistent publication refs, one main advertisement per ordinary turn, foreign-write delta repair, one batched missing-head fetch, index-based guards, local-first recovery, and bounded transport backoff. Definite atomic rejection fences and retires only the matching attempt under the publisher database lock; ambiguous outcomes retain the existing recovery/barrier/310-second release protection.
- `tools/writer_paths.py`: local batched blocker-path checks, with unknown commits remaining unknown.
- `tools/writer_admission.py`, `tools/batch_lib.sh`, `tools/site_batch.sh`: lane offers carry a SHA-256-addressed object-pack reference; packs are verified before import. Mirror-mode site offers skip staging-tag pushes/deletes, and the publisher skips tag sweeps. Missing objects leave rows pending.
- `tools/merger_loop.sh`: persistent `$ROOT/publisher-mirror/base`, environment forwarding and restart tracking. Existing `.github/merger-push-gap` remains the start-based push cadence.
- New `tests/test_writer_mirror.py`, `tests/run_publisher_offline.py`, and this `NOTES.md`.

Mirror mode raises the scan bound to 8,192 and the frontier/member ceiling to 1,500, still capped by the database. Site hydration uses bounded parallel reads without the old 256-blob/30-second cap; tree-building timeouts scale with file count. The singles chain remains capped at 200; 1,000+ files are supported through site/batch aggregation.

## Switches and defaults

| Setting | Default / meaning |
|---|---|
| `OMA_PUBLISHER_MIRROR` | Off; only `1` enables this path. |
| `OMA_MIRROR_URL` | Required bundle distribution base; HTTPS, local directory or `file://`. Manifest older than six hours holds publication. |
| `OMA_HEAD_INDEX_URL` | Required index location; no GitHub API fallback. |
| `OMA_HEAD_INDEX_MAX_AGE` | 900 seconds; valid range 1–21,600. Stale/malformed indexes hold without dropping rows. |
| `OMA_HEAD_INDEX_NON_DRAFT` | Off. Set `1` only after confirming the producer excludes drafts. The specified index shape has no draft flag, so otherwise PR/batch eligibility holds. Explicit per-row draft evidence is also supported. |
| `OMA_LANE_OBJECT_DIR` | Required writable pack spool for lane handoff; unset by default. Publisher reads it unless `OMA_LANE_OBJECT_URL` names its replicated HTTPS/local prefix. |
| `OMA_PUBLISHER_TURN_BYTES` | Mirror default 120,000,000; existing default-off value 40,000,000. Explicit overrides, including `0`, remain supported. |
| `OMA_SITE_BLOB_URL` / `OMA_SITE_BLOB_WORKERS` | Optional existing blob endpoint; mirror hydration defaults to 16 workers, bounded to 1–32. |
| `OMA_PUBLISHER_PREPARE_WORKERS` | Existing default 4, forwarded unchanged. |

Optional `OMA_MIRROR_TOKEN` authorizes reads only on the configured mirror's HTTPS authority; redirects are refused. Existing `OMA_SITE_BLOB_TOKEN` remains supported. No credentials are logged by the new downloader/pack transport.

## Validation

- `python3 -I tests/test_writer_mirror.py`: **17 passed**. Covers base/chain checksums, stale manifests/indexes, foreign writes, batched heads, pack handoff, 1,200-file trees, 1,100 parallel blob reads, definite rejection, unknown push outcomes, bounded waits, cadence, full publication and restart persistence.
- `python3 -I tests/run_publisher_offline.py`: **243 run, 169 passed, 74 skipped**. Five additional local HTTPS-server tests were deliberately excluded. The initial stdin-based runner could not spawn preparation workers; the checked-in file-based runner resolves that and passes.
- Python compilation of changed Python files, `bash -n` on changed shell files, and `git diff --check`: **passed**.
- `bash tests/test_publisher_lanes.sh`: could not complete on this Mac because GNU `sed -i`, `flock`, and PyYAML are unavailable; stopped after those environment failures. No packages installed.
- Real PostgreSQL migration/recovery tests, hosted GitHub/R2 integration, and HTTPS-server tests were not run. No JS/TypeScript changes; npm/Node checks were not needed.

## Remaining deployment work and questions

1. Confirm 035 rev 12; apply **036** (`stage_members=1500`, `credit_stop=25000`). Exercise the rejection-release SQL and mixed-lane publication against the real database before activation.
2. Provide durable publisher storage and a shared or replicated lane-pack spool. R2 upload/replication, write authentication, cache retention and stale-lock operations are deployment work, not implemented services. Confirm the index producer excludes drafts before asserting `OMA_HEAD_INDEX_NON_DRAFT=1`. Drain/convert older staging-tag-only site offers, or supply their blobs through the existing blob endpoint.
3. Follow assessment section 3E: roll all runners onto this code and wait for handover/>50 minutes; apply 036; enable mirror-backed singles with `.github/merger-publisher` and `.github/merger-push-gap`; observe 30 minutes; then enable `.github/publisher-lanes`. Keep `.github/site-gate` off initially. Set lane waits to at least `2 * gap_seconds + 300`, subject to job deadlines.
4. Roll back by deleting `.github/publisher-lanes`, then `.github/merger-publisher`; keep the running mirror configuration through drain/recovery. Retire legacy paths only after one clean hour. Update the assessment's zero-read criterion: this design intentionally permits one main probe per turn, one missing-head fetch, and exceptional recovery/foreign-write reads. Live throughput remains unmeasured.

An eventual `[infra]` PR requires a maintainer/manual merge. No PR was opened.
