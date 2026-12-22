# Build F round 2

Implemented the publisher/handoff P1 fixes from both reviews and the inbox contract. Branch remains `claude/tenx-publisher-mirror`, HEAD `e36bf28`; no worktree commit or external push was made. No network access or installations were used. Tests use disposable local Git fixtures.

## Changes and files

- `tools/writer_mirror.py`: validates heads.json v1, observation freshness, watermark coverage and main tip. `complete=false`, missing entries and `state!=ok` hold affected PRs. Each offered SHA must independently match its own `refs/pull/N/head` advertisement; final publication also checks live open/draft/base state. The index cannot authorize a different PR's head.
- `tools/writer_publish.py`: restores persisted 900-second missing-object expiry for PR/site/batch offers, including offline passes; stops shallow review-checkout imports; uses one bounded named-head fetch with refused-ref isolation. Preserves 429/403/5xx backoff classification. Main repair is limited to one fetch per push attempt, only on a foreign-write mismatch; waiting/rejection recovery uses advertisements and local history. Confirmed foreign-main fences retain ownership without another main fetch.
- `tools/writer_mirror.py`: cleans owned stale index/shallow locks under a process lock inherited by Git children; timed-out Git groups are killed together. Old shallow boundaries are removed only after the reachable graph verifies complete. Checkout HTTP authentication is inherited in memory, with matching-origin checks, rather than copied into persistent storage.
- New `tools/writer_handoff.py`: producer and consumer share pack validation: 500 MB compressed, 100,000 objects, 2 GB expanded. Packing is streamed and cannot lazy-fetch. Spool capacity is 4 GB/4,096 files; repository objects are capped at 40 GB/200,000 files/2,048 packs. Bundle cache is capped at 20 GB/128 manifest entries; obsolete cached bundles and scratch head refs are retired. Capacity exhaustion holds safely. Site blob reads and pack hydration scheduling are bounded.
- New `tools/writer_finalize.py`: the publisher alone invokes Build C after confirmed publication and on restart from its own journal. It reconstructs exact receipt identities and first landing L, preserves later observed tip U, synchronizes a bounded existing main-index delta, and calls `finalize_landed` separately per receipt. Durable cursors and retry rows isolate failures/conflicts. Site commits retain per-receipt `Receipt:` trailers and the final `Published-by:` marker; Build C mode requires complete receipt attribution before landing.
- `tools/merger_loop.sh`: tracks the new publisher modules for restart and forwards the final-credit switch. Tests changed/added: `tests/test_writer_mirror.py`, `tests/test_writer_mirror_r2.py`, `tests/test_writer_handoff.py`, `tests/test_writer_finalize.py`. This `NOTES.md` is updated; the pre-existing `NOTES-INBOX.md` edit is preserved.

**P1-6: owned by landing thread.** `site_batch.sh` and `batch_pr.sh` lane fetch paths were not edited. F's pack handoff does not rely on lane staging-tag pushes or incidental lazy fetches.

## Switches and defaults

- `OMA_PUBLISHER_MIRROR`: OFF unless exactly `1`; legacy behavior remains on the unset/`0` path.
- `OMA_MIRROR_FINAL_CREDIT`: OFF unless exactly `1`; requires mirror mode and active sole-publisher ownership. F supplies `OMA_MAIN_WRITER=sole-publisher` only during its reporting adapter call, restoring the prior environment afterward; it is not exported to lanes.
- Existing `OMA_MIRROR_URL`, `OMA_HEAD_INDEX_URL` and `OMA_LANE_OBJECT_DIR` configure enabled inputs; optional `OMA_LANE_OBJECT_URL` supplies replicated packs. `OMA_HEAD_INDEX_MAX_AGE` now defaults to 600 seconds. `OMA_HEAD_INDEX_NON_DRAFT` is no longer sufficient evidence; live status is required.
- No switch was enabled. Existing push-gap controls remain authoritative. Ordinary turns probe publication refs once; PR publication adds a live head advertisement and status batches of up to 32 PRs. Missing heads use at most one fetch of 64 named refs; ordinary main fetches remain zero.

## Offline validation

- `python3 -I tests/test_writer_mirror.py`: **17 passed**.
- `python3 -I tests/test_writer_handoff.py`: **17 passed**.
- `python3 -I tests/test_writer_finalize.py`: **20 passed**, including the current sibling Build C function with a fake reporting transport and L followed by U.
- `python3 -I tests/test_writer_mirror_r2.py`: **37 passed**, including independently verified obsolete local offers, authentication, lock/child ownership, poisoned refs, expiry/restart, shallow migration, fencing and finalization wiring.
- `python3 -I tests/run_publisher_offline.py`: **243 run, 169 passed, 74 skipped**; five local HTTPS-server tests deliberately excluded. Targeted default-off recovery/rollback rerun: **5 run, 4 passed, 1 skipped**.
- Python AST parsing, Bash syntax checks for `merger_loop.sh`, `batch_lib.sh`, `site_batch.sh`, and `git diff --check`: passed. Lane fetch files are unchanged relative to HEAD.
- Not run: PostgreSQL/service integration and the full lane shell harness (`psql`, `flock`, PyYAML unavailable); live GitHub/R2/D1 tests and HTTP-server fixtures (no network); npm/TypeScript build (`node_modules` absent, installs prohibited). No JavaScript/TypeScript changes require Node tests.

## Open deployment requirements and limits

- Land the current Build C interface alongside F and provide its existing authorized `batch-pr.yml@refs/heads/main` OIDC reporting context. No workflow identity was broadened. Missing interface/authentication or an incomplete initial main index keeps receipts queued; F does not reset someone else's index sync.
- Provision durable repository/journal storage and pack replication. Safe capacity limits deliberately hold rather than delete pending objects; repository compaction is operator work. Spool retirement requires a complete authoritative pending-digest set and a one-hour producer grace.
- A cold checkout still requires a valid complete mirror bundle. Missing history needed for recovery holds until supplied. Live throughput, distributed failure recovery and finalization-to-payout behavior still need rollout validation.

An eventual `[infra]` PR requires maintainer/manual merge. No PR was opened.
