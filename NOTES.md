Round 13 is implemented locally on `claude/tenx-publisher-on-r13`, based on `f23c9cde119`. No worktree commit, remote push, network access or installation.

Files changed:

- `tools/writer_publish.py`: mirror mode fetches every missing site blob through the existing bounded pool, with no 1,500-blob slice or shared 30-second deadline. Each read keeps its 10-second bound and each Git write its 10-second bound. Failed reads, hash mismatches and writes log the affected row, blob and a safe reason; missing objects keep the row held. Inventory failures explicitly hold the pass. A rate failure prevents queued reads, lets already-running reads finish, then stops the pass through the existing persisted backoff. Push and handoff deadlines now account for turn bytes.
- `tools/writer_mirror.py`: shared 150 MB turn default and mirror-only timeout scaling.
- `tools/writer_handoff.py`: byte-scaled pack generation, validation, installation, upload and download budgets. Pack generation also measures expanded object bytes so an offer larger than the configured allowance gets a matching budget.
- `tests/test_writer_publish_r13.py`: 15 offline regressions for 300 and 1,501 blobs, worker limits, reads beyond the former batch deadline, explicit holds, mid-batch rate failure and persisted backoff, defaults, actual pack-command budgets, long-push handoff safety, and switch-off comparisons with `5cb9ea8`.
- `tests/test_writer_mirror.py`, `tests/test_writer_handoff.py`: update existing default expectations.
- `NOTES.md`: this report.

Switches and defaults:

- No new switch. `OMA_PUBLISHER_MIRROR` remains OFF when unset or `0`; the new hydration, hold reporting and timeout behavior requires `1`.
- `OMA_SITE_BLOB_WORKERS` remains 16 by default, normalized to 1–32 workers. No additional concurrency setting.
- `OMA_PUBLISHER_TURN_BYTES` defaults to **150,000,000 bytes in both modes**: mirror ON changes from 120 MB, switch-off changes from 40 MB. Explicit values still override; `0` still disables the byte cap.
- The TURN_BYTES default is the only switch-off behavior change. With the mirror switch unset/`0`, the legacy serial reader retains its 256-blob slice, shared 30-second deadline and staging-tag fallback; push timeouts and other defaults remain as on `5cb9ea8`. Direct baseline comparisons cover unset and `0`.
- Rate backoff remains 300 seconds initially, doubling to 600 seconds, with existing jitter and persisted cooldowns.

Mirror timeouts use `ceil(old_seconds × max(40 MB, configured_turn_bytes, known_input_bytes) / 40 MB)`. An uncapped turn uses 150 MB as its timeout allowance; known larger pack inputs increase it. Width scaling is applied before byte scaling for pushes, including its former 300-second ceiling. All values below are seconds at the default 150 MB allowance.

| Operation | Previous budget | New mirror budget |
| --- | ---: | ---: |
| Pack object-size inventory | 180 | 675 |
| Pack generation | 300 | 1,125 |
| Pack validation: index-pack / verify-pack, each | 180 | 675 |
| Pack installation: index-pack | 180 | 675 |
| R2 upload | 300 | 1,125 |
| Pack download / readback, each | 30 | 113 |
| Push, up to 60 commits, default MERGER_PUSH_KILL=150 | 150 | 563 |
| Push, width ceiling (120–200 commits at that kill) | 300 | 1,125 |
| Push subprocess outer timeout, normal / widest | 170 / 320 | 583 / 1,145 |
| Persisted push-clock deadline, normal / widest | 160 / 310 | 573 / 1,135 |
| Handoff deadline, normal / widest | 330 / 330 | 593 / 1,155 |

Push TERM-to-KILL grace remains 5 seconds. A new mirror push stamps `max(330, push_kill + 30)` before staging and again immediately before transport; restart/recovery does not renew it. Startup's 330-second minimum is unchanged. The existing atomic owner lease still fences stale pushes. Pack downloads retain their 30-second socket inactivity timeout; per-site-blob bounds remain 10 seconds for reading and 10 seconds for writing. Unrelated maintenance/history limits are unchanged. Switch-off timeouts retain the previous budgets despite the explicitly requested larger byte default.

`tools/merger_loop.sh` is unchanged: `SLOTS=${SLOTS:-16}` and its `TARGET_SLOTS > SLOTS` capacity/clamp logic are upstream behavior outside this diff. `tools/verdict_one.sh` and `tools/merger_turn.py` are unchanged, also verified against `5cb9ea8`.

Offline tests ran with `python3 -B -I`, file-only Git transport, lazy fetching disabled, PostgreSQL tests disabled, network guards and the installed GNU date. Temporary fixture repositories were local only. Every writer Python suite and the related publisher/guard/receipt suites were loaded.

| Suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 24 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 35 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_publish_r9.py` | 10 | 0 | 0 |
| `test_writer_publish_r10.py` | 11 | 0 | 0 |
| `test_writer_publish_r11.py` | 13 | 0 | 0 |
| `test_writer_publish_r12.py` | 14 | 0 | 0 |
| `test_writer_publish_r13.py` | 15 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_publish.py` | 115 | 2 | 0 |
| `test_publisher_widen.py` | 21 | 10 | 0 |
| `test_writer_admission.py` | 24 | 27 | 0 |
| `test_publication_guard.py` | 6 | 0 | 0 |
| `test_publisher_recheck.py` | 0 | 35 | 0 |
| `test_group_receipt.py` | 3 | 0 | 0 |
| `test_writer_credit.py` | 26 | 13 | 1 |
| `test_publisher_e2e.py` | 0 | 1 | 0 |
| `test_publisher_e2e_lanes.py` | 0 | 2 | 0 |
| **Total** | **445** | **90** | **1** |

The sole failure is the previously recorded `test_run_capped_also_stops_what_gnu_timeout_started`: 6.006 seconds against a <4-second assertion on this Mac. `tools/writer_credit.py` is unchanged. All 15 new round-13 tests passed.

All four requested merger shell suites passed:

- `bash tests/test_merger_loop.sh`: 20 startup/export cases plus 3 checkpoint cases.
- `bash tests/test_merger_spacing.sh`: spacing checks plus 6 handoff cases.
- `bash tests/test_merger_warm_restore.sh`: passed.
- `bash tests/test_pending_publish.sh`: passed.

Both additional writer shell suites were attempted: `test_writer_trial.sh` passed trial-control checks but its supervisor checks were blocked by missing `flock`; `test_writer_admission_shadow.sh` could not run its worker checks for the same reason. No installation was attempted.

Offline exclusions: 90 PostgreSQL-dependent skips; five HTTPS-server tests and four credit transport/socket tests excluded to honor no network. Live PostgreSQL/GitHub/R2 integration tests were not run. In-memory compilation of all six changed Python files, shell syntax checks and `git diff --check` passed. The temporary offline harness, logs and test residue were removed.

Open questions: none for round 13. The existing credit timing failure and missing `flock` remain outside scope. No PR was created; an eventual `[infra]` PR requires maintainer/manual merge.


---

Round 13b: the round-12 P1 permission-error classification fix is implemented locally. All pre-existing uncommitted round-13 hidden-caps work is preserved. The actual branch remains `claude/tenx-publisher-on-r13`, at `f23c9cde119`; no branch switch was made.

Files changed in this round:

- `tools/writer_mirror.py`: HTTP 403 alone no longer means rate limiting. A 403 requires rate evidence: `x-ratelimit-remaining: 0`, `Retry-After`, rate-limit wording, secondary-rate-limit wording, or abuse-detection wording. HTTP headers are normalized into diagnostic lines so both header evidence and body evidence are recognized. HTTP 429 behavior is retained.
- `tests/test_writer_mirror_r2.py`, `tests/test_writer_publish_r9.py`, `tests/test_writer_publish_r10.py`, `tests/test_writer_publish_r12.py`: plain 403 expectations now preserve non-rate handling; throttling fixtures carry rate evidence.
- `tests/test_writer_publish_r13b.py`: nine offline regressions covering classification, HTTP readers, switch-off behavior and persisted restart behavior. JSON permission errors and HTML Forbidden each allow simulated site publication across 121 restarts, just like 404. Both the turn-start and final-check head-index reads are exercised. Each of the five rate signals instead preserves the 300/600-second cooldown across 121 restarts. The two permission-publication regressions fail against the original r12 classifier, confirming they detect the reviewed defect.
- `NOTES.md`: this update.

The existing optional-head-index fallback in `tools/writer_publish.py` already handles non-rate download failures at turn start and final check. Correct classification now reaches that fallback; no additional publication-path change was needed for round 13b.

Switches and defaults: no new switch. All new behavior requires `OMA_PUBLISHER_MIRROR=1`; unset and `0` remain OFF and retain legacy handling. This round adds no switch-off behavior change. The pre-existing round-13 150 MB default in both modes is preserved.

Offline rerun: all 15 writer Python suites plus six related publisher/guard/receipt suites were loaded using `python3 -B -I`, file-only Git transport, disabled lazy fetching, disabled PostgreSQL integration, network guards and the installed GNU date. Writer suites: **424 passed, 42 skipped, one pre-existing failure**. Related suites: **30 passed, 48 skipped, zero failures**. Combined: **454 passed, 90 skipped, one failure, zero errors**; nine network-dependent tests were excluded.

| Suite | Passed | Skipped | Failed | Excluded |
| --- | ---: | ---: | ---: | ---: |
| `test_writer_admission.py` | 24 | 27 | 0 | 0 |
| `test_writer_credit.py` | 26 | 13 | 1 | 4 |
| `test_writer_finalize.py` | 35 | 0 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 | 0 |
| `test_writer_mirror.py` | 24 | 0 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 | 0 |
| `test_writer_publish.py` | 115 | 2 | 0 | 5 |
| `test_writer_publish_on.py` | 8 | 0 | 0 | 0 |
| `test_writer_publish_r10.py` | 11 | 0 | 0 | 0 |
| `test_writer_publish_r11.py` | 13 | 0 | 0 | 0 |
| `test_writer_publish_r12.py` | 14 | 0 | 0 | 0 |
| `test_writer_publish_r13.py` | 15 | 0 | 0 | 0 |
| `test_writer_publish_r13b.py` | 9 | 0 | 0 | 0 |
| `test_writer_publish_r9.py` | 10 | 0 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 | 0 |
| `test_publisher_widen.py` | 21 | 10 | 0 | 0 |
| `test_publication_guard.py` | 6 | 0 | 0 | 0 |
| `test_publisher_recheck.py` | 0 | 35 | 0 | 0 |
| `test_group_receipt.py` | 3 | 0 | 0 | 0 |
| `test_publisher_e2e.py` | 0 | 1 | 0 | 0 |
| `test_publisher_e2e_lanes.py` | 0 | 2 | 0 | 0 |
| **Total** | **454** | **90** | **1** | **9** |

The sole Python failure remains `test_writer_credit.DurableCreditTest.test_run_capped_also_stops_what_gnu_timeout_started`: 6.006 seconds against a <4-second assertion on this Mac, matching the previously recorded failure. Neither `tools/writer_credit.py` nor its tests changed.

All four requested merger shell suites passed:

- `bash tests/test_merger_loop.sh`: 20 startup/export cases and three checkpoint cases.
- `bash tests/test_merger_spacing.sh`: ordinary spacing checks and six handoff cases.
- `bash tests/test_merger_warm_restore.sh`: passed.
- `bash tests/test_pending_publish.sh`: passed.

The two additional writer shell suites were attempted again: `test_writer_trial.sh` passed its trial-control checks, then could not run the supervisor checks because `flock` is missing; `test_writer_admission_shadow.sh` hit the same missing dependency. No installation was attempted.

Unavailable offline: 90 PostgreSQL-dependent tests were skipped; five HTTPS-server tests and four credit transport/socket tests were excluded to honor no network. Live PostgreSQL/GitHub/R2 integration was not run. In-memory compilation of all 11 changed/new Python files, syntax checks for all six attempted shell suites, and `git diff --check` passed. Temporary test harness, logs and fixtures were removed after recording these results.

Open questions: none for this fix. The pre-existing credit timing failure and missing `flock` remain outside scope. `tools/verdict_one.sh` and `tools/merger_turn.py` are unchanged. No network access, installation, worktree commit, remote push or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.
