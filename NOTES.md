# Publisher prepare-pool stall fix — 1947f48

Implemented locally in the requested worktree. Its actual branch is `claude/tenx-rehearsal` at `1947f484b46`, matching the brief's opening reference; no branch change, worktree commit, remote push, network access or installation. Existing harness files and prior notes are preserved.

Files changed for this fix:

- `tools/writer_publish.py`: spawn workers watch a pipe whose write end belongs only to their publisher. Publisher death (including SIGKILL) or pool closure produces EOF; the daemon watcher exits the worker and releases its claim flock. Broken initialization/submission, timeouts and unknown slot results switch the publisher permanently to serial checks in its independent checkout, logging once. Closing the pipe also stops stuck checks instead of leaving executor shutdown or successive futures waiting. Candidate checks remain isolated, and a claimed slot or stranded Git lock is never stolen.
- `tests/test_writer_prepare_pool.py`: seven offline regressions covering real owner SIGKILL and same-repo pool restart, held-slot fallback with true/false results and candidate isolation, a stuck worker, a real stranded index lock, broken submission/unknown results, defaults, and the 64-head fetch/wait lifecycle.
- `tests/run_publisher_offline.py`: includes the new suite by default.
- `NOTES.md`: this report, with earlier notes retained below.

Switch/default: all production behavior changes require the existing `OMA_PUBLISHER_MIRROR=1`. It remains OFF when unset or `0`; there is no new switch. The supplied rehearsal already enables it. Production/test code diff excluding notes: **292 insertions, 12 deletions across three files** (including the new test file).

The 56 fetch waits are not a second publisher bug or a harness defect. The first bounded fetch imports 64 heads and the killed push lands 60; the next 60-row selection initially has four local heads and 56 pending heads. The log contains exactly 35 such messages, from 19:07:22 to 19:10:19 PST, only the first approximately three minutes after restart. The next turn imports the missing heads and clears their persisted waits; the cumulative skipped-ref count then stays at 1,995 through the remaining stall. The final empty `publisher-fetch-waits.json` is consistent with that sequence. The new regression reproduces the exact 57-ref/56-row message, persistence of the waits and their clearing after the next import. Pool failure prevented checks and publication even after fetching recovered; no fetch code was changed.

Validation on macOS / Python 3.14, using `GIT_NO_LAZY_FETCH=1`, file-only Git transport and no package installation:

| Check | Result |
| --- | --- |
| `python3 -B -I tests/run_publisher_offline.py` | 175 passed, 74 PostgreSQL-dependent skips; five HTTPS-server tests excluded. |
| Extended offline runner: writer mirror/r2, handoff, finalize, publish on/r9/r10/r11/r12/r13/r13b/r14/off-cap, reserve, publisher e2e/e2e-lanes | 274 passed, three PostgreSQL-dependent skips after the reserve rerun below. |
| `python3 -B -I tests/test_writer_reserve.py -v` with installed GNU coreutils on PATH | Three passed. The initial extended run had one BSD `date -d` compatibility failure; this rerun resolved it without code changes. |
| Final focused offline runner: `test_writer_prepare_pool`, legacy cancelled-future test and pool/serial equivalence test | Nine passed on the final code. SIGKILL regression bounds claim release to five seconds and successful new-pool checks to ten seconds; the new pool remains parallel. |
| `python3 -B -I tests/rehearsal_harness.py` | 12 passed. |
| Python syntax parsing and `git diff --check` | Passed. |
| `bash tests/test_publisher_shadow.sh` | Blocked by missing `flock`. |
| `bash tests/test_publisher_lanes.sh` | Stopped after the fixture's GNU-style `sed -i` failed with BSD sed, causing repeated wait replies; GNU sed is unavailable. |

The requested smoke was attempted exactly:

```sh
GIT_NO_LAZY_FETCH=1 python3 -B -I rehearsal/run.py --prs 150 --minutes 4 --width 60 --gap 20 --workers 4 --kill-mid-push --exit-when-drained
```

It stopped at run-directory creation: `/Users/jibarz/lefttosolve/scratch/tenx-dec22/rehearsal` is outside the sandbox's writable roots. No fixture or publisher started and no alternate output location was used. Please run this command where that directory is writable; no new end-to-end throughput/drain result is claimed.

Open validation: the requested smoke and execution on Linux. The watcher uses standard multiprocessing pipes and threads supported on Linux and macOS. Live database/network integration, HTTPS/site-server suites and remaining service-dependent shell suites were not run. An eventual `[infra]` PR needs a maintainer/manual merge; no PR was created.

---

# Publisher rehearsal harness — 1947f48

Harness implemented on `claude/tenx-rehearsal`; **end-to-end smoke validation is blocked by the filesystem sandbox**. The required `/Users/jibarz/lefttosolve/scratch/tenx-dec22/rehearsal/` data directory is outside the writable roots. The smoke attempt stopped at run-directory creation, before any origin, proof fixture, publisher or push existed. No alternate data location was used, and no landing, throughput or kill-recovery numbers are available.

Files added: `rehearsal/run.py`, `rehearsal/entry.py`, `rehearsal/support.py`, `tests/rehearsal_harness.py`, `REHEARSAL-HARNESS.md`. `NOTES.md` updated; prior notes retained below. `tools/` is unchanged.

The harness creates a local bare origin, real single-PR offers, producer-format base/delta bundles, a local head index and lane-pack inbox; runs real `SolePublisher`; offers batch/site work after singles; records metrics and a 10-second heartbeat; and implements a one-shot SIGKILL during an accepted atomic push, restart and independent main/journal/receipt checks. PostgreSQL, checker acceptance, GitHub metadata and external credit reporting are explicitly faked. Real lint, Git transport, packs, publication and recovery paths remain in use. No production test seam was added.

Switches/defaults: harness execution is opt-in; no production behavior changes. Defaults are 600 PRs, 25 minutes, width 60, 30-second gap, serial preparation, 10-second mirror refresh and a subsequent batch/site phase. `--kill-mid-push`, `--singles-only` and `--exit-when-drained` default OFF. The harness alone enables `OMA_PUBLISHER_MIRROR=1`, sets file-only URLs and `GIT_NO_LAZY_FETCH=1`, and disables PostgreSQL integration and external final credit. Full environment and the exact detached 600-PR/25-minute/one-kill command are in `REHEARSAL-HARNESS.md`.

Checks: **24 passed, three skipped**: 12 harness checks and 12 existing admission/session/publication-guard checks passed; three PostgreSQL end-to-end tests skipped. All four new Python files compiled in memory. `bash -n tools/publisher_offer.sh`, whitespace checks and the unchanged-`tools/` check passed. Commands: `python3 -B -I tests/rehearsal_harness.py` and the same command with `--existing`, both with `GIT_NO_LAZY_FETCH=1`.

Not run: the requested 30-PR/one-kill smoke, full filesystem Git-fixture suites, HTTP-server tests, live PostgreSQL/GitHub/S3 integration, Lean compilation or package-dependent site checks. The initial `--prs 3 --minutes 0.5 --gap 0 --exit-when-drained` launch was denied before setup. No network, installation, source-worktree commit, push or PR was performed.

Open item: run the documented short smoke where the required data directory is writable before starting the long rehearsal. The harness's Git integration and kill recovery remain unverified in this session. An eventual `[infra]` PR needs maintainer/manual merge.

---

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

Round 14 replaces the timeout table with an attempt-sized push/handoff formula. Pack generation, validation, installation, upload and download subprocess budgets retain round 13's `ceil(old_seconds × max(40 MB, configured_turn_bytes, known_input_bytes) / 40 MB)`; this round does not lengthen them or any other timeout.

For each mirror attempt, let `P` be the measured compressed publication pack size (main, journal and owner after-tips, excluding their before-tips), `C` the configured turn-byte allowance (150,000,000 by default; `0` uses that default for the timeout ceiling), and `B` the existing width-scaled push kill (150 seconds normally, 300 seconds at the widest default push):

```text
S = max(40,000,000, min(P, C))
push_kill = ceil(B × S / 40,000,000)
handoff_seconds = max(330, push_kill + 30)
deadline = staging_time + handoff_seconds
```

Examples at the default 150 MB allowance and `MERGER_PUSH_KILL=150`:

- Small packs (up to 40 MB): 330 seconds, normal or widest push.
- A 100 MB pack: 405 seconds normal; 780 seconds widest.
- A 100,000,001-byte normal pack: 406 seconds (rounding upward).
- Packs at or above 150 MB: 593 seconds normal; 1,155 seconds widest. These are also the TURN_BYTES-based maxima.

The pack is measured before the final eligibility check. The absolute handoff deadline is written once, immediately before staging, to the existing shared `publisher-handoff-until` file. A slow or ambiguous staging reply, restart, recovery, or ordinary-merger handoff never renews it. After staging, the push kill is reduced if necessary to fit the remaining deadline; an expired attempt does not start transport. Push-clock and outer subprocess deadlines remain inside that fixed deadline. Startup's 330-second floor, TERM-to-KILL grace, per-blob bounds, download inactivity timeout and owner-lease fencing are unchanged. Switch-off timeouts retain their baseline behavior.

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


---

Round 14 is implemented locally on `claude/tenx-publisher-on-r13` at `e72373e8237`. Only this round's change was made; no network access, installation, worktree commit, push or PR creation.

Files changed this round:

- `tools/writer_publish.py`: measure the actual compressed publication pack for each attempt, apply the existing push-width/per-byte scaling with a 330-second handoff floor and the TURN_BYTES-based ceiling, and persist the absolute deadline once before staging. Restart, recovery and ordinary-merger handoff read that same file. Slow staging reduces the remaining push budget; expired staging starts no transport. Pack measurement precedes the final eligibility check. No existing timeout is lengthened.
- `tests/test_writer_publish_r14.py`: 12 offline regressions for small/large/widest packs, upward rounding, configured ceilings (including uncapped and malformed settings), delayed/expired staging, lost staging replies, persisted restart/recovery/shell handoff, real compressed pack measurement, and switch-unset/`0` comparisons with `5cb9ea8`.
- `NOTES.md`: replace the timeout table with the formula and examples above, and record this round's results.

Switches and defaults: no new switch. All new behavior requires `OMA_PUBLISHER_MIRROR=1`; unset and `0` remain OFF and unchanged by this round. The affected switch-off staging, transport and timeout paths match `5cb9ea8`. Round 13's existing 150 MB TURN_BYTES default in both modes is retained, including its previously documented difference from that baseline.

At default settings, small packs get 330 seconds; a 100 MB pack gets 405 seconds for a normal push or 780 seconds for the widest push. The maxima remain 593 / 1,155 seconds. The deadline is fixed immediately before the attempt is staged in the existing shared `publisher-handoff-until` file; it is never restamped before transport.

Offline verification used `python3 -B -I`, file-only Git transport, disabled lazy fetching/PostgreSQL integration, network guards and installed GNU date. All 16 writer Python suites ran: **436 passed, 42 skipped, one pre-existing failure, zero errors**. Six related suites added **30 passed, 48 skipped, zero failures/errors**. Combined: **466 passed, 90 skipped, one pre-existing failure, zero errors**; nine network-dependent tests were excluded. All **12 new round-14 regressions passed**; the final targeted mirror/round-13/round-14 run also passed all **129 tests**.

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
| `test_writer_publish_r14.py` | 12 | 0 | 0 | 0 |
| `test_writer_publish_r9.py` | 10 | 0 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 | 0 |
| `test_publisher_widen.py` | 21 | 10 | 0 | 0 |
| `test_publication_guard.py` | 6 | 0 | 0 | 0 |
| `test_publisher_recheck.py` | 0 | 35 | 0 | 0 |
| `test_group_receipt.py` | 3 | 0 | 0 | 0 |
| `test_publisher_e2e.py` | 0 | 1 | 0 | 0 |
| `test_publisher_e2e_lanes.py` | 0 | 2 | 0 | 0 |
| **Total** | **466** | **90** | **1** | **9** |

The sole failure remains `test_writer_credit.DurableCreditTest.test_run_capped_also_stops_what_gnu_timeout_started`: approximately 6.007 seconds against a <4-second assertion on this Mac, as already recorded in prior rounds. Neither that code nor its tests changed.

All four requested merger shell suites passed:

- `bash tests/test_merger_loop.sh`: 20 startup/export cases plus three checkpoint cases.
- `bash tests/test_merger_spacing.sh`: ordinary spacing checks plus six handoff cases.
- `bash tests/test_merger_warm_restore.sh`: passed.
- `bash tests/test_pending_publish.sh`: passed.

Both additional writer shell suites were attempted. `test_writer_trial.sh` passed trial-control checks, then its supervisor checks were blocked by missing `flock`; `test_writer_admission_shadow.sh` was also blocked by missing `flock`. No dependency installation was attempted.

Unavailable offline: 90 PostgreSQL-dependent skips; five HTTPS-server and four credit transport/socket tests excluded to honor no network. Live PostgreSQL/GitHub/R2 integration was not run. In-memory compilation of both changed/new Python files, individual `bash -n` checks for all six shell suites, and `git diff --check` passed. Temporary harness, logs and fixture residue were removed after recording the results.

Open questions: none for round 14. The known credit timing failure and missing `flock` remain outside scope. `tools/verdict_one.sh` and `tools/merger_turn.py` are unchanged. No PR was created; an eventual `[infra]` PR requires maintainer/manual merge.


---

Round-1 review fixes for `9a4e625` are implemented on `claude/tenx-publisher-on-fixes`. Both review files were read in full. No commit, push, network access or installation.

Files changed:

- `tools/writer_publish.py`: automatic serial fallback owns `prepare-pool/serial/base` under a separate claim, rebuilds it when first claimed to remove crash residue and stale Git locks, and uses `sync=True` for every check. Mirror-mode explicit `workers=0` uses the same isolation. Worker subprocesses inherit the claim and run in tracked process groups; owner-pipe EOF blocks new subprocesses, kills child groups and waits for children before releasing the claim. Mirror-mode reset uses Python's bounded subprocess wait and process-group kill instead of GNU `timeout`.
- `tests/test_writer_prepare_pool.py`: adds five regressions for a SIGKILL during an actual serial check, owner EOF with a real `sleep` child, publisher SIGKILL with a busy worker child, serial-claim exclusion/explicit zero workers, and reset without GNU `timeout`; updates existing isolation and switch-off assertions.
- `NOTES.md`: this report.

Switches/defaults: no new switch. All behavior changes require `OMA_PUBLISHER_MIRROR=1`; unset/`0` remains OFF. Switch-off pool and `workers=0` behavior is unchanged.

Merger shutdown: `merger_loop.sh` requests a cooperative stop, then `restart_kill --term-roots` enumerates descendants and their groups, sends TERM, then KILL and verifies termination. Workers retain their original group; tracked child groups are included by that traversal. Killing only the publisher closes the owner pipe and triggers worker cleanup, covered by the busy-worker SIGKILL regression. No merger changes.

Offline checks on macOS arm64 / Python 3.14.7, with `GIT_NO_LAZY_FETCH=1`, file-only Git transport and PostgreSQL tests disabled:

- `python3 -B -I tests/test_writer_prepare_pool.py -v`: **12 passed**.
- `python3 -B -I tests/run_publisher_offline.py`: **180 passed, 74 skipped** (254 tests); five HTTPS-server tests excluded. This run loaded before the final additional SIGKILL regression, which passed in the focused 12-test run.
- Thirteen additional mirror, finalization, handoff, reservation and publisher revision suites: **270 passed, one environment-related failure** across 271 tests. All **three reservation tests passed** on targeted rerun using the already-installed GNU `date`; the initial failure used macOS BSD `date`. No unresolved test failures.
- In-memory Python compilation, `bash -n tools/merger_loop.sh`, and `git diff --check`: passed.

Not run: Linux runtime validation, PostgreSQL-backed tests, excluded HTTPS tests or live service integration.

Remaining review items: P2 unknown per-row results still permanently select serial fallback; P3 fallback still rechecks completed rows. Separating infrastructure failure from per-row failure requires a broader retry-policy change. Switch-off `workers=0` retains the reported crash-residue risk; mirror-mode zero workers is fixed. This change does not automatically clean publisher-checkout residue left by an older build.

No PR created. An eventual `[infra]` PR requires maintainer/manual merge.


---

Round-2 P1 and P2 #1 fixes on `claude/tenx-publisher-on-fixes` at `5dbe903`.

Files changed:

- `tools/writer_publish.py`: serial synchronization failures now close the claim and forget the slot. The next check reacquires ownership and forces a fresh worktree, pruning stale Git metadata/index locks only after claim ownership and child checks. The publisher checkout is preserved. Child-group cleanup catches both `ProcessLookupError` and `PermissionError`, allowing reaping and worker exit.
- `tests/test_writer_prepare_pool.py`: adds regressions for an initialized serial slot's real reset timeout leaving `index.lock`, recovery after other synchronization failures, and worker cleanup when `killpg` reports a gone child. Updates the serial isolation assertion for synchronization before row checking.
- `NOTES.md`: this summary.

Switches/defaults: no new switch. Changes remain behind `OMA_PUBLISHER_MIRROR=1`, OFF when unset or `0`; legacy behavior is unchanged.

Offline checks used `GIT_NO_LAZY_FETCH=1`, file-only Git transport, and disabled PostgreSQL integration:

- `python3 -B -I tests/test_writer_prepare_pool.py -v`: **15 passed**, zero failures/errors (17.137 seconds).
- `python3 -B -I tests/run_publisher_offline.py`: **184 passed, 74 skipped**, zero failures/errors (258 tests, 193.284 seconds); five HTTPS-server tests excluded.
- Python syntax checks for both changed Python files and `git diff --check`: **passed**.

Not run: Linux runtime validation, PostgreSQL-backed tests, excluded HTTPS-server tests, or live service integration. Open questions: none for these fixes; other review items remain outside scope.

No network access, installation, commit, push, or PR creation. An eventual `[infra]` PR needs maintainer/manual merge.

---

Round-3 P1 fix on `claude/tenx-publisher-on-fixes`, based on `d23199a`.

Files changed:

- `tools/writer_publish.py`: removes process-wide `Popen` patching from serial checks. The serial claim stays non-inheritable through Python's default `open()` behavior; bounded synchronous child cleanup, including reset process-group kill/wait, is preserved. The remaining production `_prepare_processes` call is in `_pool_init` inside a separately spawned worker process; worker behavior is unchanged.
- `tests/test_writer_prepare_pool.py`: adds a real background-thread `sleep` regression. It verifies the claim is held and non-inheritable, then confirms a sync failure releases the slot and the next check reacquires it successfully while the child remains alive, even with `close_fds=False`. This regression failed against the original code and passes with the fix.
- `NOTES.md`: this report.

Switches/defaults: no new switch. The fix remains behind `OMA_PUBLISHER_MIRROR=1`, OFF when unset or `0`.

Offline checks used `GIT_NO_LAZY_FETCH=1`, `GIT_ALLOW_PROTOCOL=file`, and `OMA_TEST_HANDOFF_DB=0`:

- `python3 -B -I tests/test_writer_prepare_pool.py -v`: **16 passed**, zero failures/errors (17.773 seconds).
- `python3 -B -I tests/run_publisher_offline.py`: **185 passed, 74 skipped**, zero failures/errors (259 tests, 194.054 seconds); five HTTPS-server tests excluded.
- Python syntax checks for both changed Python files and `git diff --check`: **passed**.

Not run: Linux runtime validation, PostgreSQL-backed tests, excluded HTTPS-server tests, or live service integration. Open questions: none for this narrow fix. Diff stat: **3 files changed, 75 insertions(+), 19 deletions(-)**.

No network access, installation, commit, push, or PR creation. An eventual `[infra]` PR needs maintainer/manual merge.


---

OMA_PUBLISHER_FETCH_HEADS, based on `eea63ff` on `claude/tenx-publisher-on-fixes` (the verified worktree/branch; no branch switch).

Files changed:

- `tools/writer_publish.py`: configurable PR-head cap and opt-in selected-first ordering.
- `tools/merger_loop.sh`: export the knob in the mirror block without assigning a default.
- `tests/test_writer_prepare_pool.py`: eight new regressions for defaults, selection order, width-200 turn preparation, invalid values, clamping, filtering/deduplication, lane hydration and 429/wait persistence.
- `tests/test_merger_loop.sh`: verify the unset knob stays unset in children and an explicit value is exported.
- `NOTES.md`: this entry.

Switch/default: mirror mode only. `OMA_PUBLISHER_FETCH_HEADS` defaults to 64; valid integers clamp to 1..200. Unset/invalid values preserve the exact legacy numeric fetch order. A valid explicit value (including 64) enables selected heads in filing order, followed by remaining heads numerically. Gating ordering preserves eea63ff behavior when the wider frontier differs from the selected rows. Lane-pack hydration remains capped at 64; the 120-second fetch timeout, once-per-turn fetch, 429/backoff and fetch-wait accounting are unchanged. No new network calls.

Offline checks used `GIT_NO_LAZY_FETCH=1`, `GIT_ALLOW_PROTOCOL=file`, `OMA_TEST_HANDOFF_DB=0`, and worktree-local temporary directories:

- `python3 -B -I tests/test_writer_prepare_pool.py -v`: **24 passed**, 25.445 s.
- `python3 -B -I tests/run_publisher_offline.py`: **193 passed, 74 skipped**, 267 total, 240.607 s; five HTTPS-server tests excluded.
- The offline runner with `test_writer_mirror test_writer_mirror_r2 test_writer_publish_r10 test_writer_publish_r13`: **128 passed**, 52.422 s.
- `bash tests/test_merger_loop.sh`: **21 startup/export cases + 3 checkpoint cases passed**.
- In-memory Python compilation of both changed Python files, individual shell syntax checks for both changed shell files, and `git diff --check`: **passed**. No test failures or errors.

Diff stat: **5 files changed, 195 insertions(+), 7 deletions(-)**.

Not run: PostgreSQL integration (74 skips), five HTTPS-server tests, live-service or Linux validation. Open questions: none for implementation; live fetch performance at 200 heads remains unmeasured. No network access, installation, commit, push or PR creation. An eventual `[infra]` PR requires maintainer/manual merge.

Implemented batch A on `claude/tenx-publisher-on-fixes`; HEAD remains `2d7131e`. No commit or push.

Files changed: `tools/writer_publish.py`, `tests/test_writer_prepare_pool.py`, and `NOTES.md`.

- `tools/writer_publish.py:1834`: unlock, forcibly remove, and rebuild the claimed serial worktree once, with logging; handles present, missing, and incomplete checkouts.
- `tools/writer_publish.py:2065`: retry only unknown rows serially, preserving result order and known results; keep the pool for subsequent turns.
- `tools/writer_publish.py:72` and `tools/writer_publish.py:1864`: explicitly pass the serial claim to Git children so it survives publisher SIGKILL until Git exits; heartbeat/psql children do not inherit it.
- `tools/writer_publish.py:1913`: guard process-group killing with `poll()` so reaped children are not signalled; the reset timeout path is guarded too.
- `tests/test_writer_prepare_pool.py:267`: regressions cover locked-slot recovery, bounded repair failure, per-row fallback, killed serial reset ownership, and reaped-child signalling.

Switch: all behavior changes require `OMA_PUBLISHER_MIRROR=1`; unset or `0` remains OFF, with legacy behavior tested. No new switches.

Tests ran offline with `GIT_NO_LAZY_FETCH=1` and `GIT_ALLOW_PROTOCOL=file`:

- `python3 -B -I tests/test_writer_prepare_pool.py`: **30 passed**.
- `python3 -B -I tests/run_publisher_offline.py`: **199 passed, 74 skipped (273 total)** on the final run.
- `git diff --check`: **passed**.

Not run: 74 PostgreSQL-dependent tests were skipped; five HTTPS-server tests were excluded by the offline runner. No network or dependency installation.

Open questions: none. Any resulting `[infra]` PR requires a maintainer/manual merge; no PR was created.

---

PGID-reuse fix, based on `6f8bc1b1428`; changes are uncommitted on the existing
`claude/tenx-publisher-on-fixes` branch (the brief names `claude/tenx-publisher-mirror`).

Files changed:

- `tools/writer_publish.py:1942`: owned subprocesses observe exit with
  `waitid(P_PID, pid, WEXITED | WNOWAIT | WNOHANG)`. Public and internal poll/wait
  paths preserve the unreaped leader, while returning ordinary exit/signal statuses.
  The leader pins the PGID through every group probe and signal; final reaping,
  PGID removal, and claim release occur in that order. The reset timeout uses the
  owned signal method. ESRCH stops further group signals; EPERM retains the pin.
- `tools/writer_publish.py:1921`: inspect PID/PGID membership with an untracked `ps`
  child so a zombie-only leader can be retired without stalling ordinary work.
  Unknown membership retains the pin through the shared 0.5-second TERM grace and
  30-second post-KILL deadline. Cleanup tolerates denied signals without abandoning
  the watcher. Without `os.waitid`, legacy exit observation reaps normally, then
  permanently disables group signalling; descendant cleanup after that reap is
  deliberately unavailable on that fallback platform.
- `tests/test_writer_prepare_pool.py:878`: regression simulates leader exit, member
  exit between probe and signal, and replacement allocation at reap. Every `killpg`
  call verifies the leader remains waitable with WNOWAIT; no signal or probe reaches
  the replacement. Coverage also checks subprocess APIs, exit statuses, fallback,
  ESRCH, claim ordering, and the shared deadline. Integration waits allow the
  documented deadline when membership inspection is unavailable. The real-grandchild
  fixture verifies its zombie pin with WNOWAIT (macOS getpgid can report ESRCH).
- `NOTES.md`: this entry, appended as requested by the brief's final instruction.

Switch/default: no new switch; behavior remains behind `OMA_PUBLISHER_MIRROR=1`,
OFF when unset or `0`.

Final offline validation used worktree-local temporary directories,
`GIT_NO_LAZY_FETCH=1`, `GIT_ALLOW_PROTOCOL=file`, and disabled database fixtures:

- `python3 -B -I tests/test_writer_prepare_pool.py`: **40 passed**, 285.702 seconds.
- `python3 -B -I tests/run_publisher_offline.py`: **209 passed, 74 skipped**
  (**283 total**), 503.085 seconds; **five HTTPS-server tests excluded**.
- Five focused lifecycle/deadline tests and seven simulated membership-probe cases:
  **passed**. Python AST syntax checks and `git diff --check`: **passed**.

Not run: PostgreSQL integration (74 skips), the five HTTPS-server tests, Linux
runtime validation, or a successful native `ps` census (the sandbox denies `ps`).
The denied-membership path ran in the real worker tests; census parsing, timeout,
and failure behavior were checked with mocks. Temporary test files were removed.

Open questions: no remaining implementation questions; native census/Linux
validation remains outside this sandbox. No network access, dependency installation,
commit, push, or PR creation. Any eventual `[infra]` PR requires maintainer/manual merge.
