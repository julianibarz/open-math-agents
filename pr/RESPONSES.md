# Responses to the reviews of `site-ordered-dispatch` (Codex, Antigravity)

Every finding was fixed; none is rebutted. Two fixes go a little further than asked (6 and 13; see the notes there).
Line numbers are in the new head. `R` = `tools/site_batch_remote.sh`, `S` = `tools/site_batch.sh`,
`L` = `tools/leanfast.py`, `T` = `tests/test_site_batch_remote.sh` (case numbers), `M` = `tests/mock_leanfast.py`.

## Both reviewers

**1. Room vs claim (a claim larger than the room or `LTS_MAX_QUEUED_ALL` 429s forever).** Fixed.
- `r_submit` (R:149-192) sends a round in parts. Before each part it calls `GET /v1/capacity` (`r_cap`, R:116). A
  part holds at most `min(room, limit_queued_all, 500)` files, so no POST is ever larger than `limit_queued_all`.
  Each part has its own `client_batch_id`, `<claim>-r<round>-p<part>`, and a retry reuses it (`r_post`, R:129).
- Room 0: the files that are left stay undecided and unsent (return 3). The main loop polls what is in flight, or
  sleeps `SITE_REMOTE_ROOM_SECONDS` (30) when nothing is (R:413). Then it asks again.
- The wait is bounded by the run's deadline (`time_left r_try + r_tail`, R:406) and by `SITE_REMOTE_WAIT_MAX` (R:407).
  A file that is never sent goes back with `keep_place` (no try used).
- A 429 despite advertised room is retried after the clamped Retry-After, up to `SITE_REMOTE_429_TRIES` in a row.
  Then the files go back (`keep_place`) and the run backs off (finding 8).
- Tests: T10 (limit 2, 5 files: parts of at most 2, all with distinct ids, a second part in a round, a wait for
  room, no POST refused for the limit, all land). M now enforces `limit` on POST like lts-api, and serves `rooms`.

**2. False "server lost" during a long wave or 429 sleep.** Fixed.
- `r_heard` is gone. `r_silent` counts only the time spent in event polls that got no answer (R:343). Any successful
  server call resets it to 0 (`r_ok`, R:113): capacity, POST, events, a 404, GET batch.
- Waves, 429 sleeps and room waits add nothing to it. The loop's test is `r_silent > r_lost` (R:418).
- Test: T11. A straggler runs for 40 s while 7 × 5 s of 429 sleeps pass, with `SITE_REMOTE_LOST_SECONDS=30`. The
  straggler lands, and nothing is logged as lost.

**3. Server batch lease and lifecycle.** Fixed.
- Renewal: the renewal loop ticks every `min(SITE_RENEW_SECONDS, lease_s / 3)` (S:202-206, 218-224). It renews the
  server batches on every tick and the site claim every `ceil(renew_every / tick)` ticks.
  - Off mode: the tick equals `renew_every`, so the site claim is renewed on every tick, exactly as before.
- Cancel: `r_cancel_all` (R:370) DELETEs every batch that is not done. It tries 3 times (1 s and 2 s apart) and logs
  `error: could not cancel batch …` on failure. If the server does not answer at all, it does not try the remaining
  batches, so an exit near the deadline is not held up; their leases end them.
  - It runs at the end of `remote_checks` and from the EXIT trap in remote mode (S:216): die, signals and normal exit.
- Stop: the main loop stops as soon as the site lease has lapsed or a landing stop flag is set (`lapsed` / `stop`,
  R:411). The files in flight go back and their batches are cancelled.
- Tests:
  - T11: `POST …/renew` is seen with `SITE_REMOTE_LEASE=60`.
  - T12: the claim lapses at the first wave, polling stops, and the DELETE fails 3 times and is logged. A run killed
    with SIGTERM after its POST cancels its batch.

**4. Same-second signature replay (`seen_sigs`).** Fixed, on the client side.
- Every request target gets `nonce=<24 hex>` (`_with_nonce`, L:72). It is appended with `?` or `&`, so it is part of
  the signed target. The gateway signs and verifies `uri.path_and_query()` (lts-api `src/main.rs:390`).
- No route rejects it. `EventsQ` (`main.rs:988`) is a plain `#[derive(Deserialize)]` without `deny_unknown_fields`
  (grep finds none in the file). Capacity, batches, renew, DELETE and GET batch take no `Query` extractor.
- This covers POSTs too. `{}` renew bodies were identical before. `BatchIn` (`main.rs:446`) also has no
  `deny_unknown_fields`, but a body nonce is not needed.
- A 401 is retried once, with a fresh timestamp, nonce and signature (`_signed`, L:94).
- Tests: T13 (6 parallel capacity calls, all 200, with M refusing replays like the gateway; `auth401=1` retried to
  200). `tests/test_leanfast_sign.py`: the nonce is unique and the existing query is kept.

**5. Unbounded deferrals on infra failures.** Fixed. All of these now go through `block` (the week rule: rejected,
saying "(waited a week)", once a week has passed since the receipt's first claim) and are logged:
- POST 5xx or no answer after 3 tries, and a POST answer with no batch id (`r_infra`, R:105, used at R:167 and
  R:187). With `SITE_REMOTE_FAULT=local`, these files are checked here instead.
- A malformed or unfetchable `env_commit` (`r_env_ok` now returns 2, R:196; R:253-261).
- An `env_commit` that does not contain the commit the file was sent on.
- Infra timeouts (finding 11).

Test: T14 (503: back, then rejected for a receipt past its week; a malformed env: the same). Server-side, a
`keep_place` with no bound remains only for: no verdict at all (unreachable, deadline, lost batch, no room). Those
are bounded per run and use no try, as the local path does.

## Codex only

**6. BLOCKER: ancestry does not establish which statement was checked.** Fixed (plus one more case).
- An accepted file in land mode records `ENVC[i] = env_commit` (R:267). Before landing, `plan()` (S:785-791) calls
  `r_ctx_same` (R:216).
- `r_ctx_same` walks the file's whole prerequisite chain, which is what `tools/proof_checkout.py` materializes and a
  superset of plan()'s set. For each prerequisite it compares blob ids from the trees: `ls-tree` via `r_blob`, which
  never fetches a blob in the blob-less clone, like `on_tree`.
  - The blob at env_commit must equal the blob on the landing tip. Otherwise: `block` "a prerequisite of it on main
    is not the one the checking server checked it against: checked again". This covers A → B → A.
  - Beyond the request: for a prerequisite that is not a file of the claim, the blob at env_commit must also equal
    the blob on START. Otherwise: `block` "a prerequisite of it reached main after this claim began". The case: the
    server checked against a newer main that already had the statement, but START did not. Landing then would skip
    the filed-early rule, which is decided on START. The next claim decides that file.
  - An unreadable tree: `keep_place`, never a rejection.
- Off mode: `ENVC` is empty, so this branch never runs.
- PR body: notes that lts-check reads env_commit once at its start, and that lts-fcsync can refresh the checkout
  during a compile. Server follow-up: an immutable snapshot per check.
- Tests: T15 (env B vs main A: not landed; the statement reaching main mid-check through M's `onpost` hook: not
  landed). Cases 1-9 (env = the commit sent) still land.

**7. Wave rows with `ok: false` stay REPORTED.** Fixed. `report_wave` (S:312-327) unmarks every row the site did not
answer `ok: true` for, so the final report sends them again. Test: T16, with a new `notrecorded` file in
`tests/mock_site.py`.

## Antigravity only

**8. BLOCKER: a failed round 1 exits 6 and the loops churn.** Fixed.
- When the server failed before any file was sent (`r_backoff`: POST failure, no batch id, the queue staying full, or
  no room within the wait), the files go back with no try used and the run exits **7** (S:1128-1131).
- `tools/site_lane.sh:71-81` handles 6 as "claim again at once", up to 20 times. It handles any other non-zero code
  (not 5) as "the claim failed: again in `SITE_LANE_ERROR_SECONDS`" (60 s), so 7 backs off with no change there.
- `tools/batch_pr.sh:95` continues its site pass only on 6, so 7 ends the pass.
- With `SITE_REMOTE_FAULT=local`, the files are checked here instead, so the claim checks and exits 0 (minor 4).
- Tests: T14 (503: exit 7), T2 (queue staying full: exit 7).

**9. `r_poll` stalls on a 404 or on `batch_done` with missing job events.** Fixed.
- A 404 means the batch is lost (`r_lost_batch`, R:299). Its files in flight go back with `keep_place`.
- On `batch_done` with files of the batch still in flight, `r_reconcile` (R:309) reads `GET /v1/batches/{id}`
  (`leanfast.py status`, `batch_view` in `main.rs:697`). It takes each job's result when the job is done or failed
  with a verdict. A file without a result (cancelled or never answered) goes back with `keep_place`.
  - `DELETE /v1/batches/{id}` cancels jobs without events (`cancel_jobs`, `main.rs:737`), so this path is real.
- Tests: T17 (`gone`: 404 → back; `silent`: no event → its result is read from the batch and the file lands).

**10. Land mode: a sorry-warning accept lands unchecked.** Fixed.
- In land mode, an accept lands only if `r_parity` (R:236) holds:
  - `parity == "reviewed"`: lts-check's pin of main's check.sh (PARITY.md, "version pin"). `"unpinned"` and anything
    else go to the local check.
  - `checks` contains `guard` and `axioms` for a proof or reduction, or `compile` for a statement.
  - Neither `log` nor `reason` mentions `sorry`.
- Otherwise the file is checked here by the official check.
- Tests: T18 (`noparity` → checked here and lands; `sorrywarn` → checked here and rejected "uses sorry"). M's normal
  accepts now carry `checks` and `parity` like lts-check.

**11. Build and lock timeouts count as the author's timeout.** Fixed.
- Only `timed_out` with `timeout_phase == "lean"` counts as a try (the second-try rule), and only when the reason is
  not lts-check's content-lock wait (`timeout: waited over … lock`, which lts-check also tags `lean`, lts-check:345)
  (R:273).
- Every other phase is infra (R:280): `build`, `lint`, `shortest`, the gateway's `job` (lts-api `main.rs:1247`; the
  phase is unknown, so it is treated as infra), or a missing phase. Infra means `block` (bounded), or a local check
  with `SITE_REMOTE_FAULT=local`.
- Test: T19 (a build-lock timeout on a receipt with slow 1: deferred, not rejected, no `slow` flag).

**12. FC catalogue proofs go to local checks; dependents of local files are deferred.** Fixed.
- `r_pre_on_base` (R:228) no longer asks whether a prerequisite outside the claim is on the base. As in `plan()`, a
  prerequisite outside the claim is decided at landing:
  - `on_tree START`: present → the `changed` check; absent → a catalogue problem, whose statement comes from
    FormalConjectures through `data/catalog.json`. lint.py decides that, and the server ran main's lint.
  - The blob rule (6) covers a statement that appears or changes.
- In land mode, a file whose prerequisite in the claim is checked here (`LOCAL`) is now `LOCAL` too (`r_ready`,
  R:59). The phase flow checks it after its prerequisite, on the tip that holds it, instead of sending it back.
- Tests: T20 (a catalogue proof lands from the server with no local check; a lint-fault statement and its proof are
  both checked here and land, with one POST).

**13. `r_ready` and `plan()` disagree; `on_tree` exit 2 rejects; one pass defers 3-level chains.** Fixed.
- `r_ready` (R:59) now applies `plan()`'s rule (S:807): a prerequisite in the claim that was rejected rejects its
  dependent ("its prerequisite … in this claim was not merged"). This holds whatever the reason, including "already
  on main", as on b90113a.
  - So `r_ready` no longer calls `on_tree`, and an unreadable tree can no longer reject.
  - `plan()` keeps its own `on_tree` 2 → `keep_place`.
- `r_settle` (R:74) runs `defer_dependents` and `r_ready` over the claim until nothing changes, before every round
  and once after the loop. Rejections and LOCAL travel down whole chains in any index order, and a chain from the
  server progresses one level per round and wave.
- Tests: T21 (a chain listed proof-first, with a lint-fault statement: all 3 checked here in one settle; a 3-level
  chain from the server: 3 POSTs, all land; a rejected statement: its proof is rejected and never sent).

## Minors

- **`r_poll` IFS splitting, unguarded BYID subscript, empty base64.** Rows are joined with `\x1f` (not whitespace,
  so an empty field stays empty). The id must match `^s[0-9]{1,12}$` before the subscript. `r_result` (R:289) turns
  an empty or undecodable result, or one that is not a JSON object, into "unreadable result" (no verdict, kept place).
- **Final `report()` with `results: []`.** It is skipped (S:307). Off mode never has an empty result set (N > 0, and
  nothing was reported in a wave). Test: T16.
- **leanfast.py 202 → 200; `http.client.HTTPException`.** `call()` returns the server's own status (L:118) and catches
  `http.client.HTTPException` (L:122, 126). Test: T13 (`submit` prints 202).
- **`SITE_REMOTE_FAULT=local` with no fallback when `r_submit` fails.** `r_infra` checks those files here. A 400/413
  refusal also goes through it. Test: T14 ("down, local": lands after one local check, exit 0).
- **`local i` / global `i`.** `remote_checks` and its helpers no longer declare or use `i`. They use `ri` and `k`.
  `land_accepted`, `plan` and `run_phases`, called from a wave, use the global `i` exactly as in off mode.
- **Retry-After clamp.** `r_ra` clamps it to 5..600 s (R:54) for 429 sleeps and for the deferral's retry time.

## Tests and checks

- `tests/test_site_batch_remote.sh`: 105 checks (51 before), all passed.
- `tests/test_site_batch.sh`: all pass except the same two "tree-less sweep" checks that fail at b90113a in this
  environment (git 2.43 lazy fetch).
- `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all passed.
- `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- `bash -n`: clean.
- `shellcheck -S warning`:
  - `tools/site_batch.sh`: 7 findings, b90113a has 8 (the same codes, none new).
  - `tools/site_batch_remote.sh`, the test, `tools/site_lane.sh`: 0.

## Round 2 (Codex, Antigravity: CHANGES)

Every finding (A-P) was fixed; none is rebutted. Line numbers are in the round-2 head. `R`, `S`, `L`, `T`, `M` as above;
`MS` = `tests/mock_site.py`. Round-2 tests are T22-T36, one per behavioral finding (A-O); P is nits. Off mode (no
`SITE_REMOTE_WAVES`) is unchanged: the renewal loop for it is b90113a's, byte for byte (S:217-223), and `run_phases`
runs as before (S:1123: the new guard needs `REMOTE`).

**A. `sorry` disqualified statements (both).** Fixed. `r_parity` (R:300-309) mirrors PARITY.md: a statement stops at
compile, so it needs `parity: "reviewed"` and `compile` only; the `sorry` rule and guard/axioms apply to proofs and
reductions only. T22: a statement whose server log mentions `sorry` lands from the server, its proof after it, no
check on the runner.

**B. Room waits stalled waves (both).** Fixed. The main loop (R:512-528) is one loop: send (r_submit), then a wave when
one is due (every `BATCH_WAVE_SECONDS`, and at once when nothing is in flight and files were accepted since the last
wave, R:521), then poll what is in flight or nap (`r_nap`, R:448: never past the next wave's time or the deadline). A
429's Retry-After is no longer a `sleep` inside r_submit either: it sets `r_hold` and returns 3 (R:213-218), so the
loop keeps landing and polling. A wave that lands nothing is not repeated until `BATCH_WAVE_SECONDS` (no spin).
T23: room 1, then 0 for ~12 capacity reads: the first file lands and is reported in a wave while the second waits (two
landing commits, the first holding only the first file).

**C. Unacknowledged wave rows (both).** Fixed. `report_wave` (S:333-344) marks REPORTED only the rows the site
answered `ok: true` (and that were sent); an `ok: false` row, a row missing from `.results`, or a failed report is
sent again by the next wave or the last report, and logged. `results wave` no longer marks anything. T24 (MS:
`omitrows`): a wave row left out of the answer is sent again by the last report and lands as reported.

**D. Rejections against the wrong context (Codex).** Fixed. `r_ctx_rej` (R:277-291), called for every rejection
(R:326-331): each prerequisite in the file's chain must have at `env_commit` the blob it was meant to be checked
against: START's for one not in the claim, the landing tip it was sent on (`RBASE`) for one in the claim. Different or
unreadable: `r_infra` (checked again, bounded by the week rule), never rejected. T25: main moves to a commit with a
changed statement (on main) and the server rejects the proof against it: deferred, "checked again".

**E. Server renewals and the site lease (both).** Fixed. Remote mode has its own renewal loop (S:225-248): two clocks,
each with its own due time, ticking every 2 s. The site claim is renewed first when due (every `SITE_RENEW_SECONDS`).
The server batches are renewed when their due time (`lease_s / 3`) comes: each call is cut at 10 s (`renew` timeout,
L:220, inside `timeout 15`), batches in `$BC/remote.done` (ended, lost, cancelled, or a cancel pending: `r_done`,
R:74) are skipped (pruned), and if the site renewal falls due meanwhile the rest are left for the next tick, after it
(the server due time is not advanced until all were renewed). T26 (M: `renewslow` 30 s): two batches, the first ended
at once; the site claim is renewed within 72 s of the claim (`SITE_RENEW_SECONDS` 60), the ended batch is never
renewed, the open one is.

**F. Unbounded infra deferrals (both).** Fixed. Every deferral that is the server's doing goes through `r_infra`
(R:120-135), which logs and uses `block` (the week rule; `SITE_REMOTE_FAULT=local`: checked here instead): a queue
that stays full (R:219-221), a result with no verdict or a cancelled job (R:359), a lost batch (404, a batch that ended
without the file's result: `r_lost_batch`, R:372-383), the server silent for `SITE_REMOTE_LOST_SECONDS`, and no verdict
or no room within `SITE_REMOTE_WAIT_MAX` (R:538-545). Only the run's deadline and a stopped landing still use
`keep_place` (not the server's doing). T27: a receipt past its week is rejected "(waited a week)" for a job with no
verdict, a lost batch, and a queue that stays full (exit 7).

**G. Dispatch and polling ignored the deadline (Codex).** Fixed. r_submit checks `time_left(try + tail)` before
every part (R:189-191; the files not sent go back with `keep_place`); r_post retries only while that holds (R:165);
r_poll stops at `deadline - SITE_REMOTE_TAIL` and shortens its long-poll to fit (R:411-412); the nap is bounded too
(R:448). Files sent but unanswered at the deadline go back and their batches are cancelled (R:536-541, R:545).
T28 (M: `postdelay` 8 s, deadline 73 s, try 60 s, tail 5 s): the first part is sent, the next two are not; the first
lands, the others are deferred "the run's deadline is too near…"; one POST.

**H. Failed cancellations forgotten (Codex; Antigravity: no retry on 404).** Fixed. `r_cancel_all` (R:461-484): a
cancel that fails 3 times stays in `$BC/remote.batches` (RCANCEL; no longer renewed), and is tried again at the next
opportunity: the EXIT trap (`r_exit`, R:487-491, S:216), which also logs what is still open. A 404 counts as done and
is never retried. T29 (M: `deletefail` counted, `delete404`): 3 failures then success at the exit (4 DELETEs, "on a
later try", nothing left open); a 404: one DELETE. T12 now expects 6 DELETEs and the "still open" log.

**I. Lapsed/stopped claims still sent and checked (Antigravity).** Fixed. The loop tests `lapsed`/`stop` first
(R:513), before any r_submit; after the loop, files left to check here are given back (`keep_place`, R:532-535), and
`run_phases` is skipped in remote mode once landing stopped (S:1123). T30: the claim lapses at the first wave: one
POST, no check on the runner, the lint-fault file deferred "the claim's landing stopped before it was checked".

**J. Lean timeouts cut short counted as the author's (Antigravity).** Fixed. lts-check's `timeout_s` on a `lean`
timeout is Lean's own limit (lts-check:232, 419: `min(LTS_CHECK_TIMEOUT, left − 20 s)`). The second-try rule applies
only when `timeout_s >= SITE_REMOTE_MIN_LEAN_S` (default 1500, or 5/6 of a shorter `try_timeout_s`, R:501); otherwise
`r_infra` ("left its Lean check only N s of the try", R:345-354). T31 (M: `slowcut`, timeout_s 900, `slow` 1): deferred,
not rejected, not marked slow.

**K. 400/413 and exit 6 (Antigravity).** Fixed. `r_infra` sets the back-off flag for every server-side failure
(R:127), so a claim the server failed before anything was sent exits 7 (S:1151). 400/413 (R:222-229) are logged as
errors ("a client bug or a file too big"); the part is halved until the file the server refuses is alone; that file is
logged by name and goes through `r_infra` (`block`, or checked here with `SITE_REMOTE_FAULT=local`): never rejected.
T32 (M: `toobig` → 413): two files, three POSTs, the good one lands, the big one deferred and logged; a claim of only
the big file exits 7.

**L. env_commit not on main; lazy fetch (Antigravity).** Fixed. `r_env_ok` (R:240-254) requires env_commit to be an
ancestor of (or equal to) `refs/batch/main`, fetching main again once per unknown env_commit (`RENVF`), and returns 3
otherwise (`r_infra`, for accepts and rejections alike, R:319-325). Every object probe (`cat-file -e`, `merge-base`,
`ls-tree` in `r_blob`) runs with `GIT_NO_LAZY_FETCH=1`. T33: env_commit an open branch's commit that contains the
base: the accept and the rejection are both deferred "not on main". T8 and T15 now use commits of main (an older main;
a statement changed and changed back on main).

**M. `fault=local` lost server deferred (Antigravity).** Fixed by F: `r_lost_batch` and the end-of-loop `lost`/`wait`
paths use `r_infra`, which checks here under `SITE_REMOTE_FAULT=local`. T34: events 404 in land mode with `local`: the
file is checked here and lands.

**N. Check mode: a server-rejected prerequisite left its dependent local (Antigravity).** Fixed. `r_rejdep`
(R:106-113), applied in every `r_settle` pass: a file to be checked here whose prerequisite in the claim was rejected is
rejected with `plan()`'s reason, never checked. T35: check mode, a statement the server rejects and its proof: the proof
is rejected "its prerequisite … was not merged", no check on the runner.

**O. One-file parts as room trickles in (Antigravity).** Fixed. While files are in flight, a part waits until the room
holds `SITE_REMOTE_MIN_PART` files (8, or all that are left) (R:193-198); with nothing in flight it is sent at once.
Extracted content is cached per file (`RFILE`, R:179-183). T36: room 1 four times while a straggler runs, then 4: two
POSTs, the second with the 3 files (b90113a's head: four POSTs).

**P. Nits.** Fixed. `urllib.parse.quote(…, safe="")` everywhere (L:173, 215-222); `_submit` catches manifest/file read
errors and answers status 0 with the reason (L:138-147); `r_post` resets the liveness clock only for answers below 500
(R:164); the unused `sent=()` is gone; `r_cancel_all` treats 404 as done (R:471).

### Round 2 tests and checks

- `tests/test_site_batch_remote.sh`: 151 checks (105 in round 1), all passed (T1-T36).
- `tests/test_site_batch.sh`: all pass except the two "tree-less sweep" checks, which fail identically on a b90113a
  worktree in this environment (git 2.43, lazy fetching).
- `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all passed. `tests/test_leanfast_sign.py`: sign, events, nonce ok.
- `bash -n`: clean. `shellcheck -S warning`: `tools/site_batch.sh` 8 findings, the same as b90113a (none new);
  `tools/site_batch_remote.sh` and the test: 0.

## Round 3 (Codex, Antigravity: CHANGES, no blockers)

R = `tools/site_batch_remote.sh`, S = `tools/site_batch.sh`, T = `tests/test_site_batch_remote.sh` (case numbers).
Off mode (no `SITE_REMOTE_WAVES=1`) is unchanged: `renewal_stop` (S:175-184) now loops over the pid lines of
`renewal.pid`, which holds the one pid it held before; T9 and `tests/test_site_batch.sh` cover it.

**1. Unsent files at the end of the wait (both).** Fixed. The exit-time routing (R:571-597) now runs *before* `r_settle`,
so dependents follow their prerequisite (checked here with a prerequisite checked here, back with one that went back,
rejected with a rejected one), and covers both `wait` and `lost`:
- sent, no verdict: `check` → checked here (as before); `land` → `r_infra` (as before);
- never sent (`r_ready`), `wait` or `lost`: `check` → checked here (`LOCAL`, then `run_phases`: the official check, so
  never worse than without the server); `land` → `r_infra` ("had no room for it within …" / "stopped answering before it
  was sent": `block`, a week at most; `SITE_REMOTE_FAULT=local`: checked here). The unbounded `keep_place` is left only
  for the deadline and a stopped landing.
T37: (a) `check`, room 0 throughout: both files checked here and landed, no POST (b90113a+round 2: deferred a week);
(b) `land` + `local`, room 0: the statement is checked here and its proof (waiting for it to land) follows it, both land
(before: the proof was kept, "not checked in this run"); (c) `land`, a straggler in flight, the next part held by a
429's Retry-After (120 s) while the events answer 503: after `SITE_REMOTE_LOST_SECONDS` the sent file and the two unsent
ones go through `r_infra`, and the unsent one past its week is rejected "(waited a week)" (before: `keep_place`).

**2. Timeout-derived rejections skipped the env rules (both).** Fixed. `r_verdict` (R:339-366) computes `lean` (a Lean
timeout that counts: phase `lean`, not a lock wait, `timeout_s >= SITE_REMOTE_MIN_LEAN_S`) first, and applies `r_env_ok`
to accepted, rejected *and* `lean`, and `r_ctx_rej` to rejected and `lean`, before `SLOWREP` (first timeout) or the
second-try rejection. T38: a second-try timeout against an older env_commit → deferred "older main" (before: rejected);
a first timeout whose statement at env_commit is not the one meant → deferred "a prerequisite … not the one this claim
meant", not counted as slow (before: `slow: true`).

**3. Minimum part above what can ever fit (both).** Fixed. `want` = min(files left, `SITE_REMOTE_MIN_PART`,
`limit_queued_all` − this claim's files in flight, 1 at least) (R:213-217); a part never waits for room the server can
never show while our own files hold it. (`want` above `room` still waits, which is the point of the minimum part; it is
never above what can fit.) T39: limit 4, a straggler in flight, room 3, `MIN_PART` 8: the 3 files go at once (second
POST < 5 s after the first; before: held ~8 s until the straggler ended).

**4. Time budgets (both).** Fixed.
- `r_nap` (R:480-491) is clamped to min(Retry-After or `SITE_REMOTE_ROOM_SECONDS`, the next wave, the end of the wait
  `r_until` = start + `SITE_REMOTE_WAIT_MAX`, the deadline less the tail).
- The loop (R:551-569) checks the deadline, `SITE_REMOTE_LOST_SECONDS` and `SITE_REMOTE_WAIT_MAX` at its top, before
  `r_submit`; `r_submit` checks `r_until` and the silence again before every part (R:211-212), and `r_post` retries
  only within `r_until` (R:181-182).
- Every call to the server goes through `r_lf` (R:78-86): `timeout` at min(the step's own bound, the deadline, `r_until`
  while waiting), 5 s at least; a call cut short is "no answer" (status 0). The fetch in `r_env_ok` is cut at 60 s
  (R:273); the renewal calls at 15 s (S:241-247).
T40: (a) room 0 with `SITE_REMOTE_ROOM_SECONDS=600`, `WAIT_MAX=3`: the run ends in seconds and the file is checked here
(before: a 600 s nap); (b) a POST that takes 3 s ends the 2 s wait: no second or third part is sent, the three files are
checked here (before: three POSTs). T45: a POST that hangs 30 s is cut at 5 s, not retried past the wait, the file
deferred, exit 7, the run < 20 s.

**5. Site renewal could starve server leases (Codex).** Fixed. Remote mode runs two background loops (S:226-251): the
site's claim every `SITE_RENEW_SECONDS` (as off mode's loop), and the server batches every `lease_s / 3` from the start of
the previous round, all open batches renewed in parallel, each cut at 15 s (< the 20 s minimum of `lease_s / 3`), batches
in `remote.done` skipped. Neither loop waits on the other; `renewal_stop` kills both. T41: the site's renewal hangs 50 s
(the mock site answers one request at a time) and every server renewal hangs 30 s: the open batch is still renewed in
[+30, +50) and [+50, +72] s after the claim (before: nothing between ~+40 and ~+110, past a 60 s lease), and the site's
claim is renewed within 72 s. T26 (round 2) still passes.

**6. Mutable checked environment (Codex).** Rebuttal (site side) plus a documented server dependency. lts-check
(`lts-api/deploy/lts-check`, lines 14 and 28-32) reads `ENV_COMMIT` once from `/srv/lts/fcmain/.oma-main` and re-reads
it only after it ran `lts-fcsync` itself (`sync_main`, lines 91 and 179); the `lts-fcsync` timer can still refresh
fcmain/omamain during a compile. Its results carry no other identity of the compiled tree: `lint_commit` is the same
value ("kept for older callers; the same value as env_commit", line 167), `checksh_sha`/`parity` identify main's
check.sh, not the modules compiled, and there is no sync generation or tree hash. So the site cannot pin what was
compiled; it keeps the blob comparison against env_commit (`r_ctx_same` at landing, `r_ctx_rej` for rejections), which
is exact whenever fcmain did not move mid-check; lts-check's own note (line 30) is that statements and reductions are
add-only there, so a mid-compile refresh can only add modules. Server follow-up (PR-BODY "Known
limits"): build each main into its own directory and flip a symlink, so env_commit is exactly what was compiled.

**7. Exit 6 instead of 7 when nothing was checked for the server's or runner's sake (Antigravity).** Fixed. `r_backoff`
is now also set by the round's deadline deferral (R:209, R:560), the deadline break (R:554) and a file that could not be
read to send it (R:198-199); S:1152-1156 exits 7 when `REMOTE`, nothing checked and `r_backoff`. T42: a deadline too near
to send anything → exit 7, no POST (before: 6); a file whose content cannot be written for the POST → exit 7 (before: 6).

**8. Nits (Antigravity).**
- cap after a single-file isolation: restored to 500 (R:253). T43: `[toobig, a, b, c]` → 4 POSTs (4, 2, 1 refused; then
  the 3 in one), before 6.
- shortest-proof rule on a reverted landing: handled. `r_ctx_rej` (R:301-319) also compares the file's *own* path at
  env_commit with the commit it was sent on (`RBASE`); a difference (a landing, or a reverted landing, meanwhile: the
  rule lts-check applies weighs the file against main's copy there) returns 4 → `r_infra`, checked again, never rejected.
  T44: a proof rejected by a server whose env_commit added that proof path → deferred (before: rejected).
- `remote.batches` rewrite: written to `remote.batches.tmp` and `mv`ed (R:520-522).
- the container path in the test comment: removed (T, round-2 header).

### Round 3 tests and checks

- `tests/test_site_batch_remote.sh`: 183 checks (151 in round 2), all passed (T1-T45). Each round-3 case (T37-T45) was
  also run against the round-2 head (01e2f2eea, with the new mocks): all nine cases fail there (18 failed checks).
- `tests/test_site_batch.sh`: all pass except the same two "tree-less sweep" checks that fail at b90113a here (git 2.43,
  lazy fetching). `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all passed. `tests/test_leanfast_sign.py`: sign,
  events, nonce ok.
- `bash -n`: clean. `shellcheck -S warning`: `tools/site_batch.sh` 7 findings, all present at b90113a (b90113a has 8:
  `MERGED` is now used through the sourced file); `tools/site_batch_remote.sh` and the test: 0.

## Round 4 (Codex, Antigravity: CHANGES; one blocker)

R = `tools/site_batch_remote.sh`, S = `tools/site_batch.sh`, L = `tools/leanfast.py`, M = `tests/mock_leanfast.py`,
T = `tests/test_site_batch_remote.sh` (case numbers). Off mode (no `SITE_REMOTE_WAVES=1`) is unchanged: every line
touched in S is behind `REMOTE` (the trap order and the pre-claim capacity call); `tests/test_site_batch.sh` covers it.
Each round-4 case (T46-T52) was also run against the round-3 head (bb405a3e7, with the new mock): all seven fail there
(15 failed checks).

**1. BLOCKER: mutable server environment (Codex).** Fixed on the site side; the rest is a server dependency.
- `land` lands a server accept only when its result carries `env_pinned: true` (R:411 `r_pinned`, R:413-440): the field
  lts-check will add once it compiles against an immutable per-commit snapshot named by `env_commit`. Without it the
  accept is checked on the runner (`LOCAL`, the official check), as in `check` mode, and logged ("does not say its
  environment was pinned"). The full landing condition is now: `land`, a new file, its prerequisite in the claim landed,
  parity (`r_parity`), `env_pinned`; then the env rules (`r_env_ok`) and, at landing, the blob rule (`r_ctx_same`).
- Rejections: mirrored from `check` mode, as asked. `check` mode takes a server rejection (and a Lean timeout that
  counts) as final when `r_env_ok` passes (env_commit a commit of main containing the commit the file was sent on) and
  `r_ctx_rej` passes (each prerequisite at env_commit is the one meant; the file's own path as on START). That is
  unchanged and now the same in both modes, with or without `env_pinned` (documented in R's header and at `r_pinned`).
  Residual risk, stated in PR-BODY: on an unpinned server a rejection can come from a context that was briefly
  different (a statement added and reverted mid-check); it then costs the author a resubmission, never a wrong landing.
- PR-BODY "Rollout" step 3: `land` needs the parity build **and** `env_pinned` results; "Known limits" updated.
- T46: `land`, results without `env_pinned`: both files checked on the runner (2 local checks) and landed from there
  (round 3: landed with no local check); with `env_pinned` and parity: landed, 0 local checks; an unpinned rejection is
  still final.

**2. Wait/request budget (both).** Fixed.
- `r_budget` (R:88) is the time left (deadline; `r_until` while waiting). `r_lf` (R:98) no longer grants 5 s after it:
  once the budget is spent no call is made (exit 126); a call the budget cut short exits 125. Only the cancels have a
  budget of their own (finding 6) and `r_recover` (finding 4).
- `r_poll` (R:525) checks `r_until`, the loss limit and the deadline tail before every batch and stops; a long-poll's
  wait is min(20, or 5 with several batches open; time left − 2), none under 3 s (then it pauses to the end of the
  wait instead of spinning). A long-poll the budget cut (125/126)
  ends the pass and is not added to `r_silent`; only the server's own non-answers are.
- The POST after a capacity call: `r_submit` re-checks `r_until` between `r_cap` and the POST; the POST goes through
  `r_lf`. A POST the budget cut or never sent (125/126, R:186-217) means "not sent, the wait is over" (`r_unsent`):
  `r_submit` returns 3 and the main loop ends the wait, so the files are routed as unsent (check: checked here; land:
  `r_infra`), not as a server failure; its pending entry stays for `r_recover`.
- `r_env_ok`'s fetch (R:342) is cut at min(60 s, the time left), and skipped once that is spent.
- `remote_checks` (R:656, R:668): the wait ends at `now >= r_until` (was `> r_wait`), and the loop never enters
  `r_poll` or `r_nap` at or after `r_until`.
- T47: (a) `land`, a straggler, `WAIT_MAX=7`: no events request asks for a wait reaching past the wait's end, and no
  GET is made after it (round 3: four long-polls with `wait=20` after the end); (b) every events request takes 40 s,
  `WAIT_MAX=35`, `LOST_SECONDS=30`: the wait ends "no verdict within 35s", not "stopped answering" (round 3: the cut
  long-poll counted 39 s of silence).
- Earlier cases updated for the new rules: T40 and T45, a POST cut at the wait's end is no longer a server failure
  (`check`: the files are checked here; the part's `client_batch_id` is recovered); T7b, `SITE_REMOTE_WAIT_MAX` 6 instead
  of 2 (with 2 s no long-poll of 3 s fits, so the rejection was never read); T14, a 503 refused three times is
  followed by one recovery POST of the same `client_batch_id` (4 POSTs, one id).

**3. Submitted bytes differ from landed bytes (Codex).** Fixed.
- L:140-155: `_submit` and `_file` read each file as bytes (`open(..., "rb")`, manifest with `newline=""`) and decode
  strict UTF-8; a file that is not UTF-8 raises (nothing sent, never altered).
- R:255-268: before a file is sent, the bytes extracted for it must hash (`git hash-object --stdin`, no filters) to the
  receipt's `BLOB`, and be valid UTF-8 (`iconv`); otherwise it is checked on the runner (logged). Receipts reach the
  runner as JSON strings (`jq -j .content`), so in practice they are always UTF-8; the check is a guard. The gateway
  takes `content` as a JSON string and stores `content.as_bytes()` (lts-api main.rs:620-623), so UTF-8 bytes round-trip.
- M logs the git blob id of each file's content as received. T48: a CR-only and a CRLF statement arrive with their
  receipt's blob ids and land with them (round 3: sent with LF line ends, other blob ids).

**4. A POST timeout could abandon a batch the server made (Codex).** Fixed.
- `r_post` (R:186) appends `client_batch_id`, base and manifest to `$BC/remote.pending` before sending; an answer that
  says whether the batch was made (< 500) removes it (`r_pending_end`, R:219). The in-budget recovery is `r_post`'s
  own retry with the same `client_batch_id` (the server answers 200 `duplicate: true` with the batch).
- `r_recover` (R:227), run first by `r_cancel_all` (end of `remote_checks`, and `r_exit`): each pending id is POSTed
  again with its manifest (15 s, a budget of its own; the server needs the files, an empty batch is a 400), the batch it
  names is added to `remote.batches` and cancelled. A refusal (< 500) means none was made; no answer is logged (the
  lease ends it).
- M: `postlate` makes the batch, then answers late. T49: `check`, the POST's answer comes after `WAIT_MAX=3`: the file
  is checked here and lands, the same `client_batch_id` is POSTed again and its batch cancelled (round 3: one POST, no
  DELETE, the file deferred a week).

**5. Deadline: unsent prerequisites deferred after `r_settle` (Antigravity).** Fixed. The exit-time routing (R:678-692)
now also handles `why=deadline` and `why=stop`: a ready file never sent goes back (`keep_place`, "the run's deadline came
before it was sent to the checking server") before `r_settle`, whose `defer_dependents` then sends its dependents back
with it, a `LOCAL` one included. Note: before, `run_phases` deferred such a dependent itself (its first step is
`defer_dependents`), so no wrong check ran; it was left undecided by `remote_checks`, which is what the fix removes.
T50: `check`, three stragglers whose long-polls hang take the run past the deadline while a statement waits for room:
the statement goes back with the new reason, its proof "its statements/z50.lean waits", "0 files left to check here"
(round 3: "1 files left to check here", the statement "not checked in this run").

**6. `r_exit` with a stale budget and before `renewal_stop` (Antigravity).** Fixed. The EXIT trap is now
`renewal_stop; r_exit` (S:219): the renewal loops stop first. `r_exit` clears `r_until`, and `r_cancel_all` tries each
DELETE 3 times, each cut at 10 s, without `r_lf` (a fixed budget, not the run's). T51: a run killed mid-wait, every
DELETE taking 7 s: its batch is cancelled, nothing left open, no renewal after the DELETE (round 3: cut at 5 s, "could
not cancel").

**7. Nits (Antigravity).** Fixed.
- `r_ctx_rej` (R:377): the file's own path at env_commit is compared with START (was `RBASE`), and a prerequisite in the
  claim with its claim blob `BLOB[j]` (was its blob on `RBASE`). T52 (b): a file sent after a wave, on the landing tip,
  whose own path another lane landed after START: deferred "its own path … not the one this claim meant" (round 3:
  rejected).
- The pre-claim capacity call goes through `r_lf` (S:209): cut at the run's deadline. (No separate case: it is the same
  call with a bound that the deadline test T42 already exercises.)
- `r_verdict` no longer runs `r_env_ok` on an accept that is checked here anyway (`check` mode, or not landable): T52
  (a): `check`, an accept against an older main is checked here and lands (round 3: deferred "an older main").

### Round 4 tests and checks

- `tests/test_site_batch_remote.sh`: 214 checks (183 in round 3), all passed (T1-T52). Each round-4 case (T46-T52) was
  also run against the round-3 head (bb405a3e7, with the new mock): all seven fail there (15 failed checks). T28's
  deadline is now +72 s instead of +73 s: with +73 the second part could still be sent when the run started early in
  a second (the 8 s POST then ended exactly 65 s before the deadline); seen once in this round's runs.
- `tests/test_site_batch.sh`: all pass except the same two "tree-less sweep" checks that fail at b90113a here (git 2.43,
  lazy fetching). `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all passed. `tests/test_leanfast_sign.py`: sign,
  events, nonce ok.
- `bash -n`: clean. `shellcheck -S warning`: `tools/site_batch.sh` the same findings as round 3 (identical list; all
  present at b90113a); `tools/site_batch_remote.sh` and the test: 0.

## Round 5 (Antigravity: LGTM; Codex: CHANGES, two majors)

R = `tools/site_batch_remote.sh`, S = `tools/site_batch.sh`, M = `tests/mock_leanfast.py`, T = `tests/test_site_batch_remote.sh`
(case numbers). Off mode is unchanged: the only line touched in S is the `rm -f` of the claim's working files (S:216),
which already ran in both modes and now also names `remote.pending`; `tests/test_site_batch.sh` covers off mode. Each
round-5 case (T53-T61) was also run against the round-4 head (90415964e, with the new mock and test): 11 checks fail
there, in every case but T59 (see the T59 note below).

**Major 1. A pending POST was dropped before its batch was safely found (Codex).** Fixed.
- A `client_batch_id` now leaves `$BC/remote.pending` only when (a) its batch id was validated and registered in
  `remote.batches` (R:338, in `r_submit` after `RB`/`remote.batches` are written; R:262 in `r_recover`), or (b) the
  server refused that POST outright, so it made nothing (`r_refused`, R:233). The gateway was checked for (b)
  (lts-api `main.rs` `post_batch` and `create_batch`): 400 and 413 depend only on the body (validation, JSON, body
  size), so every try of the same body gets them; a 429 comes after the `client_batch_id` lookup found no batch
  (`main.rs:556-575`), so none exists; a 401 refuses that request only, so it counts as "no batch" only when it
  answers the id's only POST (`t == 0` in `r_post`). Every other answer keeps the entry: no answer, a cut, a 5xx, any
  other 4xx, and a 200/202 without a usable batch id.
- `r_post` (R:195) no longer ends the entry on any status below 500 (it never sees the batch registered); it adds
  the entry once per id (a 429's resend of the same id does not add a second line).
- `r_submit` 200/202 without a batch id (R:332): logged as an error, the files are the server's doing (`r_infra`, as
  before), and the entry stays, so `r_recover` finds the batch and cancels it.
- `r_recover <budget>` (R:247): up to 3 POSTs per entry, each cut at 15 s, all within a fixed budget of its own: 15 s
  at the end of `remote_checks`, 30 s at the exit (`r_exit` -> `r_cancel_all 30`, R:663). A 401 is never taken as "no
  batch" here (an earlier try may have made one). An unresolved entry is kept for the exit's tries. Whatever is still
  pending after them is logged at the exit, one line per id: "error: whether the checking server made a batch for
  <id> is not known (...): not cancelled; a lease (<n> s) ends its queued jobs, not running ones". `r_exit` and the
  open-batches log line now say what Codex pointed out: lts-api's lease expiry (`expire_leases`, main.rs:662-690)
  cancels queued jobs only.
- M: `dup503` (a repeated id answers 503), `made503` (the batch is made, then a 503), `noid` (202 without a batch id).
- T53: the POST's answer comes after `WAIT_MAX=3` and the recovery POSTs at the end of the checks get 503 three
  times: the entry stays, the exit's recovery finds `b_N` and cancels it (5 POSTs of one id, a DELETE, no
  "not known" line). Round 4: one recovery POST, entry dropped, no DELETE. With 503 every time: the exit logs the id as
  unresolved, at most 7 POSTs, no DELETE.
- T54: (a) a 202 without a batch id: the file deferred ("the checking server's answer had no batch"), its batch found
  and cancelled (round 4: never cancelled); (b) the first try makes the batch and answers 503, the retry gets 401
  (twice: `tools/leanfast.py` signs again once): the files deferred (HTTP 401), the batch found and cancelled (round
  4: the 401 ended the entry, nothing cancelled).
- T14 updated: a server that answers 503 to every POST now sees 9 POSTs of one id (3 in the run, 3 at the end of the
  checks, 3 at the exit), then the id is logged as unresolved (round 4: 4, then dropped).
- T45 updated: a POST that hangs 30 s is cut at `WAIT_MAX=4`, then tried for 15 s at the end and 30 s at the exit;
  the run's bound in the test goes from 35 s to 65 s.

**Major 2. The deadline's tail was not fully protected (Codex).** Fixed.
- `r_budget` (R:95) cuts at `deadline - r_tail` (and `r_until`), not at the deadline. So every request through `r_lf`
  stops before the tail: the POST, the capacity call, `r_reconcile`, the events long-polls, and `r_env_ok`'s fetch
  (R:378, `r_budget 60`). `r_tail` is 0 until `remote_checks` sets it, so the pre-claim capacity call in S is still cut
  at the deadline alone. The cancels and `r_recover` keep their own fixed budgets.
- `r_poll` (R:563): the wait it asks for is at most `rest - 2`, where `rest` is now this tail-aware budget, and the
  call is cut at the same budget by `r_lf`, so a long-poll gets no time past it (the separate deadline-tail line is
  gone, folded into `r_budget`).
- The admission (`r_try + r_tail` before the deadline) is checked again in `r_submit` right before the POST, after the
  capacity call (R:320). If it fails, the files left go back with "the run's deadline is too near to send it to the
  checking server" (keeping their place, exit 7 if nothing was checked), as at the top of the loop.
- M: `capdelays` (one delay per capacity call). T55: 72 s left, `TRY_TIMEOUT=60`, `TAIL=5`, the second capacity call
  takes 20 s: no POST, the file goes back, exit 7 (round 4: POSTed and landed). T56: events requests that hang, a
  deadline 80 s away, `TAIL=15`: the cancel comes at most 12 s before the deadline (round 4: at the deadline).
- T50 updated: its hanging long-polls are now cut at the tail's start, so the loop reaches the waiting statement once
  more before the tail and sends it back as "the run's deadline is too near to send it" instead of "the run's
  deadline came before it was sent". Both are `keep_place` with no try used, and the case's point holds: its proof
  goes back with it, and nothing is left to check here. The test accepts either wording.

**Antigravity nits.** All fixed.
- `remote.pending` is removed at the start with `remote.batches` and `remote.done` (S:216). T57: an entry left by an
  earlier run is never POSTed (round 4: `r_recover` POSTed `cold-r1-p1`).
- `r_try` and `r_tail` get values when R is sourced (R:91), so `r_post` and `r_recover` are safe under `set -u` even
  before `remote_checks` (`r_recover` also uses `${r_try:-1800}`, `${r_lease:-900}`). This only guards: with the
  pending file removed at the start, no entry can exist before `remote_checks`, so no case can trigger it.
- `r_poll` dead zone (R:573): a poll runs whenever at least 2 s are left, asking for a wait of `rest - 2` (down to 0)
  instead of sleeping through the last 1-4 s; under 2 s it pauses to the end. T58: with a straggler that never comes
  in time, events requests go on until 2 s before `WAIT_MAX=14` (round 4: none in the last 4 s; the round-4 run
  above: the last one 5 s before the end).
- The error spin (R:588): after an events error the pause is `r_budget 5`, i.e. 5 s or what is left of the wait,
  instead of no pause at all once fewer than 5 s were left. T59: `eventsdown` with `WAIT_MAX=12`: at most 5 events
  requests. Note: round 4 spun only when an error came in the second in which exactly 5 s were left, which depends on
  where the run's start falls within a second. So T59 passes at round 4 in most runs; it guards the bound but does
  not reliably show the old spin.
- `r_nap` (R:620) sleeps to `r_until`, not one second past it. T60 (a `sleep` wrapper logs every pause): with no
  room and `ROOM_SECONDS=600`, no pause ends at or after the wait's end + 1 s (round 4: the pause ended 1 s after it).
- Land mode, a POST cut at the wait's end: its files were reported as "the checking server had no room for it within
  Ns". `r_submit` marks a cut part's files (`RCUT`, R:327), and the exit routing (R:732) reports them as "the
  checking server did not answer the POST that sent it within the Ns wait" (still `r_infra`). T61: `land`, the POST's
  answer comes after `WAIT_MAX=3`: the new wording, and its batch found and cancelled (round 4: "had no room").

### Round 5 tests and checks

- `tests/test_site_batch_remote.sh`: 230 checks (214 in round 4), all passed (T1-T61). Round-4 head with the new mock
  and test: the round-5 cases fail 11 checks (T53 x2, T54 x2, T55 x2, T56, T57, T58, T60, T61); T59 passes there (note
  above).
- `tests/test_site_batch.sh`: all pass except the same two "tree-less sweep" checks that fail at b90113a here (git
  2.43, lazy fetching). `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all passed. `tests/test_leanfast_sign.py`:
  sign, events, nonce ok.
- `bash -n`: clean. `shellcheck -S warning`: `tools/site_batch.sh` the same findings as round 4 (identical list, all
  present at b90113a); `tools/site_batch_remote.sh` and the test: 0.

## Round 6 (Antigravity: LGTM; Codex: CHANGES, one major)

Head `57473cef4` (round 5: `53f86460f`).

**Major. A 413 could drop an unresolved POST's identity (Codex).** Fixed.
- lts-api answers 413 also from `read_body` (`main.rs:427-433`) when the body could not be read whole. That comes
  after the header precheck but before the signature and the `client_batch_id` lookup, so like a 401 it refuses that
  request only. It does not show that an earlier try of the same id made no batch.
- `RAMB[<client_batch_id>]` (R:87) records that a try of the id may have made a batch without saying so: no answer,
  a 5xx, a 200/202 without a batch id, or a POST the budget cut after it was sent (125). `r_post` (R:196) sets it and
  exports it as `r_amb`. It also keeps across calls of `r_post` for the same id.
- `r_refused` (R:240): 400 and 429 end the entry as before. 401 **and 413** end it only when `r_amb` is 0, that is,
  for a refusal of the id's first try that may have reached the server. A POST never sent (126) ends the entry only
  under the same condition (round 5 tested `t == 0`, which forgot a cut in an earlier call).
- `r_submit` (R:340): only that initial 413 splits the part (as before: down to the one file). A 413 after an
  ambiguous try goes to the `*` branch: the files are the server's doing (`r_infra`, "did not take the files (HTTP
  413 ...)"), a new round, and the id stays pending.
- `r_recover` (R:254) never takes a 413 as "no batch" (it already never took a 401): the entry stays for the next
  try, the exit's, and is logged there as unresolved if every try fails.
- M: `body413` ("n": the next n POSTs to `/v1/batches` answer 413 before the signature is checked).
- T62: (a) the first try makes the batch and answers 503, the retry gets 413: the file is deferred as "did not take
  the files (HTTP 413", the batch is found and cancelled (round 5: "refused to check it (HTTP 413)", the entry ended,
  nothing cancelled). (b) a POST cut at `WAIT_MAX=3`, the 3 recovery POSTs at the end of the checks get 413: all 3
  logged, the exit's recovery finds the batch and cancels it, nothing logged as "not known" (round 5: the first 413
  ended the entry, nothing cancelled). (c) a 413 to the first try of a 2-file part still splits it: two 1-file POSTs,
  both land (passes in round 5 too: a guard).

**Antigravity minors.** All fixed.
- `r_poll` at `rest == 2` (R:588): the poll that does not wait (`wait=0`) is made once per batch (`RFIN`); after it,
  a batch is not polled again, and a call that polled nothing pauses to the end of the budget (R:622). Round 5 sent
  `wait=0` polls in a loop for the last ~1 s of every wait that reached `SITE_REMOTE_WAIT_MAX`. T63: a straggler
  that never comes, `WAIT_MAX=14`: at most one `wait=0` events request (round 5: 5 in that run).
- `r_nap` (R:633): with no budget left (`r_budget`: `r_until`, the deadline less the tail) it returns at once
  instead of sleeping 1 s; the main loop's top then ends the wait. Otherwise it is capped by the same budget, then the
  Retry-After and the next wave, at least 1 s as before. No test of its own (a 1 s difference at the end of a wait).
- RCUT wording: `RCUT` is set only for a part whose POST may have reached the server (`r_unsent == 2`, R:335). A
  part whose POST was never sent (126, no earlier ambiguous try) is not marked, so it is reported as never sent, not
  as "did not answer the POST that sent it". At the deadline (R:755), a part whose POST was cut now reads "the
  checking server did not answer the POST that sent it before the run's deadline" instead of "the run's deadline
  came before it was sent".

### Round 6 tests and checks

- `tests/test_site_batch_remote.sh`: 236 checks (230 in round 5), all passed (T1-T63; 20 min). Round-5 head with the
  new mock and the new cases: 3 checks fail (T62a, T62b, T63); T62c passes there (a guard).
- `tests/test_site_batch.sh`: all pass except the same two "tree-less sweep" checks that fail at b90113a here (git
  2.43, lazy fetching). `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all passed. `tests/test_leanfast_sign.py`:
  sign, events, nonce ok.
- `bash -n`: clean. `shellcheck -S warning`: `tools/site_batch_remote.sh` and the test: 0 (`tools/site_batch.sh`
  unchanged in this round).

## Follow-up after round 7 (Codex, Antigravity: LGTM; Antigravity's two minors and a nit)

Head `4bfa66715` (round 6: `57473cef4`). `tools/site_batch.sh` is not changed, so off mode stays the same.

**Minor 1. A stale `RAMB[<client_batch_id>]` after a 429 (Antigravity).** Fixed.
- The scenario: try 1 of an id gets no answer or a 503, which sets `RAMB`. Try 2 gets a 429, which ended the pending
  entry but left `RAMB` set. After the Retry-After (`r_hold`), the same part goes out again under the same id. A real
  413 to that POST was then taken as ambiguous: the files went to `r_infra` (deferred) and the part was not split. A
  budget cut (126) or a 401 on that id would also have kept a pending entry for a batch that was never made.
- `r_pending_end` (R:248) now also clears `RAMB[<id>]`, since the entry ends only once the server has named the batch
  or refused the id without making one. `r_post` (R:232) clears `r_amb` when `r_refused` ends the entry. The next POST
  of the id starts fresh, so a 413 to it is treated as the body's and splits the part, as for a first try.
- M: `lost503` ("n": the next n POSTs answer 503 and make no batch, like a proxy that never reached lts-api).
- T64: a 2-file part gets 503 (no batch made), then 429 on the retry, then 413 after the Retry-After. It is split
  into two 1-file POSTs (posts `[2,2,1,1]`), both land, and `remote.pending` ends empty. Round 6 instead deferred both
  files as "did not take the files (HTTP 413", without a split.

**Minor 2. `r_nap` capped a 429's Retry-After at `SITE_REMOTE_ROOM_SECONDS` (Antigravity).** Fixed.
- `r_nap` (R:640) uses the Retry-After as the pause whenever one is pending (`r_hold`), whether it is longer or
  shorter than `SITE_REMOTE_ROOM_SECONDS`. Only after that does it apply the budget (`r_budget`: `r_until`, and the
  deadline less the tail) and the next wave. So Retry-After 120 with `ROOM_SECONDS=30` is now one 120 s pause, still
  bounded by the budget. Round 6 slept 30 s four times, and `r_submit` sent nothing in between (`r_hold`).
- T65: (a) Retry-After 12, `ROOM_SECONDS=2`: exactly one pause of 10-12 s and none of 2 s, and the file lands. Round
  6 made 5 pauses of 2 s. (b) Retry-After 60 with `WAIT_MAX=6`: no pause runs past the end of the wait, and the file
  goes back. This is a guard, and it passes in round 6 too.

**Nit. A 1 s mismatch at the deadline less the tail (Antigravity).** Fixed on the `r_budget` side.
- `time_left` (`tools/site_batch.sh:163`, `now + x <= deadline`) still has time at `now == deadline - r_tail`, but
  `r_budget` (R:97) treated that second as spent (budget 0). For that one second, the main loop went round with no
  budget: `r_poll` slept 1 s and `r_nap` returned at once. `r_budget` now counts the deadline's second the way
  `time_left` does (`deadline - r_tail - now + 1`). Its budget is therefore spent exactly when `time_left "$r_tail"`
  fails. `time_left` and off mode are unchanged. `r_until` (`SITE_REMOTE_WAIT_MAX`) is unchanged: the main loop
  already stops at `now >= r_until`, where the budget reaches 0.
- T66 (a unit case: `tools/site_batch_remote.sh` is sourced with `date` stubbed). At every second from 3 s before to
  3 s after `deadline - r_tail`, `r_budget 86400 >= 1` exactly when `time_left "$r_tail"` holds. `r_until`'s end is
  as before. Round 6 failed at `now == deadline - r_tail` (time left, budget 0).

### Follow-up tests and checks

- `tests/test_site_batch_remote.sh`: 242 checks (236 in round 6), all passed (T1-T66, 20 min). With the round-6
  `tools/site_batch_remote.sh`, 4 of them fail (T64's run and its outcome, T65a, T66). T65b passes there too (a guard).
- `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all passed. `tests/test_leanfast_sign.py`: sign, events,
  nonce ok.
- `bash -n`: clean. `shellcheck -S warning`: 0 on `tools/site_batch_remote.sh` and the test. `tools/site_batch.sh`
  is not changed.

## Round 8 (delta review of 57473cef4..4bfa66715)

- Antigravity: LGTM (all three follow-ups fixed).
- Codex: the `+ 1` in r_budget let a request run up to 1 s into the reserved tail (deadline=1000, tail=100, now=899 gave 2 s). Fixed in ff5211c65: r_budget = deadline - r_tail - now; r_poll and the main loop end on `time_left $((r_tail + 1))`, which holds exactly when the budget is at least 1 s. Test 66 now asserts now + budget <= deadline - r_tail at every second around the boundary. Full remote suite: all 242 checks pass.

## Rebase on 68e6418

site-second-try (PR #202396) moved from b90113a to 68e6418 for Guillaume's notes: a runner failure ("checker produced no verdict (exit N)") now goes back with `runnerFault`, no attempt spent, at most `SITE_RUNNER_FAULTS` (3) times a file (`sub_slow.f`), then counts as a normal fault; a file that passes after a slow try or a runner failure reports `slowPassed`, which deletes its `sub_slow` row. The claim's answer gains `runnerFaults`; a deferral gains `runnerFault` and `slowPassed`.

New branch `site-ordered-dispatch-r` = origin/site-second-try (68e6418) + the ten commits of b90113a..ff5211c65, rebased, + one commit for the integration (head 63630057d). `site-ordered-dispatch` is left at ff5211c65. Patch: `site-ordered-dispatch-r.patch` (`git diff origin/site-second-try HEAD`).

**Conflicts.** Only `tools/site_batch.sh`, twice, on the same line: the `declare` of the claim's arrays (68e6418 adds `RUNREP`, `PASSED` and `RUNF`; 65d28fbfc adds `REPORTED` and `AT_MS`, 30150b471 `ENVC`). Resolved by keeping both: `declare -A SLOWREP=() RUNREP=() PASSED=() REPORTED=() ENVC=(); declare -a AT_MS=() SLOW=() ATTEMPTS=() RUNF=() ...`. Everything else merged cleanly: `runner_failed`, the `RUNF` parse and the `results()` flags now sit next to the remote code, and the local runner-failure rule runs inside `run_phases` (the remote path's local checks get it too).

**runnerFault on the remote path.** I split the server outcomes that were all `r_infra` into two groups.
- A runner failure (`r_runner`): the server ran the file's check, and the check ended with no verdict. This covers a `fault` that is not the lint's, a job cancelled or failed, a result with no verdict, a timeout in `build`, `lint`, `shortest`, a lock wait or the gateway's `job`, and a Lean limit cut short by the build (`timeout_s` < `SITE_REMOTE_MIN_LEAN_S`). This is the server-side twin of "checker produced no verdict (exit 124)": the runner's own `timeout` killing the check. 68e6418 treats that as the runner's doing but bounds it per file, because a file can be what breaks the runner. With `SITE_REMOTE_FAULT=defer` the file goes back with `runnerFault: true` and the reason it had before, no try used, retried after `SITE_SECOND_TRY_SECONDS`, while `RUNF` < `SITE_RUNNER_FAULTS`. After that it is checked on the runner in this claim. There, a check that again gives no verdict meets the local rule with the count already at 3, so it becomes a normal fault: 68e6418's "then counts as a normal fault", decided by the runner as the final judge. No week rule applies to these: the count is the bound, and a file the server keeps failing is checked on the runner instead of being rejected after a week. With `local`, the file is checked here at once, as before.
- The server's doing (`r_infra`, unchanged: `block`, a week). This covers a POST refused or unanswered, an answer with no batch id, a queue that stays full, no room or no verdict within `SITE_REMOTE_WAIT_MAX`, the server silent, a lost batch (404) or one ended without the file's result, and an `env_commit` or context mismatch. None of these ran a check of the file, so they are not evidence about it. If they counted toward `sub_slow.f`, three runs of a server outage would use up every queued file's three runner failures, and the count is documented as "its check ended with no verdict". So they keep the week rule, which bounds an outage in time rather than per file. Lost batches are in this group: the whole batch disappears together, so the loss says nothing about any one file.
- Why not `block` for both groups: under `block`, a file whose own check keeps breaking the server would loop for a week and then be rejected "(waited a week)". With the count, it gets three server tries and then a check on the runner, matching how 68e6418 treats the runner's own failures.
- Why not `runnerFault` for both groups: see the second point above.

**slowPassed on the remote path.** An accept that the claim takes (`VERDICT=accepted` in `r_verdict`: `land`, a new file, parity, `env_pinned`, env rules) sets `PASSED` when the file had `slow` > 0 or `runnerFaults` > 0, the same condition as the local rule. If the file then goes back for another reason (no push this run, a refused push, its prerequisite went back), the deferral carries `slowPassed: true`. A file that lands sends nothing more, as in 68e6418 (a landed receipt shows no note). An accept that is checked on the runner (`check` mode, or no parity or pin) gets the flag from the local rule after that check. A deferral for a runner failure is never a pass. If the server accepted but the claim does not take the accept, the flag is not set: an untrusted accept does not clear the counts.

**Wave reports.** Waves report only landed and rejected rows (unchanged), and neither kind carries a flag in 68e6418. `results()` is shared by the waves and the last report, so any row it builds has the same flags in either. The deferral flags (`slow`, `runnerFault`, `slowPassed`) go in the claim's last report. Test 68 checks that a file with `slow` 1 and one with `runnerFaults` 1 land in a wave with no flags.

**Compatibility.** `second_try_ok` now also needs a numeric `runnerFaults` (68e6418). A site without it gets its claim checked on the runner on the remote path ("the site gives no slow/attempts counts"), as one without `slow` did before. The site and this job ship together.

**Tests and checks.**
- `tests/test_site_batch_remote.sh`: 262 checks (242 + 20), all pass (21.5 min). Claim fixtures carry `runnerFaults: 0`. Cases 4 (server crash), 19 (build-lock timeout), 27 (cancelled job: past its week it now goes back with `runnerFault`, no longer rejected; the lost-batch and full-queue rows still reject after the week) and 31 (cut Lean limit) now also assert `runnerFault`. New case 67 covers the count (2 → back, "3 of 3"); 3 → checked here and landed, for a fault, a build timeout and a cancelled job; a lost batch with count 3 is still `r_infra` with no flag; `local`; a site with no `runnerFaults` (checked here, no POST). New case 68 covers `slowPassed` for `slow` 1 and `runnerFaults` 2 accepted by the server with `SITE_PUSH_MAX=0` in `land`; none for a plain file; none for files with flags behind them that land in a wave; and `slowPassed` from the runner path in `check`. With site_batch_remote.sh reverted to its pre-integration version, cases 67-68 fail (7 failures), so they test the change.
- `tests/test_site_batch.sh`: everything passes except the two "tree-less sweep" checks (git 2.43 lazy fetch). 68e6418 itself, run in a separate worktree, fails the same 2, so the rebase adds no failures; 68e6418's own new cases (154 runner failure and its 4th, 167 slowPassed, 168 landed) pass.
- `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all checks pass. `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- `bash -n` is clean. `shellcheck -S warning`: `tools/site_batch.sh` has the same 9 findings as 68e6418, message for message; `tools/site_batch_remote.sh` and the remote test are clean.
- `tests/mock_site.py` needs no change: it logs reported rows as sent (the flags included), and the claim's `runnerFaults` comes from the test's fixtures, as `slow` and `attempts` do.

## Rebase on 63bac52

site-second-try (PR #202396) moved from 68e6418 to 63bac52 (review 7). What changed there: the `report` defer statements in `lib/submitstore.ts` bind contiguously (`?1` seq, `?2` claim, `?3` the time) and both `INSERT`s into `sub_slow` list `seq, n, f, at`; `tools/site_batch.sh` sets `PASSED` (so `slowPassed`) whenever a file with counts passes, matched as digits, no longer only when `second_try_ok`, so counts kept from before never outlive a pass even with `SITE_SECOND_TRY=0`; `SITE_RUNNER_FAULTS` is read as decimal (`08` is eight, not a bad octal); comments and tests (`tests/submit.test.mjs`, `tests/test_site_batch.sh` cases 168-173).

New branch `site-ordered-dispatch-r2` = origin/site-second-try (63bac52) + the eleven commits of `site-ordered-dispatch-r` (68e6418..63630057d), rebased, + one commit to align with the base (head 0e755111d). `site-ordered-dispatch-r` is left at 63630057d. Patch: `site-ordered-dispatch-r2.patch` (`git diff origin/site-second-try HEAD`).

**Conflicts.** None. 63bac52 touches `lib/submitstore.ts`, `app/api/queue/route.ts` (a comment), `tests/submit.test.mjs`, `tests/test_site_batch.sh` and three spots of `tools/site_batch.sh` (the second-try comment, `runner_max`, the `PASSED` line in `run_phases`), none of which our commits change.

**Aligned with the base.**
- `PASSED` on the remote path (`r_verdict`, an accept the claim takes): was `(( SLOW[i] > 0 || RUNF[i] > 0 ))`, now the base's test, `[[ ${SLOW[$i]} =~ ^[1-9][0-9]*$ || ${RUNF[$i]} =~ ^[1-9][0-9]*$ ]]`, so the two paths decide `slowPassed` by the same rule and nothing the site sent is evaluated arithmetically. The remote path runs only with `second_try_ok` (a claim without numeric counts, or with `SITE_SECOND_TRY=0`, is checked on the runner, where the base's own line sets `PASSED`), so this changes no outcome today; it keeps the rule in one shape if that gate moves.
- `runner_max`: the remote path's `r_runner` uses `tools/site_batch.sh`'s `runner_max`, now decimal; no change needed beyond a test.
- `lib/submitstore.ts`: our branch does not touch it; `tests/mock_site.py` logs reported rows as sent and needs no change for the bind order.

**Tests and checks.**
- `tests/test_site_batch_remote.sh`: 266 checks (262 + 4, new case 69), all pass (about 22 min). Case 69: `SITE_RUNNER_FAULTS=08` with a file at 3 runner failures goes back with `runnerFault` ("4 of 8") instead of being checked here; `SITE_SECOND_TRY=0` with `slow` 1 and `runnerFaults` 2 given: no POST, the claim is checked on the runner, both files pass and, not pushed, report `slowPassed`.
- `tests/test_site_batch.sh`: everything passes except the two "tree-less sweep" checks (git 2.43 lazy fetch). 63bac52 itself, run in a separate worktree, fails the same 2; its new cases 168-173 pass on the rebased branch.
- `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`: all checks pass. `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- `bash -n` is clean. `shellcheck -S warning`: `tools/site_batch.sh` has 9 findings, the same 9 as 63bac52; `tests/test_site_batch.sh` 2, the same as 63bac52; `tools/site_batch_remote.sh` and the remote test are clean.

## Rebase on main 3aef98a6e

Upstream main merged the infra work at caaef4e88 ("Merge main into the infra merges", 14:22Z Dec 6): #200056 the shared open-batch map, #200340 lane groups, #202381 timing logs and #202396 site-second-try at 63bac52. The base is main's head when fetched, **3aef98a6e448a3739e80f8eb93396246b91badea** (16:27Z). It contains caaef4e8831211b81cea054661b2386e7f60fc0d (1,009 first-parent commits below it) and 63bac52 (`git merge-base --is-ancestor`, on a commits-only fetch of main's history).

New branch `site-ordered-dispatch-r3` (head cb9f110c9) = main 3aef98a6e + 3 commits. The 12 commits of `site-ordered-dispatch-r2` (0e755111d) are squashed into the first two:
1. ddc9e49ce `[infra] leanfast client`: tools/leanfast.py, tests/test_leanfast_sign.py, both new on main.
2. f7fc83268 `site claims on the checking server`: the other 11 commits, with the conflicts resolved.
3. cb9f110c9 the timing log of each server verdict (new, below).

`site-ordered-dispatch-r2` and `site-ordered-dispatch` (the head of PR #209588, ff5211c65) are not touched. Patch: `site-ordered-dispatch-r3.patch` (`git diff 3aef98a6e site-ordered-dispatch-r3`). Every conflict, with both sides: CONFLICTS-main.md.

**Conflicts.** There were 4 hunks in 3 files. Both sides are kept in each.
- `tools/site_batch.sh`, before the claim. Main runs its delta sync of the site's index of main first (`ms_bounded`, bounded, then `time_left` again). Our remote block follows unchanged: capacity, `claim_n`, the remote state files, the EXIT trap with `r_exit`, and the renewal loops. Main's `rm -f renewal.stop; trap renewal_stop EXIT` is dropped because ours does the same and more. The capacity read stays the last call before the claim, so the claim's size is the server's room at that moment.
- `tools/site_batch.sh`, the claim. Our two remote renewal loops, then main's request with `main: MAIN_AT` and our size, `n: $claim_n`. With the remote path off, `claim_n` is `SITE_BATCH_MAX`, so that request is exactly main's.
- `.github/workflows/test.yml`. Main's purge and main-index steps and our remote-path step are all kept.
- `tests/mock_site.py`. One docstring with both lists. One request-log line with our `n`, `results` and `t`, and main's `main` when sent.

**No conflict.** `.github/workflows/batch-pr.yml` merged cleanly. Our `LEANFAST_*` and `SITE_REMOTE_*` variables are in the env of the "Check and land the batch" step. Main's map (`BATCH_MAP_KEEP`, cache steps), lane groups (`run-name`, input `lane`, per-lane concurrency, `SITE_LANES`, the lane start and restart steps) and `SITE_LANE_END_FILE` are elsewhere. A lane's own run uses the same step, so it gets our variables. `tools/site_lane.sh` is not in our diff. Main's change there records why the lane stopped, and exit 7 still waits `SITE_LANE_ERROR_SECONDS`.

**Timing logs on the remote path.** This was straightforward, so it is done (commit 3). Main logs `<path> (receipt <n>) times: <check times>` after each verdict on the runner (`log_times`, from the checker's stderr). `r_times` now logs `<path> (receipt <n>) times: checking server: <...>` after each verdict from the server. The text comes from the last `check times:` line in the result's `log`, since the server runs the commit's own tools/batch_check.sh. If that line is missing, it comes from `elapsed_ms`. With neither, no line is logged. The server's text is cut to printable ASCII, 300 characters. Files checked on the runner on the remote path (check mode, `LOCAL`) keep main's own line, because `log_times` is inside `run_phases`. Not confirmed: whether the deployed lts-check returns either field. If it returns neither, nothing changes.

**Tests and checks** (on r3's tree: main's tools/, tests/, lib/ and .github/ plus the patch):
- `tests/test_site_batch_remote.sh`: 271 checks (266 + 5, new case 70), all pass (about 23 min, run alongside the other tests). Case 70 covers three things. First, a `check times:` line in the result's log is logged, an `elapsed_ms` alone is logged as seconds, and a result with neither gets no line. Second, in check mode, a server accept that the runner then checks gets both lines. `tests/mock_leanfast.py` gives every result `elapsed_ms` 4321 (content `notimes`: none), and `timesline` adds a `check times:` line to the log.
- `tests/test_site_batch.sh` (main's, 364 checks): all pass except the 2 "tree-less sweep" checks (git 2.43 lazy fetch). Main 3aef98a6e alone fails the same 2.
- On r3 and on main alike, all checks pass in `tests/test_site_lane.sh` (35), `tests/test_batch_pr.sh` (122), `tests/test_check_times.sh` (21, the timing logs) and `tests/test_batch_lanes.sh`. `tests/test_batch_early.sh` passes on r3. `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- `bash -n` is clean. `shellcheck -S warning`:
  - `tools/site_batch.sh`: 10 findings, main's 11 less one ("MERGED appears unused": `tools/site_batch_remote.sh` uses it).
  - `tests/test_site_batch.sh`: 2, the same as main. `tools/site_lane.sh`: 1, the same as main.
  - `tools/site_batch_remote.sh` and the remote test: clean.
  - At the note level, site_batch.sh has the same additions over main as r2 had over 63bac52. The remote test has 2 more SC2015 notes (case 70, the file's usual `[[ ]] && ... || fail`).

## Round 10 (Codex 1-3, Antigravity 1-6, nits): site-ordered-dispatch-r4

New branch `site-ordered-dispatch-r4` = `site-ordered-dispatch-r3` (cb9f110c9) + one commit (head 97f34a175). `site-ordered-dispatch-r3`, `-r2` and `site-ordered-dispatch` (the head of PR #209588) are not touched. Patch: `site-ordered-dispatch-r4.patch` (`git diff 3aef98a6e site-ordered-dispatch-r4`).

**The rule behind findings Codex 1, Codex 3, Antigravity 1-3.** `r_runner` (a runner failure: `runnerFault`, at most `SITE_RUNNER_FAULTS`) now means the server really ran Lean on the file (or its lint or compile) and gave no verdict. Anything that never reached Lean is `r_infra` (back, no try used, uncounted, a week at most; `SITE_REMOTE_FAULT=local`: checked on the runner). One new predicate, `r_noreach`, decides it from the result, checked against the server code that prod runs (julianibarz/leanfast `lts-api-queue-r` b57fa79, `lts-api/src/main.rs`; lts-check from `lts-check-parity-r3`):

| Result | Where it comes from | Now |
|---|---|---|
| job `cancelled`, verdict null, reason `lease expired` | `expire_leases` (main.rs:664-693): queued jobs only, `job.failed` with `state: "cancelled"` | `r_infra` |
| job `cancelled`, reason `cancelled` | `cancel_one` (DELETE of a job, an event) and `cancel_jobs` from DELETE of a batch (running jobs too, **no event**, main.rs:759-768, 920-933) | `r_infra` |
| `started_at` null (GET /v1/batches/{id}) | `claim()` sets `started` when a worker takes the job; a restart re-queues with `started=NULL` (main.rs:219) | `r_infra` |
| `server: main checkout is behind oma_commit … (sync busy)` | lts-check before lint (line 203), no `checks` | `r_infra`, as `r_env_ok`'s main rules |
| `leanfast: no server answered` | lts-check exit 75 (line 647): the daemon, not Lean | `r_infra` |
| `server: cannot start the checker: …` | `run_check` spawn failure (main.rs:1211) | `r_infra` |
| `timeout: waited over N s for the … lock` | lts-check's module-build and content lock waits (lines 431, 561), before Lean | `r_infra` |
| any other `server: …` fault whose `.checks` has no `compile` | lts-check's staging, pinning, hashing faults; the gateway's own | `r_infra` |
| `server: the audit marker line did not elaborate` | line 665, after `CHECKS+=(compile)` (line 621): a crafted file can cause it | **`r_runner`** (unchanged) |
| failed job that started, verdict null; other faults after compile; timeouts in `build`, `lint`, `shortest`, the gateway's `job` | the check ran | `r_runner` (unchanged) |
| `parity: main's tools/check.sh changed …` | lts-check lines 683, 770: an accept it cannot vouch for | checked on the runner at once (below) |

**Codex 1. Status-path reconciliation keeps only done/failed jobs with a verdict.** Fixed. `r_reconcile` now reads every terminal state from `GET /v1/batches/{id}`: `done`, `failed` and `cancelled`, with a verdict or without (a job with no result gets `{verdict: null, reason: <state>}`). Each result carries the job's state and whether it started (`started_at` not null; for a server without `started_at`, `attempts` > 0), and goes through `r_verdict` like an event's. So a job a batch DELETE cancelled while running (no event; `cancelled`) and a queued job its lease cancelled (never started) are `r_infra`, while a job that started and failed with no verdict is a runner failure. Events carry `data.state` too, so a `job.failed` with `state: "cancelled"` is `r_infra` on the event path as well. A job still queued or running, or not listed, is still a lost file (`r_infra`).
*On "ran, no verdict" for a cancelled running job*: on lts-api a running job is cancelled only by a DELETE (of the job or the batch) or a `first_ok` win (`cancel_jobs` from `record_result`); a lease never cancels running jobs. None of those is the check's doing, so per the core rule a cancelled job is `r_infra` even with `started_at` set. `started_at`/`attempts` decide only between a job that never started and one that ran and failed without a verdict.
*Test:* case 17, extended: in one batch with no events for them, a lease-cancelled queued job (`started_at` null) and a running job cancelled by a batch DELETE go back with no `runnerFault` ("the checking server did not run its check (lease expired|cancelled)"), a job that ran and failed with a null verdict goes back with `runnerFault`, and a plain file lands; both are logged as read from the batch with their job state. Case 27: a cancelled job past its receipt's week is rejected ("… (waited a week)") as any infra deferral, while a job that ran with no verdict still goes back with `runnerFault`. `tests/mock_leanfast.py` now gives events `data.state` and jobs `started_at` and `attempts`, as lts-api does.

**Codex 2. At the runner-fault cap a file must be checked on the runner, never sent; reserve local time.** Fixed.
- At the start of `remote_checks`, every file whose `runnerFaults` is at least `SITE_RUNNER_FAULTS` (and at least 1) is marked to be checked on the runner (`LOCAL`) before anything is sent. It is never POSTed. In `land` mode its dependents in the claim follow it (the readiness rules), as for any file checked on the runner. The log says "N runner failures already: checked here, not sent to the checking server". `r_runner`'s own "already: checked here" branch stays as a guard (only `SITE_REMOTE_FAULT=local` or a changed cap can reach it now).
- With such a file in the claim and a run deadline, the wait for the server (`r_until`, which also cuts every request, `r_budget`) ends by the deadline less `SITE_CHECK_MAX` less 60 s (the cancels at the end of the wait). Then the runner's `time_left "$check_max"` still holds when `run_phases` reaches the file, so it is not deferred unchecked claim after claim. When the wait ends for that reason (`why=reserve`), the other files are not blamed on the server: in `check` mode they are checked on the runner (as for the end of any wait); in `land` mode they go back keeping their place (`keep_place`, no `runnerFault`, not `r_infra`).
*Test:* case 71: a file with `runnerFaults` 3 and a straggler whose verdict would come after the deadline (the slow failure: the server eats the budget, as a gateway timeout would), `SITE_DEADLINE` now + 140 s, `SITE_CHECK_MAX` 20, `land`. The capped file is never POSTed (the only POST holds the straggler), is checked on the runner and lands; the straggler goes back with no flag; the reservation is logged. With the reservation disabled the same case fails ("defer the run's deadline came before this file was checked", nothing checked here). Case 67: the three capped files (a fault, a build timeout, a cancelled job) are now checked on the runner with **no POST**.

**Codex 3 + Antigravity 2 and 3. Classification.** Fixed as in the table above (`r_noreach`, called in `r_verdict` before the timeout and fault branches).
*Tests:* case 72, in one claim:
- four files whose jobs a lease cancelled (`leaseexp`, one with `runnerFaults` 2): each goes back "the checking server did not run its check (lease expired)", no `runnerFault`, none checked on the runner; past its week, one is rejected "(waited a week)" (never a `runnerFault`);
- sync busy (`runnerFaults` 2), rc 75, "cannot start the checker", and a module-lock wait that ran out: back, `r_infra`, no `runnerFault`;
- the audit marker line that did not elaborate: back with `runnerFault` (stays `r_runner`);
- nothing else logged as a runner failure.
`slowbuild` in the mock is now a real build timeout ("building imported module(s) … over 1500 s", still a runner failure: cases 4, 19, 67), and the lock wait is its own marker (`lockwait`).

**Antigravity 1. `parity: changed` goes straight to the runner.** Fixed. A fault whose reason starts `parity: ` is checked on the runner at once, like `lint: `: no `runnerFault`, no deferral, logged ("the checking server cannot vouch for it (main's tools/check.sh changed since it was reviewed): checked here").
*Test:* case 73: a statement and a proof with `runnerFaults` 2 (`land`) are both checked on the runner and land with no flags; in `check` mode the same.

**Antigravity 4. slowPassed before the prerequisite check.** Fixed. In `r_verdict`, an accept of a file with counts sets `PASSED` (so `slowPassed`) only if `r_ctx_rej` holds at its `env_commit`: every prerequisite in its chain has the blob this claim meant (START's for one outside the claim, the claim's own for one in it) and its own path is as on START. That is exactly when the server checked what this claim meant to check, so the pass is a pass of this claim's check whatever `plan()` later does with it. Otherwise the counts stay, and the log says so.
- `plan()` refusing it with `r_ctx_same` rc 3 (a statement that reached main after START, which the server saw): that accept fails `r_ctx_rej` (rc 1), so no `slowPassed`.
- `r_ctx_same` rc 1 (A → B → A on main after the check): the server did check the meant context, so the counts clearing is right; the file is checked again at the next claim with fresh counts, which is what a pass means on the runner path too.
- `plan()` not reached (push budget, a lapsed claim, a stop): the guard applies the same way. With the context the claim meant, the file passed and goes back for a reason not its own, so `slowPassed` is sent, as the runner path does (case 68 still asserts this). I kept that: an accept of the meant context with no push is the same situation as a runner pass with no push, and the runner path sends `slowPassed` there (site-second-try's rule).
*Test:* case 74: a proof with `slow` 1 whose statement reached main after the claim began (the server saw it), accepted by the server: with pushes (`plan()` refuses it, rc 3) and with `SITE_PUSH_MAX=0` (`plan()` never reached), it goes back with **no** `slowPassed`, nothing lands, and the log names it. Case 68 (a pass of the meant context, not pushed: `slowPassed`) is unchanged. With the guard removed, case 74 fails 4 checks.

**Antigravity 5. `SITE_SECOND_TRY=0` must turn the remote path fully off.** Fixed. `REMOTE` is now off when `SITE_SECOND_TRY=0`, whatever `SITE_REMOTE_WAVES` says, before the capacity call and the renewal loops: no request at all to the server. Logged: "SITE_SECOND_TRY=0: the checking server is not used; this claim is checked here". Note: `second_try_ok` itself cannot be the gate, because its other half (the site sent numeric `slow`, `attempts` and `runnerFaults` for every file) is known only after the claim, which is sized by the capacity call. The env half is known before; that is the gate. A claim from a site without the counts still costs one capacity call, and `remote_checks` hands it to the runner (no POST), as before.
*Test:* case 75: with `SITE_SECOND_TRY=0` and `SITE_REMOTE_WAVES=1`, the mock server logs **no request** (`calls.log` empty: no capacity, no renew), the file is checked on the runner and lands. Case 69's `SITE_SECOND_TRY=0` part still passes (no POST, `slowPassed` from the runner path).

**Antigravity 6. Tests.** Added, case 76:
- a file with `runnerFaults` 3 whose check on the runner gives no verdict ("the checker printed no verdict"): never sent, reported as a **fault** (the site's `MAX_ATTEMPTS`), no `runnerFault`;
- `runnerFaults` null, and `"0"` (a string), on every file: not the second-try site's numbers, so the claim is checked on the runner ("the site gives no slow/attempts/runnerFaults counts"), no POST, the plain file lands with no flags, and the no-verdict file is not deferred with a flag (the older-site path: checked again alone, then a fault).

**Nits.**
- The stale `r_infra` comment (it listed "a fault, a cancelled or lost job, a result without a verdict") now says what `r_infra` covers under the rule above; `r_runner`'s comment, the file header's verdict table and `tools/site_batch.sh`'s `SITE_REMOTE_FAULT` comment match it.
- The log line for a claim without counts now names all three: "the site gives no slow/attempts/runnerFaults counts: this claim is checked here".
- The test header lists cases 69 and 70, and round 10 (17, 27, 71-76).

**Tests and checks** (on r4's tree):
- `tests/test_site_batch_remote.sh`: 309 checks (271 + 38), all pass (about 22 min, run alongside the other tests). Changed: case 4, 19 and 67 (the mock's `slowbuild` is a real build timeout now; the lock wait is `lockwait`); case 27 (`ranempty` for the runner path past the week; a cancelled job past the week is rejected); case 67 (3 runner failures: checked here with no POST; the lost-batch row uses 2, below the cap). New: case 17's extension, 71-76. Mutation check: with the reservation, `r_noreach` and the `r_ctx_rej` guard disabled (together), cases 71, 72 and 74 fail (16 failures), so they test the fixes.
- `tests/test_site_batch.sh` (main's): everything passes except the two "tree-less sweep" checks (git 2.43 lazy fetch), as on main 3aef98a6e and r3.
- `tests/test_site_lane.sh`, `tests/test_batch_pr.sh`, `tests/test_check_times.sh`: all checks passed. `tests/test_batch_lanes.sh`, `tests/test_batch_early.sh`: pass (exit 0). `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- `bash -n` is clean. `shellcheck -S warning`: the same findings as r3, message for message, in `tools/site_batch.sh`, `tools/site_batch_remote.sh` and `tests/test_site_batch_remote.sh` (no new findings).
- Not run: anything against the real lts-api or lts-check (no server was contacted); the classification follows their code on `lts-api-queue-r` b57fa79 and `lts-check-parity-r3`.

**Where I did not follow a finding literally.**
- Codex 1 asks to use `started_at`/`attempts` to tell "never ran" from "ran, no verdict". I do, but only for jobs that were not cancelled: on lts-api every cancelled job (lease, DELETE of a job or a batch, a `first_ok` win) is cancelled by something other than the check, so the core rule's "cancelled jobs, lease expired, batch cancel" wins and a cancelled job is `r_infra` even if it had started. A requeue after a gateway restart keeps `attempts` but clears `started` (main.rs:219), so `started_at` is the signal; `attempts` is used only when the server sends no `started_at`.
- Antigravity 5 asks to gate `REMOTE` on `second_try_ok`. That flag also needs the claimed files' counts, which exist only after the claim (sized by the capacity call). I gate on its environment half (`SITE_SECOND_TRY`), which is what makes the path "fully off"; a site without the counts still costs one capacity call, as before.
- Antigravity 4: `slowPassed` stays for a pass of the meant context when `plan()` is not reached (push budget, lapse, stop). That is the runner path's rule (site-second-try): a pass that goes back for a reason not its own clears the counts. Only a pass of a context the claim did not mean (`r_ctx_rej` fails, which is the case where `plan()` refuses with `r_ctx_same` rc 3) is no longer one.
- The core rule also moves the lock waits ("timeout: waited over …", module build lock and content lock) to `r_infra`: they never reach Lean. Before, they were runner failures. A real build timeout ("building imported module(s) … over N s") stays a runner failure.

## Round 11 (Guillaume: no PR code on rented runners; Codex 1-3, Antigravity 1-5, nits): site-ordered-dispatch-r5

New branch `site-ordered-dispatch-r5` = `site-ordered-dispatch-r4` (97f34a175) + one commit (head 189e2a98c). `site-ordered-dispatch` (the head of PR #209588), `-r4` and older are not touched. Patch: `site-ordered-dispatch-r5.patch` (`git diff 3aef98a6e site-ordered-dispatch-r5`). The audit of every place land mode still runs Lean on the runner is GUILLAUME-LANDMODE.md.

**Guillaume. The rented boxes never run a PR's or a submission's Lean: `SITE_NO_LOCAL_LEAN=1`, fail closed.**
- `batch-pr.yml` first step (`id: nolocal`, lines 71-98): on whenever `runner.environment` is not `github-hosted` (or the repo variable `SITE_NO_LOCAL_LEAN=1`). It goes to `GITHUB_ENV`. A `pr` or dry run fails with `::error`, and so does a run without full land mode (`SITE_REMOTE_WAVES=1`, `SITE_REMOTE_ACCEPT=land`, `LEANFAST_URL`, both secrets, `SITE_SECOND_TRY` not 0). The pinned formal-conjectures checkout and both Lean cache restores are skipped (`if: steps.nolocal.outputs.nolocal != '1'`).
- `tools/site_batch.sh` (lines 860-874): without the checking server in land mode, the script exits 9 having claimed nothing. With the gateway down at capacity, `SITE_REMOTE_FAULT=local` claims nothing (and is taken as `defer` in `remote_checks`). Every file that would be checked here — the runner-fault cap, check-alone, lint:/parity:/audit faults, an unlandable accept, an env mismatch, a site without counts, and their dependents — goes back with `needs_hosted` (`keep_place`, line 969: no try, no `runnerFault`, no week), with `needsLocal: true`, after `SITE_NO_LOCAL_RETRY` (3600 s). `run_phases` gives back anything still undecided, and `check_one` dies if it is reached anyway (two nets: mutation m9 removes the first and m12 both).
- The site: a claim sends `noLocal: true` (echoed by `/api/queue`). A deferral with `needsLocal` marks the row in `sub_needs_local`, and a `noLocal` claim leaves that submission out (`subReady`). A claim without `noLocal` (a hosted lane) takes it, and its next deferral without the flag clears the mark. A site that does not echo `noLocal` is logged: those files come back every hour.
- `tools/batch_pr.sh`: single-PR mode and `--queue` exit 9 (except a saved or credit-only run, which checks nothing), the loop checks no `[batch]` PR, and `check_one` dies. `site_lane.sh` turns exit 9 into `::error title=Site lane stopped::` (why=config).
*Tests:* remote case 77 (nothing reaches the checker; the server's verdicts land or are rejected as before; every local route — cap, alone, fault, audit, unpinned, non-UTF-8 — is given back with needsLocal and no flags; a dependent waits without needsLocal of its own; `FAULT=local` is taken as defer; a non-land run exits 9 with no claim; capacity down claims nothing even with `FAULT=local`; a site with no counts gives everything back; an older site without the noLocal echo is logged, and the files return an hour later); batch_pr case 18; site_lane cases 3b and 3c, and the nolocal step's script (hosted/self-hosted/variable, pr, dry run, land incomplete); submit.test.mjs "the queue: needsLocal".

**Codex 1 + Antigravity 4. The local-check reserve is spent by cancels and waves.** Fixed.
- `r_cancel_all <recover> <total>` (sbr:800) has a total budget, and each DELETE has `timeout -k 1 min(10, left)`. It is called with 15/30 at the end of `remote_checks` and 30/90 at the exit.
- With a reserve (`resv`), a wave is not started within 30 s of `r_until`. A wave that runs sets `land_until=r_until`, and `land_accepted` (sb:1690-1721) stops before a push or a push gap would cross it ("the rest lands after them").
*Test:* case 71b. The capped file needs its check here, the batch DELETEs fail slowly (`deletefail`, `deleteslow`), and a 100 s push gap is pending. The file is still checked here and lands, and the logs show both stops. Mutations m1 (no cap) and m2 (no land_until) fail it.

**Codex 2. A file owed a check alone is sent to the server.** Fixed. Before dispatch, an `alone_due` file (`SLOW > 0`, or its last attempt) is `r_local` "owed a check alone (slow X, attempt Y)" and goes through main's scheduling in `run_phases` (alone, its own turn). Under the switch it is given back. *Tests:* case 78; case 3's second try is now checked here alone (no POST); `slow` was dropped from cases 19, 31 and 38, which test other things. Mutation m3.

**Codex 3. Routing at the cap.** Fixed: `RUNF >= runner_max` alone (sbr:880), with no `RUNF > 0` guard, so `SITE_RUNNER_FAULTS=0` checks every file here (or, under the switch, gives it back), as main's cap of 0 does. *Tests:* case 79, plus case 74 (`runf 741 1`). Mutation m4.

**Antigravity 1. Forgeable times and classification.** Fixed.
- `r_times` (sbr:538) is built only from `elapsed_ms`, `lint_ms`, `build_ms` and `lean_ms`, each one used only if it is a whole number (jq type check plus `^[0-9]{1,12}$`). A `leanfast:` line in Lean's output is never read.
- `"leanfast: no server answered"` is infra only with `exit_code == 75`: lts-check copies `leanfast: ` lines from Lean's out.log, so a file can print one.
- Parity needs `.parity == "changed"`.
- `site_lane.sh`'s greps are anchored to the script's own whole lines.
*Tests:* case 70 rewritten (numeric fields, `forgetimes`, a forged line in file 705; the site_lane pattern is pulled out of the script and run on forged text); case 80 (`forgeleanfast` with exit_code 0 is a runner failure). Mutations m5b/m5c and m6.

**Antigravity 2. A bare audit fault.** "axiom audit: …" (lts-check cannot read the audit's output) is checked here (`r_local`), not a runner failure and not infra. Case 80 (`auditbare`), mutation m8.

**Antigravity 3. The remote suite in its own CI job.** `test.yml` job `site-remote` (ubuntu-latest, timeout-minutes 40, persist-credentials false): test_site_batch_remote.sh and test_leanfast_sign.py.

**Antigravity 5. Reading the shortest-rule proof timed out.** lts-check (parity-r5) still fetches that blob lazily: "timeout: reading the proof on main over N s", `timeout_phase: shortest`. That is the server's doing, so it is `r_infra` (`r_noreach`, sbr:569). Case 80 (`shortread`), mutation m7.

**Nits.** The remote header's check-mode accept (check.sh's only with parity and a pin), the second-try note, exit_code 75, the cancel budgets; `leanfast.py` `batch()` no longer claims lts-check runs batch_check.sh (it runs Lean itself); the round-11 paragraph on the switch.

**Not changed, and why.**
- A deferral without `needsLocal` clears the mark. This is on purpose: a hosted lane's deferral means "try again anywhere".
- Files that become LOCAL during the wait (lint, parity, unlandable) still get no reserve: the reserve is sized before dispatch, from what is known then. Under the switch they are given back, so no Lean runs.
- lts-check's `leanfast:` reason is still forgeable on the server: it is fixed client-side by `exit_code`. A file that makes Lean exit 75 itself is bounded by `r_infra`'s week.

**Results.**
- `test_site_batch_remote.sh`: all checks passed (27m41s).
- `test_site_batch.sh`: only the 2 known tree-less sweep failures. A first run also hit "kept map: the head of #89 does not sort last", a random setup check that did not recur.
- `test_batch_pr`, `test_site_lane`, `test_check_times`, `test_batch_lanes`, `test_batch_early`, `test_leanfast_sign.py`: all pass.
- submit + prereqhold: 125/125.
- `bash -n`: clean; shellcheck -S warning: the same 17 findings as r4, none new.
- Mutations: m1-m12 and the two TS mutations (no `noLocal` clause; no DELETE) are each caught.

## OMA_NO_LOCAL_CHECKS (Metavert and Guillaume, approved by Julian): site-ordered-dispatch-r6

New branch `site-ordered-dispatch-r6` = `site-ordered-dispatch-r5` (189e2a98c) + one commit (head 17183356a). `site-ordered-dispatch` (the head of PR #209588), `-r5` and older are not touched. Patch: `site-ordered-dispatch-r6.patch` (`git diff 3aef98a6e site-ordered-dispatch-r6`).

**1. The hard switch, `OMA_NO_LOCAL_CHECKS=1`, from the runner's own environment.** Done as asked.
- Read from the process environment only (`${OMA_NO_LOCAL_CHECKS:-0}`; anything but 0 or unset is on, as `SITE_NO_LOCAL_LEAN`). The runner's `.env` or service environment gives it to every step; no repository variable feeds it.
- `tools/site_batch.sh` (before the remote set-up): it sets `SITE_NO_LOCAL_LEAN=1`, `SITE_REMOTE_ACCEPT=land` and `SITE_REMOTE_FAULT=defer`, and logs it. Without the checking server (`SITE_REMOTE_WAVES` not 1, a `LEANFAST_*` missing, `SITE_SECOND_TRY=0`) it exits 9 before claiming, with "SITE_NO_LOCAL_LEAN=1 (OMA_NO_LOCAL_CHECKS=1, this runner's own switch: …) needs the checking server" (`site_lane.sh` and `batch_pr.sh` already turn exit 9 into an error annotation). The server down at capacity: nothing claimed.
- Every "checked here" route goes back unchecked through r5's `needs_hosted` (needsLocal, `keep_place`: no try, no runnerFault, no week): a shorter proof replacing one on main ("it replaces a file on main"), an accept without parity or without `env_pinned`, a lint fault, a non-UTF-8 file, the runner-fault cap, a check alone owed; a file whose prerequisite goes back waits with it (no needsLocal of its own, as r5). `SITE_REMOTE_FAULT=local` cannot happen: it is forced to defer (r5's own net in `remote_checks` stays).
- `run_phases`: its first lines under the switch log "the checks here do not start", give back whatever is left and return. **Not an exit nonzero, on purpose:** an exit there would send no report, so the claim's files would sit until the lease lapses and count toward quarantine (`LAPSES_*`), neither checked nor given back. `check_one` still dies if it is ever reached.
- `tools/check.sh` and `tools/batch_check.sh`: a 3-line guard right after `set -uo pipefail`, before anything else (no lint, no Lean, no work directory, no times line): "OMA_NO_LOCAL_CHECKS=1: tools/<x> refuses to start: no Lean check on this runner", exit 9. `batch_check.sh` refuses in every mode; batch-pr jobs only use `commit`, and batch-check.yml stays hosted.
- `tools/batch_pr.sh`: the switch implies `SITE_NO_LOCAL_LEAN=1` (r5's refusals: a PR run and `--queue` exit 9, the loop checks no batch), and the message says which switch.
- `batch-pr.yml`'s nolocal step reads it from the environment: on whatever the runner's kind; land forced there too (so a variable still at `check` is no error); the server itself still required.
- **Unified with `SITE_NO_LOCAL_LEAN`, kept both extras.** The repository variable `SITE_NO_LOCAL_LEAN=1` stays (it lets a maintainer try the rule on a hosted runner) and so does the `runner.environment` detection (defense in depth: a rented box whose `.env` lacks the switch still runs no Lean). Both can only turn the rule on. `OMA_NO_LOCAL_CHECKS` works alone (case 81 runs with `SITE_NO_LOCAL_LEAN` unset and with it at 0). The `needsLocal`/`noLocal` plumbing is unchanged.
- **Nothing can override it.** No workflow sets it; a test (site_lane) parses every workflow and fails on an `env:` key `OMA_NO_LOCAL_CHECKS` at any level, an `env:` given as an expression, a `GITHUB_ENV` write naming it, `unset`/`export`/`declare`/`local`/an assignment of it, or `env -u`/`env -i`; it also scans the site tools.
*Tests:* remote case 81; batch_pr 18b; check_times (check.sh, batch_check.sh in 8 modes, `1` and `yes`; `0` checks); site_lane (the nolocal step). Mutations: the switch not read (27 failures), land not forced (exit 9), not implying `SITE_NO_LOCAL_LEAN`, `run_phases` not stopped, each tool guard removed or exiting 0, batch_pr's line removed, the nolocal step not reading it or not forcing land, an `env:`/`GITHUB_ENV`/`unset` override added: each caught. Only "`SITE_REMOTE_FAULT=defer` not forced" survives, as expected: r5's two nets (capacity: `! NOLOCAL`; `remote_checks`: local taken as defer) give the same behaviour.

**2. `runs-on`.** `batch-pr.yml`: `${{ inputs.lane && vars.RENTED_RUNNER_LABEL && fromJSON(format('["self-hosted",{0}]', toJSON(vars.RENTED_RUNNER_LABEL))) || 'ubuntu-latest' }}`: a site lane's run only; the loop's shards and a maintainer's runs stay hosted. The merger is `backlog.yml` (`merger_loop.sh`): the same without `inputs.lane`. `toJSON` quotes the label. **Unset variable: everything on `ubuntu-latest`, as before.** The loop's hosted shards claim from the site every pass without `noLocal`, so they drain the `needsLocal` files once both lanes are rented. The merger has no concurrency group (the next waits on standby), so the pool needs two slots for it. *Test:* both expressions evaluated (no variable, a lane, no lane, the merger, a label with a quote).

**3. The guard step.** First step of `batch` and `merge`, `if: runner.environment != 'github-hosted'`: on a GitHub-hosted runner it is skipped, so hosted runs (and forks' hosted runs) are exactly as before; an unknown runner kind runs it. Exits 1 with `::error title=Rented runner::` unless the event is `schedule`, `workflow_dispatch` or `push`, **the ref is `refs/heads/main` for all three** (one step beyond the ask: a dispatch from another branch runs that branch's YAML; the lanes are dispatched with `--ref main` and schedules run on main, so nothing legitimate is refused), and `github.repository == 'lefttosolve2/open-math-agents'`. Always-on would also be harmless for this repository's own runs, but would fail every fork's scheduled run and change hosted behaviour, which item 4 rules out. It is no boundary by itself: a pull request's copy of the workflow can drop the step, so the runner group must still be restricted to these workflows on `refs/heads/main` (GUILLAUME-LANDMODE.md 3). *Tests:* the step's script with the 3 allowed events and 10 refused cases; `backlog.yml`'s step is the same as `batch-pr.yml`'s. No actionlint here; both files load with python yaml.

**4. Inert by default.** With no `OMA_NO_LOCAL_CHECKS` and no `RENTED_RUNNER_LABEL`: every job on `ubuntu-latest`, the guard skipped, the nolocal step as r5, the scripts as r5 (the full suites below pass unchanged).

**For Julian / Guillaume.**
- **`tools/check.sh` changes** (the guard), so its blob changes: git blob d77219bf2744b3c1c48c5e6bed01a3cce7d8eee1, sha256 2f2944786de515995e44c009bdc2e6d93ac2ff35aeb217ed55151bfdedde7b04 (main's is 6098833f6…, sha256 cb82443b…). lts-check's `/srv/lts/parity_checksh` must list the new one before r6 merges, or every server result reads `parity: changed`, and under the switch every file goes back to the hosted shards.
- The guard step is not a security boundary (above): the runner group restriction and approval for outside contributors' workflows are what keep PR code off the boxes.
- The server's own environment must never have `OMA_NO_LOCAL_CHECKS` set: lts-check runs check.sh's rules there.

**Results.**
- `test_site_batch_remote.sh`: all checks passed (28m07s), case 81 included.
- `test_site_batch.sh`: only the 2 known tree-less sweep failures.
- `test_batch_pr`, `test_site_lane`, `test_check_times`, `test_batch_lanes`, `test_batch_early`, `test_leanfast_sign.py`: all pass. Also run: batch_discovery, census, prepare, prepare_partial, deadline, pick, merger_resync, backlog_checkout pass; merge_heads, heads, recovery, merger_workers, test_check.py, test_check_staging.py fail identically on r5 in this sparse checkout (no data/, no lake).
- submit + prereqhold: 125/125 (no TS change); mainindex 17/17.
- `bash -n`: clean. shellcheck `-S warning`: per-file counts unchanged from r5 (no new finding); at info level, only SC2015/SC2016 notes in the tests, as already used there.

## Round 12 (Codex 1-2, 4-5; Antigravity 3, 6-9; nits): site-ordered-dispatch-r7

New branch `site-ordered-dispatch-r7` = `site-ordered-dispatch-r6` (17183356a) + one commit (head 59f617336). `site-ordered-dispatch` (the head of PR #209588), `-r6` and older are not touched. Patch: `site-ordered-dispatch-r7.patch` (`git diff 3aef98a6e site-ordered-dispatch-r7`). Both reviewers: no path runs Lean on a rented runner, no file is lost.

**Codex 1. Wave landing work ate the local-check reserve.** Fixed by bounding every step of a wave by `land_until` (the r5 rule that no wave starts within 30 s of `r_until` stays). In `land_accepted` (sb, after `land_until=0`): `lu_cap`/`lu_over`/`lu_sleep`; the fetch of main (`lu_fetch`, 120 s at most, cut there); the review flags' read (`lu_flags`: the lazy blob read of the review files, cached per commit by `flags_of`, made in the background and cut there, so `plan()` reads them locally); the site's renewal and the wave's report (`queue_api` cuts each call and pause at `land_until`, and makes none once it has passed; the renewal loops, forked before it is ever set, are not affected); the push (`timeout min(150, left)`) and its `ls-remote`; the probe's two pushes; every pause (race, transient, flags, fetch failure). A step cut there stops the wave ("wave: <step>: the time left is kept for the checks here: the rest lands after them"): the files not pushed stay accepted, untouched. A push cut there is not a refusal (nothing counted, no split, no outage called): it is remembered (`TRIED_C`) and found on main by the landing after the checks if it landed. With `land_until` 0 (every wave without a reserve, and the last landing) the steps are as before. *Test:* case 71c: a wave starts at once, its push hangs 130 s in a pre-receive hook, `r_until` is 70 s in; the push is cut there, the capped file is checked here and both land after it, in under 120 s. Before the fix the push ran to 133 s and the capped file went back "the run's deadline came before this file was checked". Mutation (push not cut) caught. Not slowed in a test: the fetch, the flags' read and the site's calls (the mock site answers one request at a time, so a slow renewal would block the rest of the run's calls too).

**Codex 2. Hosted shards stopped at the capacity gate.** Fixed. On a runner with Lean (no `SITE_NO_LOCAL_LEAN`), the server unreachable or at room 0 no longer means "nothing claimed": the claim asks for `needsLocalOnly: true`, `n` = `SITE_NEEDS_LOCAL_MAX` (10, and never more than `SITE_BATCH_MAX`), with the remote path off for that claim (`REMOTE=0`), so its files go through main's flow on the runner (a check alone first, its proof after). `SITE_REMOTE_FAULT=local` with the server unreachable still checks a whole ordinary claim here, as before; under `SITE_NO_LOCAL_LEAN` nothing is claimed, as before.
- Site: `store.claim(..., { needsLocalOnly })` (lib/submitstore.ts): the same submission test as `noLocal`, inverted: only submissions with a queued or claimed file in `sub_needs_local`, whole, through the same ordering, shares, starvation guard and filing-order rules. `/api/queue` takes `needsLocalOnly: true`, echoes it, and refuses it together with `noLocal` (400). An older site that does not echo it served an ordinary claim: logged, and that claim (at most 10 files) is checked here, as main would.
- Bounded and fair: at most 10 files a claim, only while the server is down or full, oldest marked submission first; the rest of the queue waits for the server as before.
*Tests:* case 82 (server down and room 0: a `needsLocalOnly` claim of n 4 with a check alone and its proof, both checked here and landed, no POST, the ordinary claim's file never served; an older site; `SITE_NO_LOCAL_LEAN` with room 0 claims nothing); case 2 now asserts no ordinary claim at room 0; submit.test.mjs "the queue: needsLocalOnly" (nothing marked: nothing; before the retry time: nothing; then the marked submission whole, never the unmarked one; landed: no longer taken). Mutations: the client claim (exit 0 as before) and the store clause, each caught.

**Antigravity 3. needs_hosted waited an hour even when the site routes the files.** Fixed. When the claim's answer echoes `noLocal`, `needs_hosted` uses `SITE_NO_LOCAL_ROUTED_RETRY` (300 s); without the echo (an older site, which would give the file to the next rented claim again) `SITE_NO_LOCAL_RETRY` (3600 s) as before. And the mark is kept: `results()` reports `needsLocal` on a deferral when `needs_lean` holds, on any runner: `NEEDLOC` (given back by `needs_hosted`; a file to be checked here for a reason of its own, `own_local`, left unchecked by the run's deadline or a stopped landing), or `next_local`: at its next claim the file is owed a check alone (slow counted now or before, or its last attempt, which a deferral does not spend) or is at the runner-fault cap (counted now or before), so the server never gets it; a pass in this run (slowPassed) clears the counts, not the attempts. So a hosted lane's alone extras ("waits for a batch where it can be checked alone"), a first Lean timeout (here or on the server), a runner failure that reaches the cap, and the reserve running out (the deadline) all keep the mark; a deferral of a file that was checked and has no such reason clears it.
*Tests:* case 83 (alone extras: needsLocal 1, the claim's checked one lands; a first server timeout: slow, needsLocal 1; a lint fault the deadline left unchecked: needsLocal 1; an accepted file: 0); case 77 asserts retryAt ≈ 300 s; case 84 (`SITE_NO_LOCAL_ROUTED_RETRY=0090`: ≈ 90 s; no echo: `SITE_NO_LOCAL_RETRY`). Mutations: `next_local` dropped, the deadline's mark dropped, the routed retry dropped: each caught.
*Beyond the letter:* "clear it only when the file was really checked or the reason went away". A file checked here whose check ran over its time (first timeout) or gave no verdict for the third time was really checked, but its next check must be on a runner (alone, or at the cap), so the mark is kept: a rented runner would only give it back again. Tell me if you want the strict reading.

**Codex 4. stop=closed lost needsLocal.** Fixed: in `remote_checks`' last loop, a LOCAL file put back because the landing stopped keeps `NEEDLOC` when its reason is its own (`own_local`: not only its prerequisite's). *Test:* case 83 (a pre-receive hook refusing with GH006: the lint-fault file "the claim's landing stopped before it was checked", needsLocal 1; the accepted file "main refuses every push", needsLocal 0). Mutation caught.

**Codex 5. Leading zeros.** `SITE_NO_LOCAL_RETRY` is read as decimal (`10#`). Audit of every numeric environment variable in tools/site_batch.sh, tools/site_batch_remote.sh, tools/batch_pr.sh and tools/site_lane.sh that passes a digits-only regex and then reaches bash arithmetic:
- Fixed (`10#` after the regex): `SITE_DEADLINE` (3 places: the claim, `--main-sync`, the main-sync fetch), `SITE_CHECK_MAX`, `SITE_MAIN_SYNC_SECONDS`, `SITE_MAIN_SYNC_FULL_SECONDS`, `SITE_MAIN_SYNC_FULL_MIN`, `SITE_PURGE_SECONDS`, `SITE_MISSING_HOLD_HOURS` (site_batch.sh), `BATCH_PASS_SECONDS` (batch_pr.sh); new ones parsed the same way: `SITE_NO_LOCAL_ROUTED_RETRY`, `SITE_NEEDS_LOCAL_MAX`.
- Already decimal: everything through `r_num` (`SITE_REMOTE_*`, `BATCH_WAVE_SECONDS`), `SITE_RENEW_SECONDS`, `SITE_ORDER_RETRY_SECONDS`, `SITE_RUNNER_FAULTS`, `SITE_SECOND_TRY_SECONDS`, `SITE_BATCH_MAX` (compared with `10#`; `jq --argjson` takes 0100), site_lane.sh's `num()`; and regexes that refuse a leading zero (`SITE_MAX_ATTEMPTS`, `SITE_PURGE_ROUNDS`, `SITE_MAIN_SYNC_FETCH_SECONDS`).
- Not changed: main's variables that are not validated at all (`BATCH_LOOP_SECONDS`/`_MINUTES`, `SITE_DEADLINE_AFTER_LOOP`, `SITE_CLAIMS_PER_PASS`, `SITE_PUSH_MAX`, `SITE_TRANSIENT_TRIES`, `SITE_PROBES`, `ORDER_MARGIN`, `BATCH_MAP_*`, ...): a different, older class (any non-number breaks them too), set only by our workflows, none with a leading zero; out of this PR's scope.
*Test:* case 84 (`SITE_NO_LOCAL_RETRY=0800`: retryAt ≈ 800 s and the report sent; `SITE_CHECK_MAX=0900` with a deadline: claimed and handled). Mutations: either `10#` removed, caught.

**Antigravity 6. The sandbox step under nolocal.** `batch-pr.yml`'s "Sandbox (bubblewrap) and work directory" is split: "Work directory" (always: the job-start stamp; with nolocal 1 only `mkdir -p /mnt/oma "$BC"`, no sudo, failing with an error annotation if /mnt/oma is not writable; else `sudo mkdir`/`chown` as before) and "Sandbox (bubblewrap)" (`if: steps.nolocal.outputs.nolocal != '1'`: apt, the AppArmor sysctl, the bwrap self-test). *Tests:* site_lane (the `if`; no apt/sysctl/bwrap in the work directory step; its script run with nolocal 1, a stub sudo never called, and 0). Mutations (no `if`; no nolocal branch) caught.

**Antigravity 7. No counts under NOLOCAL exited 6.** `remote_checks` sets `r_backoff=1` before giving the claim back, so the run exits 7. *Test:* case 77 now wants exit 7. Mutation caught.

**Antigravity 8. The override scanner.** Rewritten (site_lane): every `run` of every workflow (and composite action) is scanned per step, comments left out but strings kept: a step that names `GITHUB_ENV` and either `OMA_NO_LOCAL_CHECKS` or `SITE_NO_LOCAL_LEAN` anywhere is an override (an echo, printf, a heredoc, a group, a variable holding the file's name), except the nolocal step of batch-pr.yml, whose only `GITHUB_ENV` line must be exactly its own write of `SITE_NO_LOCAL_LEAN`. An `env:` key naming either switch, at any level, is an override (a step's env would beat `GITHUB_ENV`), as is an `env:` given as an expression. The old line rules (unset/export/declare/local/assignment, `env -u`/`-i`) stay, on the string-stripped code. The tools scan also fails a tool that names both `GITHUB_ENV` and the switch. The scanner checks itself first on 15 overrides it must catch (the reported `echo "OMA_NO_LOCAL_CHECKS=0" >> "$GITHUB_ENV"` included) and on the nolocal step it must let through (and catches that step's write in any other workflow). Mutations (that echo added to a step; an `env:` key `SITE_NO_LOCAL_LEAN`) caught.

**Antigravity 9. `$VAR != 1`.** The nolocal step reads the repository variable as the switches: `[[ ${VAR:-0} == 0 ]] || var=1`, so anything but empty or 0 (`true`, `yes`, `2`) turns the rule on. *Test:* site_lane (1, true, yes, 2, on: on; 0: off). Mutation caught.

**Nits.** `${LOCALWHY[$ri]:-}` (sbr, the NOLOCAL give-back loop; defensive: `r_local` always sets it, so no test reaches it). test.yml's `site-remote` comment says about 31 minutes, and its timeout is 50 (the suite now takes 30m16s here).

**Verified against prod** (for the PR body; reported from the prod check of r6, nothing contacted from here): on prod (lts-check parity r6), a merged proof resent at its own path is rejected "already proved" (the shortest rule); a new real proof (mo-513971) came back accepted with parity reviewed, `env_pinned: true` and `axioms`, and r6's land-mode decision found it landable; under `OMA_NO_LOCAL_CHECKS=1` nothing went to "checked here". r7 does not change the client or that decision.

**Results.**
- `test_site_batch_remote.sh`: all checks passed (30m16s).
- `test_site_batch.sh`: only the 2 known tree-less sweep failures.
- `test_batch_pr`, `test_site_lane`, `test_check_times`, `test_batch_lanes`, `test_batch_early`, `test_leanfast_sign.py`: all pass.
- submit + prereqhold: 126/126; mainindex 17/17. (No `tsc` here: the sparse worktree has no node_modules.)
- `bash -n`: clean. shellcheck `-S warning`: per-file counts as r6 (no new finding); at info level only SC2004/SC2015/SC2016 notes, as already used.
- Mutations: the 9 shell mutations of the round-12 fixes (run on the round-11 and round-12 cases), 5 workflow/scanner mutations and the TS store mutation are each caught; the unmutated control passes.

## Rebase on main fb73c46ba

Upstream main moved on after r7's base 3aef98a6e: 5,856 commits, almost all proofs, and among them **#217929** ("[infra] batch-pr: a batch's checks end before the run's limit; checks again alone get 30 minutes per batch"), merged at 23:47:58Z Dec 6 as **31f272b03df59875646f8eb1fcddcfc2e5a2ab4a**. The base is main's head when fetched, **fb73c46ba49cd6b6946e64340da52034e78b7d34** (`git ls-remote`, 00:45Z Dec 7). It contains 31f272b03 and 3aef98a6e (`git merge-base --is-ancestor`, on a commits-only fetch of main's history, `--filter=tree:0 --depth=500`).

New branch `site-ordered-dispatch-r8` (head 886a9229f) = main fb73c46ba + r7's 7 commits rebased one by one (not squashed) + one test commit. `site-ordered-dispatch` (the head of PR #209588), `-r7` and older are not touched. Patch: `site-ordered-dispatch-r8.patch` (`git diff fb73c46ba site-ordered-dispatch-r8`). Rebase-only diff: `pr/r7-r8.range-diff` (`git range-diff 3aef98a6e..r7 fb73c46ba..r8`): commits 1, 3 and 4 are identical; 2, 5, 6 and 7 differ only by main's context and the resolutions below. Every conflict, with both sides: CONFLICTS-main2.md.

**What main changed in the files we touch.** `tools/batch_pr.sh` (#217929's deadline and alone budget; earlier, the sweeps after the main-index load and a `check tail:` log line), `tests/test_batch_pr.sh` (#217929's cases), `tools/batch_check.sh` (GNU time inside the sandbox, `check_tail`), `tests/test_check_times.sh`, `tools/site_batch.sh` (`MS_MAX_CALLS`; main observed again before the purge), `.github/workflows/batch-pr.yml` (the open-batch map saved by shard 0 and the site lanes; `SITE_CLAIMS_PER_PASS=1` for the loop's shards), `backlog.yml` (`PHYSICS_PROPOSALS` dropped), `test.yml` (the purge test run beside the sweep). Not changed by main: `tools/check.sh`, `tools/site_lane.sh`, `lib/submitstore.ts`, `lib/submitcore.ts`, `app/api/queue/route.ts`.

**Conflicts.** 3 conflict hunks in 3 files. Both sides are kept in each.
- `tools/batch_pr.sh`, the header (round 11's commit). Main's line naming `BATCH_PR_DEADLINE` and `BATCH_ALONE_SECONDS`, then our four lines on `SITE_NO_LOCAL_LEAN`. Comments only.
- `tests/test_check_times.sh`, the header (the OMA_NO_LOCAL_CHECKS commit). Main's new header, plus our sentence "Under OMA_NO_LOCAL_CHECKS=1 both refuse to start". Comments only.
- `tools/site_batch.sh`, two hunks (round 12's commit). In `main_sync`, main's new local `m` and our `10#` on `SITE_MAIN_SYNC_FULL_MIN`. In `--main-sync`, main's re-observation block before the purge, then our decimal `SITE_PURGE_SECONDS`. Main's two new variables there (`SITE_PURGE_REOBSERVE`, `SITE_PURGE_RESYNC_SECONDS`) are read as decimal too (`10#`), by round 12's rule for digits-only variables. Without a leading zero they behave exactly as on main.

**New Lean paths on main, and the switch.** #217929 adds no new way to run Lean. Its first checks and its checks again alone both go through `check_one`. Under `SITE_NO_LOCAL_LEAN=1` or `OMA_NO_LOCAL_CHECKS=1`, a batch run exits 9 before anything is read, and the loop starts no batch, so it never passes `BATCH_PR_DEADLINE`. `check_one` dies if it is reached anyway. Main's `tools/batch_check.sh` changes are inside `sandbox()`, behind our refusal at the top of the script (exit 9 in every mode). Main's merger changes (verdict pinning in tools/merger_loop.sh, merger_turn.py, verdict_one.sh, batch_verdicts.sh) only read verdicts. The workflow changes (map steps, `SITE_CLAIMS_PER_PASS=1`) run no Lean. So no new guard was needed. A test now pins this down for #217929: `tests/test_batch_pr.sh` 18c runs one batch as the loop starts it (`BATCH_DEFER=1`, `BATCH_PR_DEADLINE`, `BATCH_ALONE_SECONDS=1800`, a fault to retry alone), under each switch: exit 9, the checker never called, nothing commented or landed. Mutation (the refusal removed): 18c fails. Control: passes.

**tools/check.sh.** Main did not change it (fb73c46ba's is 3aef98a6e's: git blob 6098833f653126b3398d5827a352e3c171291b22, sha256 cb82443b9a20dfebfecd6531b60c9875d8f7c4771c48aca58f7329604c2f1cad). r8's is r7's: git blob d77219bf2744b3c1c48c5e6bed01a3cce7d8eee1, sha256 2f2944786de515995e44c009bdc2e6d93ac2ff35aeb217ed55151bfdedde7b04. lts-check's `/srv/lts/parity_checksh` needs that one hash, as before.

**Tests and checks** (on r8's tree):
- `tests/test_site_batch_remote.sh` (381 checks): all pass (about 30 min).
- `tests/test_site_batch.sh` (364 checks): all pass except the 2 known "tree-less sweep" checks (git 2.43 lazy fetch). Main fb73c46ba fails the same 2 here.
- All checks pass in: `tests/test_batch_pr.sh` (161 checks: main's #217929 cases and our 18c included), `tests/test_site_lane.sh` (58), `tests/test_check_times.sh` (34), `tests/test_batch_lanes.sh` and `tests/test_batch_early.sh`. `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- Main's tests for the files we touch pass on r8: `tests/test_main_sync.sh`, `tests/test_site_purge.sh`, `tests/test_merger_order.sh`.
- TypeScript: submit 102/102, prereqhold 24/24, mainindex 17/17. There is no `tsc` run, because the sparse worktree has no node_modules. The node tests do not need it.
- `bash -n`: clean. `shellcheck -S warning`: the same per-file counts as main on every shell file we touch. Our two new files are clean. At note level, the increase over main is exactly r7's increase over 3aef98a6e, file by file. The rebase adds no finding.

## Round 13 (Codex 1-3 blocking, 4-5 non-blocking): site-ordered-dispatch-r9

New branch `site-ordered-dispatch-r9` = `site-ordered-dispatch-r8` (886a9229f) + one commit (head 166ec5fd5). Base still upstream main fb73c46ba. `site-ordered-dispatch` (the head of PR #209588), `-r8` and older are not touched. Patch: `site-ordered-dispatch-r9.patch` (`git diff fb73c46ba site-ordered-dispatch-r9`). Codex: no Lean on rented runners, no wrong verdicts; the three blockers are liveness and reserve bugs. Small, targeted fixes; `tools/check.sh` is unchanged (lts-check's parity hash is still d77219bf2…, sha256 2f294478…).

**Codex 1. A slow review-file read could push a wave past the deadline.** Fixed in two layers.
- `lu_flags` (tools/site_batch.sh) now returns whether the flags at that commit are cached: 0 once `$BC/flags.<commit>` exists (checked first, so a cached commit costs nothing); 1 when the bounded read (60 s at most, and never past `land_until`) was cut or failed. Under `land_until`, `land_accepted` reaches `plan()` only on 0; on 1 the wave stops ("wave: the review flags not read in time: the time left is kept for the checks here: the rest lands after them"), so the files stay accepted, untouched, and land after the checks here, as for every other cut step.
- `flags_of` (tools/batch_lib.sh) has a cache-only mode, `FLAGS_CACHE_ONLY=1`: no blob read, a missing cache entry is "unknown". `land_accepted` calls `plan()` with `FLAGS_CACHE_ONLY=$(( land_until > 0 ))` as a prefix assignment, so it holds for that `plan()` call only. In a wave `plan()` therefore never starts an unbounded read. If it ever lacked the cache, it would take the existing `FLAGS_UNKNOWN` route (a bounded pause, then again). With `land_until` 0 (every wave without a reserve, and the last landing), behaviour is as before. `tools/batch_pr.sh` never sets it.
- `queue_api`: after the token is fetched, the call's budget is recomputed from `land_until` (at most 60 s, as before; none left: no call, same message as the top of the loop). Before, a token that took most of the time left still let curl run up to the original budget.
*Test:* remote case 85: `content/open_review.json` on main, a proof the server accepts (wave at once) and a statement at the runner-fault cap. A git wrapper makes every read of the review file's blob take 100 s until the check on the runner starts (that check clears it). The wave's bounded read is cut, the wave stops, the capped file is checked, and both land, in under 120 s, with exactly one slow read. On r8's code (both layers reverted) the same case takes 167 s: two slow reads, the capped file back with "the run's deadline came before this file was checked", the proof with "the run's deadline came before this file was pushed". Mutations: the `lu_flags` gate removed: caught (the cache-only layer still stops `plan()`'s read, so the wave loops on `FLAGS_UNKNOWN` until `land_until`, but the stop is not logged). Cache-only removed alone: survives, as expected, because the gate keeps `plan()` from running without the cache. Not tested: the `queue_api` recompute (the tests' token comes from `SITE_OIDC` at once; the mock site answers one request at a time, see round 12).

**Codex 2. Other local checks spent the reserve before the capped or check-alone file.** Fixed in `run_phases` (tools/site_batch.sh). Before the phases, the files that must be checked here are collected in `FIRST`, with their prerequisite chain in this claim (not yet decided): those owed a check alone (`alone_due`) and those at the runner-fault cap (`RUNF >= SITE_RUNNER_FAULTS`). These are exactly the files the reserve (`resv`, site_batch_remote.sh) is kept for. When `FIRST` is non-empty and other files are left, the phases run twice. The first pass (statements, reductions, proofs) covers only `FIRST`, and the second covers the rest, as before ("first the N files that must be checked here and their prerequisites, then the rest"). With no such file, or no other file, there is one pass, as before. The second pass checks the rest on the tip that already holds the first pass's accepted files. The landing (`plan`) works from main and `START`, not from that tip, so nothing changes there. The one-check-alone-per-claim rule (`alone_turn`) is unchanged: the other files owed one go back in the first pass, as before. Applies on any runner: the hosted fallback (no remote path) orders its capped and alone files first too. *Test:* remote case 86: a statement whose lint failed on the server (checked on the runner, 80 s) and a proof at the cap, deadline 100 s away. The proof is checked first and both land. On r8's order the statement ran first and the proof went back with "the run's deadline came before this file was checked". Mutations: the first pass off, and the cap left out of `FIRST`: each caught.

**Codex 3. The hosted fallback could drop `needsLocal`.** Fixed on both sides.
- Site (lib/submitstore.ts, `claim`): each claimed file carries its stored mark. `held()` left-joins `sub_needs_local`, and `toQueueFile` adds `needsLocal: true` when the file is marked. The field is omitted otherwise (QueueFile type in lib/submitcore.ts). Nothing else in the claim changes. The report side is as before (a deferral with `needsLocal` marks; any other deferral clears).
- Runner (tools/site_batch.sh): the claim's `needsLocal` is read per file (`NLIN`). `needs_lean` keeps the mark on a deferral when the file came marked and was **not checked** in this run (`CHECKED`: a verdict read from a check here in `run_phases`, or the server's accept or rejection in `r_verdict`), in addition to r7's rules (`NEEDLOC`, `next_local`). So the fallback (`needsLocalOnly`, `REMOTE=0`, `LOCAL` never filled in) keeps it on every unchecked deferral: the deadline, the filing order, a check alone it cannot make now, the map not built. A file checked here that goes back for another reason (a runner failure below the cap, main moved) has it cleared, unless r7's rules still hold (a check alone owed, the cap). That is "unless the file was actually checked, or its reason went away".
- The second path: `second_try_ok=0` is now set before the claim is read, so a `report` made before line ~1450 (the filing-order map not built: exit 4) runs `next_local` with it set, not unbound under `set -u` (which killed the `$(needs_lean …)` subshell and dropped the mark).
*Tests:* remote case 87: (a) the server down (`needsLocalOnly` fallback), the open batches cannot be listed: exit 4, the marked file with zero counts reported `needsLocal: true`, the unmarked one without it, nothing checked, no "unbound variable". (b) The fallback checks a marked file that gives no verdict (a runner failure, below the cap): `runnerFault`, `needsLocal` cleared. The other marked file lands. Case 83's GH006 run now gives the accepted file a stored mark: an accept by the server counts as a check, so its deferral ("main refuses every push") clears it. submit.test.mjs: the claim's answer carries `needsLocal: true` only for the marked file, also in a `needsLocalOnly` claim, and no longer once the mark is cleared. Mutations: `NLIN` not used in `needs_lean`; the early `second_try_ok=0` removed (unbound variable, mark lost); `CHECKED` not set after a check here; `CHECKED` not set on the server's accept; the store's mapping removed (2 TS failures): each caught.

**4. `SITE_NEEDS_LOCAL_MAX` (non-blocking): documented, not split.** The cap is the claim's `n`, as `SITE_BATCH_MAX` is. The site claims whole submissions only (a proof travels with its statement; two jobs never split one) and always takes the first one, so a single marked submission with more files than the cap is claimed alone and whole: up to the door's 200 files, as an ordinary `SITE_BATCH_MAX` claim already may be. After the first, no submission that would pass the cap is taken. A per-file split would put part of a submission on this runner and the rest elsewhere, which breaks that rule (and `defer_dependents` would send most of it back anyway). So the cap counts files but is a soft bound for the first submission. The comment in tools/site_batch.sh says so. A large submission's unchecked files still go back with their place and their mark when the deadline comes (Codex 3), so the bound costs time, not files.

**5. Test 18c's "retry alone" fixture (non-blocking).** The checker for 18c is now `check-nl-fault.sh`: it logs every call and faults on the first check of `FAULT_ONCE` (proofs/s2.lean). A new control run with both switches off shows the fixture works: the first check faults, the run checks it again alone ("proofs/s2.lean: again, alone"), and it is accepted. Under each switch: exit 9, no call, no `fault-once` marker, nothing commented or landed. Mutation (both refusals in batch_pr.sh removed, the early one and `check_one`'s): 18c fails (the checker runs).

**Results** (on r9's tree):
- `tests/test_site_batch_remote.sh` (393 checks, 12 new): all pass (33m07s).
- `tests/test_site_batch.sh` (364): all pass except the 2 known "tree-less sweep" checks.
- All pass: `tests/test_batch_pr.sh` (162: 18c's control added), `tests/test_site_lane.sh` (58), `tests/test_check_times.sh` (34), `tests/test_batch_lanes.sh`, `tests/test_batch_early.sh`. `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok. Main's `tests/test_main_sync.sh`, `tests/test_site_purge.sh`, `tests/test_merger_order.sh`: pass.
- TypeScript: submit + prereqhold 126/126 (new assertions inside two existing tests), mainindex 17/17.
- `bash -n`: clean. shellcheck: tools/site_batch.sh, tools/site_batch_remote.sh and tools/batch_lib.sh have exactly r8's findings at every level, warnings included. The tests add only SC2015/SC2016 notes of the kinds already used there (test_batch_pr.sh's 18c fixture: single-quoted lines written into a script on purpose).

## Rebase on main 4627329e0

An LtS maintainer approved the design and asked for a clean rebase with green CI. Upstream main moved on from fb73c46ba to **4627329e0cd5d14f9a7d0d7898222e798c1d23a5** (fetched 12:16Z Dec 7). Among the changes: #202397 (fair share), #218122, #219145 and #219669. Main has since moved to 2622f740c, with nothing changed under `.github/ app/api/ lib/ tests/ tools/`.

New branch `site-ordered-dispatch-r11` (head **4e87cb6c7**) = main 4627329e0 + r10 9f097c6b8's 9 commits **squashed into one**, so each conflict is resolved once. `site-ordered-dispatch` (the head of PR #209588) and `-r10` and older are not touched. Patch: `site-ordered-dispatch-r11.patch` (`git diff 4627329e0 site-ordered-dispatch-r11`). Rebase-only view: `pr/r10-r11.range-diff` (r10 squashed with its tree unchanged, against r11). Each conflict, with both sides: **CONFLICTS-main3.md**.

**Conflicts.** 6 files, as in the maintainer's test merge. Both sides' behaviour is kept in each.
- `lib/submitstore.ts` `claim()`: main's fair-share rounds, passes, guard-only rows and penalized tier, plus our `turn` set and `needsLocalOnly` turn rule. The rule now tests `na > 1` (main's count of authors who can still take something). The `noLocal` / `needsLocalOnly` filter (in `subReady`) and the returned `needsLocal` merged cleanly.
- `lib/submitstore.ts` `report()`: main's new `deferStmts`. Our `sub_needs_local` mark/clear moved into it, so the backstop's fallback deferral marks or clears as a plain deferral does.
- `tools/leanfast.py`: ours, except `check()`, which takes main's top-level id/path/content. That is the server's `CheckIn` shape; ours nested them under `file`. Main's `tools/leanfast_shadow_live.py` uses only `request()`, which is unchanged, and its test passes against ours.
- `tests/test_leanfast_sign.py`: main's key-mode cases plus our nonce cases.
- `tools/batch_pr.sh` and `tools/site_batch.sh` `check_one()`: main's `alone` / `CHECK_MEM_ALONE`, and our NOLOCAL stop placed first. `site_batch.sh` verdicts: main's "killed is a fault" line, then our `CHECKED` mark.
- `.github/workflows/test.yml`: main's 3 jobs (`merger`, `batch`, `site`, 30 min each), plus our `site-remote` as a 4th job (50 min). It now runs only `test_site_batch_remote.sh`, because main's `merger` job already runs `test_leanfast_sign.py`.
- One test expectation follows main: in the r10 turns test, an *ordinary* claim of 2 now takes one submission from each author, because main orders its window in turns.

**Fair share and `needsLocalOnly` turns.** They do not conflict.
- A `needsLocalOnly` claim is at most `SITE_NEEDS_LOCAL_MAX` (10) = `CLAIM_SHARE_MIN` files. So `cap = n` and `authorCap >= n`, and main's share never binds there: no `capHeld`, so no fill pass and no fill round.
- Main's window already alternates handles. Our rule adds a hard limit of one submission per author per round while `na > 1`. A submission it skips is taken in the next round, which recounts `na`, so it never leaves a claim short.
- The `noLocal` / `needsLocalOnly` filter is inside `subReady`, so it also covers main's two guard-only (starvation) selects. A `noLocal` claim can never get a marked submission through the guard.

**New Lean paths on main.** None that bypasses the switches:
- **Main's new "check again alone at CHECK_MEM_ALONE" calls.** Paths: `batch_check.sh`'s worker (`CHECK_MEM=$(alone_mem) sandbox`), and `check_one ... alone` in `batch_pr.sh` and `site_batch.sh`. Covered by `batch_check.sh`'s `OMA_NO_LOCAL_CHECKS` exit 9 at the top (every mode), the NOLOCAL `die` at the top of both `check_one`s, and `run_phases` giving every file back under `SITE_NO_LOCAL_LEAN`.
- **The other changes run no Lean.** `check.sh`'s new exit classification (`checker infrastructure:` faults, `exit N: killed`) only reads Lean's output after Lean has run, behind our refusal at line 7. `batch_check.sh`'s `stage_proposal` and the memory-cap probe use only git and `/usr/bin/true`. `verdict_one.sh` changes git fetches only. `.github/workflows/leanfast-shadow-live.yml` runs on `ubuntu-latest` and only sends files to the server. Main changed no other workflow.

**tools/check.sh: the parity hash changes.**
- sha256 on main 4627329e0: `0632959945bb0cb2a7a99f31b8a40792e9007eed12ce5b1c22900ad05c1e4b2a`.
- sha256 on r11: **`c55e2bb843b262dfffc4ec9d13a83c282bd6a21086fa1448fb13e394722b2b1a`** (main's file + our 4-line `OMA_NO_LOCAL_CHECKS` refusal).
- r10's hash was `2f2944786de515995e44c009bdc2e6d93ac2ff35aeb217ed55151bfdedde7b04`. The server's parity list needs the new hash.
- The server's reviewed copy of the rules may also want main's new verdict classes: Lean OOM panic / missing .olean as a fault; a kill as `does not compile (exit N: killed)`. Main's site lane turns a local "killed" rejection into a fault. The remote path takes the server's verdict as given.

**Tests** (r11's tree):
- `tests/test_site_batch_remote.sh`: all checks passed (34m13s; CI job timeout 50 min).
- `tests/test_site_batch.sh`: all pass except the 2 known "tree-less sweep" checks (8m41s).
- All checks passed: `test_batch_pr.sh` (306 s; main's own version took 296 s here), `test_site_lane.sh`, `test_check_times.sh`, `test_batch_lanes.sh`, `test_batch_early.sh`. `test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- Main's tests for the files we touch pass: `test_leanfast_shadow_live.py`, `test_batch_prepare.sh`, `test_batch_prepare_partial.sh`, `test_batch_deadline.sh`, `test_batch_list.sh`, `test_batch_discovery.sh`.
- Not runnable here, and failing identically on main 4627329e0: `test_check.py` and `test_check_staging.py` (no `lake`; no `data/` in the sparse tree), and `test_batch_heads.sh` / `test_batch_merge_heads.sh` (environment).
- TypeScript: submit 124/124 (main's 121 + ours, the fair-share tests included), prereqhold 24/24, mainindex 17/17.
- `tsc --noEmit` (node_modules from `npm ci --ignore-scripts`): 67 errors, the same 67 as on main with the same tree. They come from paths outside the sparse checkout or generated (`content/`, `data/`, `components/`, `cloudflare:workers` types). None are in `lib/submitstore.ts`, `lib/submitcore.ts` or `app/api/queue/route.ts`.
- `bash -n`: clean. shellcheck: no new warning- or error-level finding vs main; main's "MERGED appears unused" in site_batch.sh is gone. The note-level increase (SC2015/SC2016/SC2004...) is r10's own, carried over.
