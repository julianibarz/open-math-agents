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
