## Site claims on our checking server: sized to its room, sent at once in receipt order, decided in waves

Branch `site-ordered-dispatch` (julianibarz/open-math-agents), on top of `site-second-try` (b90113a). Off unless configured: with no `SITE_REMOTE_WAVES=1` and `LEANFAST_URL` / `LEANFAST_KEY_ID` / `LEANFAST_SECRET`, `tools/site_batch.sh` behaves as on b90113a.

**Problem.** A site claim checks its files on the runner, 3 at a time, in phases (statements, then reductions, then proofs). Each phase waits for its slowest file, and nothing lands until the last phase ends. On the site lanes (Dec 2-5 profile, 116 claims, 2,545 claim-minutes), 705 of 1,127 check-minutes (63%) were in 10 proof phases that ran over 30 minutes. Our checking server (lts-api) now runs about 10 checks at once, strictly by an `order` key across all batches, and answers a typical proof in a few seconds.

**Change.**
- **Claim sized to the server's room.** Before claiming, the lane reads `GET /v1/capacity` and claims `min(SITE_BATCH_MAX, room)` files.
  - Room 0: nothing is claimed.
  - Server unreachable: nothing is claimed. With `SITE_REMOTE_FAULT=local`, this claim is checked on the runner instead.
  - The site returns whole submissions, so a claim can still be larger than the room. It is sent in parts (next point).
- **Rounds sent at once, in parts that fit the room, with no phase barrier.** `tools/site_batch_remote.sh` sends every file that can be checked now.
  - What can be checked now:
    - A file whose prerequisite is not in the claim: on main, or a catalogue problem. `plan()` decides those at landing, as for a file checked here.
    - A file whose prerequisite in the claim has landed.
    - A file whose prerequisite in the claim was rejected is rejected too ("its prerequisite … was not merged"), as `plan()` does.
    - In `land` mode, a file whose prerequisite is checked on the runner is checked on the runner after it.
    - These rules are applied until nothing changes, so whole chains are decided at once.
  - Before each part, the lane reads `GET /v1/capacity`. A part holds at most `min(room, limit_queued_all, 500)` files: no POST is ever larger than the server's `LTS_MAX_QUEUED_ALL`.
  - Files that do not fit wait for room, while the batches in flight are polled (or `SITE_REMOTE_ROOM_SECONDS`, 30, between capacity reads). Landing waves and reports go on while they wait. While files are in flight, a part waits until the room holds `SITE_REMOTE_MIN_PART` (8) files, or all that are left, and never more than `limit_queued_all` less the claim's own files in flight, so a trickle of room does not become one-file POSTs and no part waits for room that can never come; file contents are read once. The wait is bounded by `SITE_REMOTE_WAIT_MAX` and never runs past the run's deadline: the deadline, the server's silence and `SITE_REMOTE_WAIT_MAX` are checked before every part, a pause for room never outlasts any of them, and every request to the server is cut at the time left, which ends `SITE_REMOTE_TAIL` before the deadline (no request runs into the tail); once that is spent no request is made at all (the cancels and the recovery POSTs at the end have fixed budgets of their own). Every events long-poll asks for a wait within the time left, down to a poll that does not wait in the last seconds (so a late result is still read), and one the budget cut short is not counted as the server's silence; after an events error the pause is 5 s or what is left, never a spin. A POST the budget cut short counts as not sent (the wait is over; in `land` mode its files say so). A part is sent only while a try can still end before the deadline less the tail, checked again right before each POST (after the capacity call). A file never sent at the deadline goes back, keeping its place, with no try used. One never sent for lack of room within `SITE_REMOTE_WAIT_MAX`, or because the server stopped answering: in `check` mode it is checked on the runner (never worse than without the server); in `land` mode it is the server's doing (below). These exit-time decisions are made before the readiness rules run a last time, so a file's dependents follow it.
  - Each POST carries:
    - `order` = receivedAt (ms) * 1000 + seq mod 1000. The server runs oldest receipts first, across lanes. This is dispatch order only. Filing order and the same-path guards are unchanged.
    - `client_batch_id` = `<claim>-r<round>-p<part>`, so a retried POST never queues the files twice.
    - `try_timeout_s` 1800 (`SITE_REMOTE_TRY_TIMEOUT`).
    - `lease_s` 900 (`SITE_REMOTE_LEASE`). Each event long-poll renews it. A renewal loop of its own also renews every open batch every `lease_s / 3`, during landing waves too: all at once, each call cut at 15 s. The site claim is renewed every `SITE_RENEW_SECONDS` by a separate loop, so a slow site renewal never holds up a lease and a slow server never holds up the claim; batches that ended, were lost or cancelled are no longer renewed. Off mode keeps b90113a's renewal loop.
    - `oma_commit` = the claim's START (round 1), or the last landing commit (later rounds).
  - Open batches are cancelled (`DELETE /v1/batches/{id}`, 3 tries of 10 s each, a budget of their own; a 404 is done) at the end and on any exit (the EXIT trap, after the renewal loops are stopped: die and signals too). A cancel that failed is logged, tried again at the exit, and what is still open is logged there. Each POST's `client_batch_id` is recorded before it is sent (`$BC/remote.pending`, cleared at the start of each run) and stays recorded until its batch id has been validated and registered, or the server refused that POST outright and so made nothing (400, decided by the body alone; 429, which lts-api answers only after finding no batch for the id; 401 and 413, which refuse that request only, before the id is looked up, only when no earlier try of the id may have made a batch). If its answer is lost (cut, no answer, 5xx, an answer without a batch id), the same `client_batch_id` is POSTed again at the end (up to 3 tries within 15 s) and, if still unresolved, at the exit (within 30 s); the server answers 200 `duplicate` with the batch it made, and that batch is cancelled. An id still unresolved after that is logged at the exit as an error: a lease ends only a batch's queued jobs, not its running ones. As soon as the site claim has lapsed or landing has stopped, nothing more is sent, polling stops and nothing is checked on the runner: the undecided files go back, keeping their place.
- **Signatures.** The gateway accepts a signature once (`seen_sigs`), and timestamps are whole seconds. So every request carries a random `nonce` query parameter, which is part of the signed target. The gateway signs `path_and_query`, and no route rejects an unknown query parameter. A 401 is retried once with a fresh signature. `call()` returns the server's real status (202 stays 202) and catches `http.client.HTTPException`.
- **Verdicts.** A verdict counts only if its `env_commit` (the main the server checked against) is a commit of main (an ancestor of, or equal to, `refs/batch/main`, fetched again once if unknown) that contains the commit the file was sent on. Otherwise the file is checked again. If `env_commit` is missing, malformed or cannot be fetched, the file waits. Object probes run with `GIT_NO_LAZY_FETCH=1`. All these are the server's doing (below).
  - `rejected` (a genuine Lean error): final, if each prerequisite in the file's chain had at `env_commit` the blob the file was meant to be checked against (START's for one outside the claim, the claim's own blob for one in it), and the file's own path had there the blob it had on START (lts-check's shortest-proof rule weighs the file against main's copy). Otherwise it is checked again, never rejected. The reason includes the first `error` line of the log. These rules are the same in both modes and do not need `env_pinned` (below): a rejection is taken as `check` mode has always taken it.
  - `fault` with `timed_out` and `timeout_phase: "lean"`, when Lean had (nearly) the whole try (`timeout_s`, Lean's own limit in lts-check, at least `SITE_REMOTE_MIN_LEAN_S`, 1500): the second-try rule from site-second-try, unchanged in meaning. A Lean limit cut short by the build or a lock wait is the server's doing. lts-check's content-lock wait is excluded; it is also tagged `lean`.
    - Both outcomes below count only under the same `env_commit` and prerequisite rules as a rejection; otherwise the file is checked again (the server's doing).
    - The first timeout goes back with `slow: true` and uses no try.
    - A second one is rejected: `timeout: checked again, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; …`.
    - Nothing is re-run "alone" on the remote path.
  - `fault` with `timed_out` in any other phase (`build`, `lint`, `shortest`, a lock wait, the gateway's `job`): the server's doing. It is handled like any other fault (next points). It is never counted as the author's try.
  - `fault` with `lint: …`: checked on the runner, so the official lint gives the author its reason.
  - **The server's doing** (`r_infra`, logged): any other `fault`; a job cancelled or a result with no verdict; a batch the server no longer knows (404) or that ended without the file's result; the server silent while polling; no verdict or no room within `SITE_REMOTE_WAIT_MAX`; the POST refused (5xx, or no answer after 3 tries) or an answer with no batch id; a queue that stays full; the env_commit and context failures above. `SITE_REMOTE_FAULT=defer` (default) puts the file back with no try used, a week at most (`block`: then rejected, saying so). `local` checks it on the runner instead (Guillaume's plan in `tools/leanfast.py`). Only the run's deadline and a stopped landing put files back with `keep_place` (not the server's doing).
  - 429 (queue full) although the capacity showed room: sent again after `Retry-After` (clamped to 5-600 s) with the same `client_batch_id`, up to `SITE_REMOTE_429_TRIES` (3) times in a row; waves and polls go on meanwhile. Then the server's doing.
  - 400 or 413: logged as an error (a client bug, or a file too big); the part is halved down to the file the server refuses, which alone is the server's doing (never rejected). A 413 after a try of the same id whose answer was lost is not split: the files are the server's doing and the id stays pending.
    - The server counts as unreachable only after `SITE_REMOTE_LOST_SECONDS` (600) of polling without an answer. Waves, 429 waits and room waits are not counted. Only answers below 500 reset that clock.
    - A batch that ends with a file that had no event: that file's result is read from `GET /v1/batches/{id}`.
  - **Back-off.** If nothing of the claim was checked for the server's or the runner's sake (the server failed before any file was sent, 400/413 included; the deadline too near to send anything; a file that could not be read to send it), the run exits **7**, not 6 (6 means "claim again at once"). `tools/site_lane.sh` then waits `SITE_LANE_ERROR_SECONDS`, and `tools/batch_pr.sh` ends its site pass.
- **`SITE_REMOTE_ACCEPT`: what the server's acceptance means.**
  - `check` (**default**): the server only rejects early. Every file it accepts is still checked on the runner by `tools/batch_check.sh` (the official verdict, in the unchanged phase flow). The deployed `lts-check` compiles and lints, but has **no statement guard, no axiom audit and no shortest-proof rule**, and accepts a file that compiles with a `sorry` warning. The parity build (leanfast `lts-check-parity`, 843fd5c) adds all three, and marks its results with `checks` and `parity`. Stragglers are not waited for past `SITE_REMOTE_WAIT_MAX` (300 s in this mode); they are checked on the runner. A proof whose statement is in the same claim is checked on the runner only; if the server rejects that statement, the proof is rejected with it (as `plan()` does), never checked.
  - `land`: a new file (status A) that the server accepts lands without the runner check, but only if:
    - **A pinned environment.** The result carries `env_pinned: true`: lts-check compiled against an immutable snapshot of exactly `env_commit` (a field the server adds with that change). Without it, the live checkout may have changed mid-check (a statement added, then reverted), so the accept is checked on the runner, as in `check` mode.
    - **Parity.** The result has lts-check's parity fields (PARITY.md): `parity: "reviewed"` (main's check.sh is the one the checker was reviewed against; `"unpinned"` is not enough), and `checks` containing `guard` and `axioms` for a proof or reduction, or `compile` for a statement (statements stop at compile).
    - **No `sorry` in a proof or reduction.** Neither its `log` nor its `reason` mentions `sorry`. Statements may hold `sorry` placeholders, so the rule does not apply to them.
    - **Its prerequisite in the claim has landed.**
    - **The env_commit blob rule** (at landing, in `plan()`). Each prerequisite in the file's chain must have, on the landing tip, the same blob id it had at `env_commit`. A prerequisite that is not a file of the claim must also have that blob on START.
      - Blob ids are read from the trees (`ls-tree`), so no blob is fetched in the blob-less clone.
      - The first part catches a statement that changed A → B → A. The second keeps a statement that reached main after START from letting a filed-early proof through.
      - If either differs, the file is checked again (`block`). An unreadable tree keeps its place.

    Anything else, including a shorter proof replacing one on main, is checked on the runner. Accepted files land in **waves**: every `BATCH_WAVE_SECONDS` (150, the push gap), and at once whenever nothing is in flight and files were accepted since the last wave (a wave that lands nothing is not repeated before `BATCH_WAVE_SECONDS`). Each wave goes through the same `plan` / push / refusal code (`land_accepted`), and landed and rejected files are reported in each wave (`report_wave`). Same-submission dependents are sent in a later round, on the landing commit that holds their statement.
- **Structure.** The phase loop and the landing block in `tools/site_batch.sh` are now the functions `run_phases` and `land_accepted`. Their bodies are unchanged apart from:
  - the run's push budgets and stop flags are kept across calls;
  - `Q`, `S`, `PENDING` and `KEPT_BEFORE` are reset per call;
  - in remote mode, the runner's tip carries the files accepted so far.

  The partial-report path skips files already reported in a wave. Receipt identity, filing order, prerequisite checks, credit holds, the claim lease and the push and refusal rules are the same code.
- **Client.** `tools/leanfast.py` is Guillaume's client from `upstream/leanfast-client` (5ccb1816f; not on upstream main yet). It has four additions:
  - `call()`, which returns status and Retry-After instead of raising;
  - the nonce and the single 401 retry above;
  - files are read as bytes and sent exactly (a CR or CRLF kept; strict UTF-8). Before a file is sent, its bytes must hash to the receipt's blob and be valid UTF-8; otherwise it is checked on the runner;
  - the CLI steps `capacity`, `submit`, `events`, `status`, `renew` and `cancel`. Signing is his: HMAC-SHA256 with the hex-decoded secret, over `ts.METHOD.target.sha256(body)`. `tests/test_leanfast_sign.py` from his branch failed against his own hex-key default, so it now expects the hex key.
- **Workflow.** `batch-pr.yml` passes `LEANFAST_*` (secrets and variables) and `SITE_REMOTE_WAVES` / `_ACCEPT` / `_FAULT` (variables; defaults `0` / `check` / `defer`) to the "Check and land" step only. `test.yml` runs the new tests.

**Not in this change.** `tools/batch_pr.sh` (`[batch]` PRs) still checks on the runner. Its checks run through the batch-check worker, so sending them to the server, with a PR order key of `created_at` ms * 1000 + number mod 1000, is a separate change.

**Rollout.**
1. Set the secrets `LEANFAST_KEY_ID` and `LEANFAST_SECRET`, and the variable `LEANFAST_URL` (`https://34-125-25-42.sslip.io`).
2. Set `SITE_REMOTE_WAVES=1`, leaving `SITE_REMOTE_ACCEPT=check`: the server works as a fast-reject and ordering pre-pass, and the official check still gives every acceptance.
3. Switch to `SITE_REMOTE_ACCEPT=land` only once **both** server changes are deployed: the parity build of lts-check, with `/srv/lts/parity_checksh` listing main's check.sh; and lts-check compiling against an immutable per-commit snapshot named by `env_commit`, with results that carry `env_pinned: true`. Before then, every result lacks `parity: "reviewed"` or `env_pinned`, so even `land` checks every acceptance on the runner. Today the production lts-check does not send `env_pinned` (the pinned build is leanfast 49f5957, `lts-check-parity-r`, not deployed yet), so until it is deployed `land` mode behaves as `check` for acceptances: the runner checks each one. That is an owner's decision.

**Expected speed-up** (from the Dec 2-5 profile; guesses marked).
- **Today.** A claim that reaches checks takes about 46 min: (2,545 - 757 cold-map minutes) / 39 such claims. That is a median 8.7 min for the map and rules, about 29 min of checks (1,127 / 39), and the push gap and landing. About 44-46 landed files/h over both lanes.
- **`land`.**
  - Checks of a 100-file claim on ~9.5 server slots: 100 x 2.6 s / 9.5 ≈ 30 s. Polling and upload add up to 1 min (guess).
  - The first wave lands within the 150 s push gap. A straggler no longer holds the others (it holds only its own same-submission dependents).
  - Claim wall time: about 8.7 + 1-3 + 2.5-5 ≈ 13-17 min instead of ~46, about **3x per checking claim**.
  - The cold-map claims (757 min, 30%) are untouched, so lane throughput is about **1.9-2x**, ~85-90 landed files/h (guess: same acceptance and deferral mix). With the shared open-batch map PR (no cold maps) it would be ~4x.
  - The server is not the limit: ~13k checks/h at 2.6 s.
- **`check`** (default): every accepted file is still checked on the runner, in phases. The saving is the runner time no longer spent on files the server rejects. That share is not measured, but the shadow comparison could measure it: guess 1.0-1.3x. In the worst case it adds up to 300 s per claim while a server straggler is waited for.

**Known limits / risks.**
- `land` trusts the server's check only when the result shows lts-check's parity fields. Its known differences from check.sh are all on the safe side (PARITY.md, "Remaining differences"). It is off by default.
- **env_commit and the live checkout.** Today lts-check reads `env_commit` once, at its start, and lts-fcsync can refresh its live checkout during a compile, so a check can have seen a context other than `env_commit` (a statement added, then reverted). `land` therefore lands an accept only when the result says `env_pinned: true` (lts-check compiled against an immutable per-commit snapshot): **a server-side dependency** (build each main into its own directory and flip a symlink, then report `env_pinned`). Until then every accept is checked on the runner, in both modes. Rejections keep `check` mode's rules (env_commit on main and containing the base; the prerequisites and own path as meant) with or without the pin: on an unpinned server a rejection can, rarely, come from a briefly different context; that costs the author a resubmission, never a wrong landing.
- Waves mean more pushes to main: at most one per `BATCH_WAVE_SECONDS` (150 s) per lane, and the push gap still applies.
- Wave reports free the reported receipts before the claim ends. A re-report of the same outcome is a no-op on the site. Only rows the site acknowledged (`ok: true`) are marked; any other row is sent again by the next wave or the final report.
- Every deferral that is the server's doing is bounded by `block` (a week). `keep_place` with no bound is left only for the run's deadline and a stopped landing, which are bounded per run and use no try, as on the runner.
- `room` is read without a reservation. Two lanes can read the same room, and the loser gets a 429. It reads the capacity again before each part, retries up to 3 times in a row, then its files go back (`block`) and, if nothing was sent, the run exits 7.

**Tests.**
- `tests/test_site_batch_remote.sh` (new, 242 checks), against the mock site and `tests/mock_leanfast.py`. The mock is a signed stub of lts-api: it refuses replayed signatures and enforces `limit_queued_all` on POST.
  - claim sized to room 3;
  - one POST with `client_batch_id` `<claim>-r1-p1`, `try_timeout_s` 1800, `lease_s` 900, `oma_commit` START, and ordered keys (`seq mod 1000` in the low digits);
  - every request signed;
  - room 0: nothing claimed;
  - 429 every time: deferred, no keep, nothing checked here, exit 7; 429 once: the same `client_batch_id` posted again, landed;
  - timeout: first goes back with `slow`, second is rejected, never checked alone;
  - other fault: back, no try used; lint fault: checked here; `SITE_REMOTE_FAULT=local`: checked here; rejection with its Lean error line;
  - waves: two fast files land in a first commit and are reported before a straggler, which lands in a second commit;
  - statement and proof in one submission: the statement lands, then the proof is sent on the landing commit and lands;
  - `check` mode: the server's rejection is final, its acceptances are checked here, a same-claim proof is checked here only;
  - `check` straggler past `SITE_REMOTE_WAIT_MAX`: checked here, its batch cancelled;
  - older `env_commit`: checked again;
  - not configured: the server is never called;
  - one case per review finding (cases 10-21; RESPONSES.md maps them):
    - parts within the limit and waits for room;
    - liveness during 429 sleeps, and lease renewal at `lease_s / 3`;
    - a lapsed claim stops polling, DELETE is retried and logged, and a killed run cancels its batch;
    - same-second requests, a 401 retry, 202 kept;
    - 503: back, a week bound, exit 7, `local` fallback; a malformed env;
    - the blob rule, both for A vs B and for a statement that reached main after START;
    - a wave row not recorded is reported again, and no empty report is sent;
    - 404, and a missing event read from the batch;
    - parity and sorry in `land`;
    - a build-lock timeout is not a try;
    - catalogue proofs, and a local prerequisite's dependents;
    - chains in any order, and a rejected prerequisite.
  - one case per round-2 finding (cases 22-36, A-O; RESPONSES.md "Round 2"): a statement whose log mentions sorry lands; a wave lands while files wait for room; a wave row missing from the site's answer is sent again; a rejection against another statement is checked again; site renewal on time while server renews hang, ended batches not renewed; no verdict, a lost batch and a full queue bounded by the week; the deadline between parts; a failed cancel retried at the exit, a 404 not; a lapsed claim sends and checks nothing more; a Lean limit cut short is not a try; 413 split down to the file, exit 7 when nothing was sent; an env_commit not on main; `local` on a lost batch; a server-rejected statement rejects its proof in `check`; room trickling in becomes one part.
  - one case per round-3 fix (cases 37-45; RESPONSES.md "Round 3"): files never sent at the end of the wait are checked on the runner in `check`, carried to their dependents, and bounded (`r_infra`) in `land` when the server goes silent; a Lean timeout held to the rejection's env rules; a part never waits for more than the limit less the files in flight; a room pause bounded by `SITE_REMOTE_WAIT_MAX`, no part after the wait, a hanging POST cut at the time left; the site's and the server's renewals each on time while the other hangs; exit 7 for a deadline or an unreadable file before any POST; full-size parts again after a 413 isolation; a rejection whose own path changed at `env_commit` is checked again.
  - one case per round-4 fix (cases 46-52; RESPONSES.md "Round 4"): an accept without `env_pinned` is checked on the runner in `land`, with it it lands; no long-poll past the wait and no call after it, a cut long-poll not counted as silence; CR-only and CRLF files sent and landed with their receipt's blob; a POST whose answer comes too late: its batch found again by `client_batch_id` and cancelled; at the deadline a never-sent statement's proof goes back with it before the checks here; cancels at the exit with their own budget after the renewal loops stop; an accept against an older main checked here in `check`, and a rejection weighed against START's own path.
  - one case per round-5 fix (cases 53-61; RESPONSES.md "Round 5"): a recovery POST that gets 5xx keeps its id for the exit, where its batch is found and cancelled, or it is logged as unresolved; a 202 without a batch id and a 401 after a lost answer keep the id, and the batch is found and cancelled; the admission checked again after a slow capacity call (no POST); no request runs into the deadline's tail; a pending file from an earlier run is not POSTed; the wait's last seconds are still polled; no error spin; no pause past the wait's end; a cut POST's wording in `land`.
  - one case per round-6 fix (cases 62-63; RESPONSES.md "Round 6"): a 413 after a try whose answer was lost (on the retry, or to the recovery POSTs) keeps the id, and its batch is found and cancelled; an initial 413 still splits the part; at most one non-waiting events poll at the wait's end.
  - one case per follow-up fix after round 7 (cases 64-66; RESPONSES.md "Follow-up after round 7"): a 429 clears the id's ambiguity, so a later 413 to the same part still splits it and no pending entry is left; a Retry-After longer than `SITE_REMOTE_ROOM_SECONDS` is one pause, bounded by the wait; `r_budget` runs out exactly when `time_left "$r_tail"` fails.
- `tests/test_site_batch.sh`: everything passes except the same two "tree-less sweep" checks that fail at b90113a in this environment (git 2.43 lazy fetch), as noted in the site-second-try PR. `tests/test_site_lane.sh`: all checks passed. `tests/test_batch_pr.sh`: all checks passed. `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- `bash -n` and `shellcheck -S warning`: no new warnings in `tools/site_batch.sh` (7 findings, all present at b90113a, which has 8); clean on `tools/site_batch_remote.sh` and the new test.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqb97sVuobRSFCpGRem
