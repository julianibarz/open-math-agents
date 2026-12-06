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
  - Files that do not fit wait for room, while the batches in flight are polled (or `SITE_REMOTE_ROOM_SECONDS`, 30, between capacity reads). The wait is bounded by `SITE_REMOTE_WAIT_MAX` and never runs past the run's deadline. A file never sent goes back, keeping its place, with no try used.
  - Each POST carries:
    - `order` = receivedAt (ms) * 1000 + seq mod 1000. The server runs oldest receipts first, across lanes. This is dispatch order only. Filing order and the same-path guards are unchanged.
    - `client_batch_id` = `<claim>-r<round>-p<part>`, so a retried POST never queues the files twice.
    - `try_timeout_s` 1800 (`SITE_REMOTE_TRY_TIMEOUT`).
    - `lease_s` 900 (`SITE_REMOTE_LEASE`). Each event long-poll renews it. The claim's renewal loop also renews it at least every `lease_s / 3`, during landing waves too. The site claim is still renewed every `SITE_RENEW_SECONDS`.
    - `oma_commit` = the claim's START (round 1), or the last landing commit (later rounds).
  - Open batches are cancelled (`DELETE /v1/batches/{id}`, 3 tries, a failure logged) at the end and on any exit (the EXIT trap: die and signals too). Polling stops as soon as the site claim has lapsed or landing has stopped.
- **Signatures.** The gateway accepts a signature once (`seen_sigs`), and timestamps are whole seconds. So every request carries a random `nonce` query parameter, which is part of the signed target. The gateway signs `path_and_query`, and no route rejects an unknown query parameter. A 401 is retried once with a fresh signature. `call()` returns the server's real status (202 stays 202) and catches `http.client.HTTPException`.
- **Verdicts.** A verdict counts only if its `env_commit` (the main the server checked against) contains the commit the file was sent on. Otherwise the file is checked again. If `env_commit` is missing, malformed or cannot be fetched, the file waits. Both cases are bounded by `block`: a week from the receipt's first claim, then rejected, saying so.
  - `rejected` (a genuine Lean error): final. The reason includes the first `error` line of the log.
  - `fault` with `timed_out` and `timeout_phase: "lean"`: the second-try rule from site-second-try, unchanged in meaning. lts-check's content-lock wait is excluded; it is also tagged `lean`.
    - The first timeout goes back with `slow: true` and uses no try.
    - A second one is rejected: `timeout: checked again, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; …`.
    - Nothing is re-run "alone" on the remote path.
  - `fault` with `timed_out` in any other phase (`build`, `lint`, `shortest`, a lock wait, the gateway's `job`): the server's doing. It is handled like any other fault (next points). It is never counted as the author's try.
  - `fault` with `lint: …`: checked on the runner, so the official lint gives the author its reason.
  - Any other `fault`: `SITE_REMOTE_FAULT=defer` (default) puts the file back with no try used, a week at most (`block`). `local` checks it on the runner instead (Guillaume's plan in `tools/leanfast.py`).
  - The POST refused (5xx, or no answer after 3 tries), or an answer with no batch id: the same `defer` (`block`) or `local`.
  - 429 (queue full) although the capacity showed room: retried after `Retry-After` (clamped to 5-600 s), up to `SITE_REMOTE_429_TRIES` (3) times in a row with the same `client_batch_id`. Then the files go back, keeping their place, with no try used.
  - Unreachable while polling, a batch the server no longer knows (404), cancelled, or no answer by the deadline: back, keeping the place, no try used.
    - The server counts as unreachable only after `SITE_REMOTE_LOST_SECONDS` (600) of polling without an answer. Waves, 429 sleeps and room waits are not counted.
    - A batch that ends with a file that had no event: that file's result is read from `GET /v1/batches/{id}`.
  - **Back-off.** If the server fails before any file of the claim was sent, the run exits **7**, not 6 (6 means "claim again at once"). `tools/site_lane.sh` then waits `SITE_LANE_ERROR_SECONDS`, and `tools/batch_pr.sh` ends its site pass.
- **`SITE_REMOTE_ACCEPT`: what the server's acceptance means.**
  - `check` (**default**): the server only rejects early. Every file it accepts is still checked on the runner by `tools/batch_check.sh` (the official verdict, in the unchanged phase flow). The deployed `lts-check` compiles and lints, but has **no statement guard, no axiom audit and no shortest-proof rule**, and accepts a file that compiles with a `sorry` warning. The parity build (leanfast `lts-check-parity`, 843fd5c) adds all three, and marks its results with `checks` and `parity`. Stragglers are not waited for past `SITE_REMOTE_WAIT_MAX` (300 s in this mode); they are checked on the runner. A proof whose statement is in the same claim is checked on the runner only.
  - `land`: a new file (status A) that the server accepts lands without the runner check, but only if:
    - **Parity.** The result has lts-check's parity fields (PARITY.md): `parity: "reviewed"` (main's check.sh is the one the checker was reviewed against; `"unpinned"` is not enough), and `checks` containing `guard` and `axioms` for a proof or reduction, or `compile` for a statement.
    - **No `sorry`.** Neither its `log` nor its `reason` mentions `sorry`.
    - **Its prerequisite in the claim has landed.**
    - **The env_commit blob rule** (at landing, in `plan()`). Each prerequisite in the file's chain must have, on the landing tip, the same blob id it had at `env_commit`. A prerequisite that is not a file of the claim must also have that blob on START.
      - Blob ids are read from the trees (`ls-tree`), so no blob is fetched in the blob-less clone.
      - The first part catches a statement that changed A → B → A. The second keeps a statement that reached main after START from letting a filed-early proof through.
      - If either differs, the file is checked again (`block`). An unreadable tree keeps its place.

    Anything else, including a shorter proof replacing one on main, is checked on the runner. Accepted files land in **waves**: every `BATCH_WAVE_SECONDS` (150, the push gap), and whenever nothing is in flight but a dependent waits. Each wave goes through the same `plan` / push / refusal code (`land_accepted`), and landed and rejected files are reported in each wave (`report_wave`). Same-submission dependents are sent in a later round, on the landing commit that holds their statement.
- **Structure.** The phase loop and the landing block in `tools/site_batch.sh` are now the functions `run_phases` and `land_accepted`. Their bodies are unchanged apart from:
  - the run's push budgets and stop flags are kept across calls;
  - `Q`, `S`, `PENDING` and `KEPT_BEFORE` are reset per call;
  - in remote mode, the runner's tip carries the files accepted so far.

  The partial-report path skips files already reported in a wave. Receipt identity, filing order, prerequisite checks, credit holds, the claim lease and the push and refusal rules are the same code.
- **Client.** `tools/leanfast.py` is Guillaume's client from `upstream/leanfast-client` (5ccb1816f; not on upstream main yet). It has three additions:
  - `call()`, which returns status and Retry-After instead of raising;
  - the nonce and the single 401 retry above;
  - the CLI steps `capacity`, `submit`, `events`, `status`, `renew` and `cancel`. Signing is his: HMAC-SHA256 with the hex-decoded secret, over `ts.METHOD.target.sha256(body)`. `tests/test_leanfast_sign.py` from his branch failed against his own hex-key default, so it now expects the hex key.
- **Workflow.** `batch-pr.yml` passes `LEANFAST_*` (secrets and variables) and `SITE_REMOTE_WAVES` / `_ACCEPT` / `_FAULT` (variables; defaults `0` / `check` / `defer`) to the "Check and land" step only. `test.yml` runs the new tests.

**Not in this change.** `tools/batch_pr.sh` (`[batch]` PRs) still checks on the runner. Its checks run through the batch-check worker, so sending them to the server, with a PR order key of `created_at` ms * 1000 + number mod 1000, is a separate change.

**Rollout.**
1. Set the secrets `LEANFAST_KEY_ID` and `LEANFAST_SECRET`, and the variable `LEANFAST_URL` (`https://34-125-25-42.sslip.io`).
2. Set `SITE_REMOTE_WAVES=1`, leaving `SITE_REMOTE_ACCEPT=check`: the server works as a fast-reject and ordering pre-pass, and the official check still gives every acceptance.
3. Switch to `SITE_REMOTE_ACCEPT=land` only once the parity build of lts-check is deployed and `/srv/lts/parity_checksh` lists main's check.sh. Before then, every result lacks `parity: "reviewed"`, so even `land` checks every acceptance on the runner. That is an owner's decision.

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
- **env_commit is read once**, at the start of lts-check, and lts-fcsync can refresh lts-check's live checkout during a compile. A check can therefore have seen a slightly newer main than its `env_commit` says. Statements and reductions are add-only there, so the difference can only be extra modules. The blob rule compares against `env_commit` as reported. Server follow-up: an immutable snapshot per check (build into a new dir, flip a symlink), so `env_commit` is exactly what was compiled.
- Waves mean more pushes to main: at most one per `BATCH_WAVE_SECONDS` (150 s) per lane, and the push gap still applies.
- Wave reports free the reported receipts before the claim ends. A re-report of the same outcome is a no-op on the site. A failed wave report is not marked, so the final report sends it again.
- Every deferral that is the server's doing (faults, infra timeouts, an `env_commit` that is older, missing or malformed, a refused POST) is bounded by `block` (a week). `keep_place` with no bound is left only for "no verdict in this run" (unreachable, lost batch, deadline, no room). Each is bounded per run and uses no try, as on the runner.
- `room` is read without a reservation. Two lanes can read the same room, and the loser gets a 429. It reads the capacity again before each part, retries up to 3 times in a row, then its files go back and the run exits 7.

**Tests.**
- `tests/test_site_batch_remote.sh` (new, 105 checks), against the mock site and `tests/mock_leanfast.py`. The mock is a signed stub of lts-api: it refuses replayed signatures and enforces `limit_queued_all` on POST.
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
- `tests/test_site_batch.sh` (HEAD 30150b471): everything passes except the same two "tree-less sweep" checks that fail at b90113a in this environment (git 2.43 lazy fetch), as noted in the site-second-try PR. `tests/test_site_lane.sh`: all checks passed. `tests/test_batch_pr.sh`: all checks passed. `tests/test_leanfast_sign.py`: sign ok, events ok, nonce ok.
- `bash -n` and `shellcheck -S warning`: no new warnings in `tools/site_batch.sh` (7 findings; b90113a has 8; the same codes); clean on `tools/site_batch_remote.sh` and the new test.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqb97sVuobRSFCpGRem
