## Site claims on our checking server: sized to its room, sent at once in receipt order, decided in waves

Branch `site-ordered-dispatch` (julianibarz/open-math-agents), on top of `site-second-try` (b90113a). Off unless configured: with no `SITE_REMOTE_WAVES=1` and `LEANFAST_URL` / `LEANFAST_KEY_ID` / `LEANFAST_SECRET`, `tools/site_batch.sh` behaves as on b90113a.

**Problem.** A site claim checks its files on the runner, 3 at a time, in phases (statements, then reductions, then proofs). Each phase waits for its slowest file, and nothing lands until the last phase ends. On the site lanes (Dec 2-5 profile, 116 claims, 2,545 claim-minutes), 705 of 1,127 check-minutes (63%) were in 10 proof phases that ran over 30 minutes. Our checking server (lts-api) now runs about 10 checks at once, strictly by an `order` key across all batches, and answers a typical proof in a few seconds.

**Change.**
- **Claim sized to the server's room.** Before claiming, the lane reads `GET /v1/capacity` and claims `min(SITE_BATCH_MAX, room)` files.
  - Room 0: nothing is claimed.
  - Server unreachable: nothing is claimed. With `SITE_REMOTE_FAULT=local`, this claim is checked on the runner instead.
- **One POST per round, no phase barrier.** Every file that can be checked now goes to the server in one `POST /v1/batches` (`tools/site_batch_remote.sh`). A file can be checked now if its prerequisite is not in the claim, or is already on main. The POST carries:
  - `order` = receivedAt (ms) * 1000 + seq mod 1000. The server runs oldest receipts first, across lanes. This is dispatch order only. Filing order and the same-path guards are unchanged.
  - `client_batch_id` = `<claim>-r<round>`, so a retried POST never queues the files twice.
  - `try_timeout_s` 1800 (`SITE_REMOTE_TRY_TIMEOUT`).
  - `lease_s` 900 (`SITE_REMOTE_LEASE`). The event long-polls renew it, and so does the claim's renewal loop (which also runs during a landing wave).
  - `oma_commit` = the claim's START (round 1), or the last landing commit (later rounds).
- **Verdicts.** A verdict counts only if its `env_commit` (the main the server checked against) contains the commit the file was sent on. If not, the file is checked again, keeping its place. If `env_commit` is missing, the file waits (bounded by `block`, a week).
  - `rejected` (a genuine Lean error): final. The reason includes the first `error` line of the log.
  - `fault` with `timed_out`: the second-try rule from site-second-try, unchanged in meaning. The first timeout goes back with `slow: true` and uses no try. A second one is rejected: `timeout: checked again, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; …`. Nothing is re-run "alone" on the remote path.
  - `fault` with `lint: …`: checked on the runner, so the official lint gives the author its reason.
  - Any other `fault`: `SITE_REMOTE_FAULT=defer` (default) puts the file back with no try used, a week at most (`block`). `local` checks it on the runner instead (Guillaume's plan in `tools/leanfast.py`).
  - 429 (queue full): retried after `Retry-After`, up to `SITE_REMOTE_429_TRIES` (3) times with the same `client_batch_id`. Then every file goes back, keeping its place, with no try used.
  - Unreachable, cancelled, or no answer by the deadline: back, keeping the place, no try used. Open batches are cancelled (`DELETE /v1/batches/{id}`).
- **`SITE_REMOTE_ACCEPT`: what the server's acceptance means.**
  - `check` (**default**): the server only rejects early. Every file it accepts is still checked on the runner by `tools/batch_check.sh` (the official verdict, in the unchanged phase flow). The server's `lts-check` compiles and lints, but it has **no statement guard, no axiom audit and no shortest-proof rule**, and it answers `accepted` for a file that compiles with a `sorry` warning. Stragglers are not waited for past `SITE_REMOTE_WAIT_MAX` (300 s in this mode); they are checked on the runner. A proof whose statement is in the same claim is checked on the runner only.
  - `land`: a new file (status A) that the server accepts lands without the runner check, if its prerequisite was on the commit it was sent on. A shorter proof replacing one on main is always checked on the runner. Accepted files land in **waves**: every `BATCH_WAVE_SECONDS` (150, the push gap), and whenever nothing is in flight but a dependent waits. Each wave goes through the same `plan` / push / refusal code (`land_accepted`), and landed and rejected files are reported in each wave (`report_wave`). Same-submission dependents are sent in a later round, on the landing commit that holds their statement.
- **Structure.** The phase loop and the landing block in `tools/site_batch.sh` are now the functions `run_phases` and `land_accepted`. Their bodies are unchanged apart from:
  - the run's push budgets and stop flags are kept across calls;
  - `Q`, `S`, `PENDING` and `KEPT_BEFORE` are reset per call;
  - in remote mode, the runner's tip carries the files accepted so far.

  The partial-report path skips files already reported in a wave. Receipt identity, filing order, prerequisite checks, credit holds, the claim lease and the push and refusal rules are the same code.
- **Client.** `tools/leanfast.py` is Guillaume's client from `upstream/leanfast-client` (5ccb1816f; not on upstream main yet), with two additions: `call()`, which returns status and Retry-After instead of raising, and the CLI steps `capacity`, `submit`, `events`, `renew` and `cancel`. Signing is his: HMAC-SHA256 with the hex-decoded secret, over `ts.METHOD.target.sha256(body)`. `tests/test_leanfast_sign.py` from his branch failed against his own hex-key default, so it now expects the hex key.
- **Workflow.** `batch-pr.yml` passes `LEANFAST_*` (secrets and variables) and `SITE_REMOTE_WAVES` / `_ACCEPT` / `_FAULT` (variables; defaults `0` / `check` / `defer`) to the "Check and land" step only. `test.yml` runs the new tests.

**Not in this change.** `tools/batch_pr.sh` (`[batch]` PRs) still checks on the runner. Its checks run through the batch-check worker, so sending them to the server, with a PR order key of `created_at` ms * 1000 + number mod 1000, is a separate change.

**Rollout.**
1. Set the secrets `LEANFAST_KEY_ID` and `LEANFAST_SECRET`, and the variable `LEANFAST_URL` (`https://34-125-25-42.sslip.io`).
2. Set `SITE_REMOTE_WAVES=1`, leaving `SITE_REMOTE_ACCEPT=check`: the server works as a fast-reject and ordering pre-pass, and the official check still gives every acceptance.
3. Switch to `SITE_REMOTE_ACCEPT=land` only once the server's check matches `tools/check.sh`: the statement guard, the axiom audit (or the site check's axiom report), and the shortest-proof rule for replacements. That is an owner's decision.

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
- `land` trusts a check that is weaker than the official one (see above). It is off by default.
- Waves mean more pushes to main: at most one per `BATCH_WAVE_SECONDS` (150 s) per lane, and the push gap still applies.
- Wave reports free the reported receipts before the claim ends. A re-report of the same outcome is a no-op on the site. A failed wave report is not marked, so the final report sends it again.
- `keep_place` (no try used) is unbounded for "the server's env_commit is older than the commit sent". This only loops while the server's main stays behind GitHub's.
- `room` is read without a reservation. Two lanes can claim against the same room, and the loser gets a 429: it retries 3 times, then its files go back.

**Tests.**
- `tests/test_site_batch_remote.sh` (new, 51 checks), against the mock site and `tests/mock_leanfast.py` (a signed stub of lts-api):
  - claim sized to room 3;
  - one POST with `client_batch_id` `<claim>-r1`, `try_timeout_s` 1800, `lease_s` 900, `oma_commit` START, and ordered keys (`seq mod 1000` in the low digits);
  - every request signed;
  - room 0: nothing claimed;
  - 429 every time: deferred, no keep, nothing checked here; 429 once: the same `client_batch_id` posted again, landed;
  - timeout: first goes back with `slow`, second is rejected, never checked alone;
  - other fault: back, no try used; lint fault: checked here; `SITE_REMOTE_FAULT=local`: checked here; rejection with its Lean error line;
  - waves: two fast files land in a first commit and are reported before a straggler, which lands in a second commit;
  - statement and proof in one submission: the statement lands, then the proof is sent on the landing commit and lands;
  - `check` mode: the server's rejection is final, its acceptances are checked here, a same-claim proof is checked here only;
  - `check` straggler past `SITE_REMOTE_WAIT_MAX`: checked here, its batch cancelled;
  - older `env_commit`: checked again;
  - not configured: the server is never called.
- `tests/test_site_batch.sh` (HEAD 65d28fbf): everything passes except the same two "tree-less sweep" checks that fail at b90113a in this environment (git 2.43 lazy fetch), as noted in the site-second-try PR. `tests/test_site_lane.sh`: all checks passed. `tests/test_batch_pr.sh`: all checks passed. `tests/test_leanfast_sign.py`: sign ok, events ok.
- `bash -n` and `shellcheck -S warning`: no new warnings in `tools/site_batch.sh` (same 12 as b90113a); clean on `tools/site_batch_remote.sh` and the new test.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqb97sVuobRSFCpGRem
