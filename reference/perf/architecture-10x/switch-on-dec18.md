# Switch-on steps 1-5 and Dec 18: what happened and what it teaches about rollout

Summary:
- Steps 1-3 (migrations, bulk credit, I/O-free intake) went on cleanly Dec 17-18, one at a time, each with a watch.
- Step 4 (sole publisher) failed twice. The shadow gate caught a DB-connection problem (session pooler); the fix
  was rushed through a secret swap with a wrong password and a cancelled merger (no merger 07:54-08:56Z); then the
  publisher, as the only writer, landed nothing because it fetched every PR head from GitHub with a 35 s timeout.
- After a fix and a retry it landed 26 PRs in 18 min, then stalled again (14:12Z). The PR lane was near 0/h for
  hours, against ~100-275 singles/h on the old path the evening before. The site gate meanwhile landed 34 files in
  one commit (14:42Z), the shape we want.
- Root lesson: the new path became the ONLY path without ever having out-landed the old one under real GitHub load.

## The five steps (SWITCHON-ASK.md; each >= 2 h, move on only with no 429 stop and no publisher alert)
| step | what | when / commit | result |
|---|---|---|---|
| 1 | migrations 034 (site DB), 035 rev 12, 036, 037 + grants on the writer store | Dec 17 14:38Z | no data changed; `effective_limits()` stays 028's until the publisher's admission sets in_use |
| 2 | `OMA_CREDIT_BATCH=1` in cloudflare.config.ts + batch-pr.yml (merger left off) | Dec 17 15:03Z, 0a582ce | points clean at +1 h/+2 h; first bulk calls only in the NEXT loop (see trap 1); 622 bulk receipts by 00:15Z, 0 negatives; one sweep left 194 "owed" with no logged reason |
| 3 | `.github/merger-intake use <expiry>` | Dec 18 00:15Z, 2d0e138 | singles 133/h (23Z) -> 275/h (01Z), but intake served only ~1 PR in 65: most reviews still took the prquery fallback |
| 4 | `.github/merger-publisher shadow`, then `use <expiry> 60` + delete 3 expired writer switch files | shadow 06:53Z 8acad19; use 08:33Z 91cfe20; rollback 08:54Z 0aa5cda; retry 10:07Z de07225 | see below |
| 5 | `.github/publisher-lanes use`, `OMA_MERGED_SOURCE_TRUST=1` (cloudflare.config.ts:103), `OMA_CREDIT_BATCH=1` in backlog.yml; then `.github/site-gate use` | 5A 10:42Z cc38e73; site-gate 10:44Z 25ac815; expiries extended to Dec 19 14:00Z (edb36c8) | site gate claiming from 14:14Z, 34-file landing 14:42Z; PR lane stalled |

Gates written into the runbook (`docs/durable-publisher.md`): shadow offer p50 < 100 ms and parity >= 99.9% before
`use`; step 5 only after `sole publisher: start` lines in merger_out.txt and publisher-status.json turns > 0.

## Dec 18, hour by hour (UTC)
- 06:53 step 4 shadow on main (web UI commit, expiry 10:29Z). Slots read the switch from their base checkout,
  refreshed every <=120 s; each accepted review logs `#<pr> <head> shadow offer: <status> <ms>ms`.
- 07:15 NO-GO. 75 offers 06:58-07:09Z: 4 ok, 19 `error 1`, 16 `error 124` (3 s cap), 36 skipped (store slow);
  p50 2.70 s, p99 3.14 s vs the 100 ms gate. Store-side SQL was 1.5 ms (pg_stat_statements).
- 07:27 cause found by the maintainer's agent in the pooler logs: the writer URL used Supabase's SESSION pooler
  (port 5432). 1,433 one-shot client connects made it spawn and SCRAM-auth 539 Postgres backends on a project with
  max_connections 60. Fix: TRANSACTION pooler (port 6543); the code holds no session state (no advisory locks,
  LISTEN, PREPARE or temp tables). Read 2 on 5432: p50 1.19 s, still NO-GO.
- 07:45 secret swapped. Running jobs kept the old secret (a job reads secrets at start). Our advice: cancel the idle
  standby, dispatch a new backlog run, wait for its "merger: standby" line, THEN commit `tools/merger_takeover`
  (the running merger hands over at its next refresh without checking that a standby exists).
- 07:54 the running merger was cancelled instead (skips drain and final saves); its standby was cancelled ~07:59.
- 08:05 the new run (#166) failed at `writer_admission.py restore` (merger_loop.sh "|| exit 1"): the new pooler
  string carried a wrong password. Role password rotated; every holder of the one secret checked (backlog.yml,
  batch-pr.yml credit steps, site-gate.yml, writer-database-preflight.yml; the Worker does not use it); running
  batch-pr shards fail closed until restarted.
- 08:24 #167 dispatched (6543, new password); 08:33 step 4 `use` committed before any 6543 shadow read (maintainer's
  call; our GO, because the merger was down anyway and rollback is one deletion).
- 08:35-08:52 offers fast (2-8 s end to end; store fine), 235 offers, 0 staged: `merger_handoff.stage` had 0 calls
  ever. status.txt: "sole publisher: deferred (timeout: fetch after 35s)", "ls-remote after 25s". 160/180 slot runs
  logged headfetchfail (gitmon fail-fast). Rollback rule met (no publisher commit 15+ min with a non-empty queue).
- 08:54 rollback (delete `.github/merger-publisher`); 08:56 first merge since 07:54. `drain()` returned all 353 rows
  as retry: nothing landed or credited twice.
- 09:13 separate finding: repo var `LEANFAST_URL` still pointed at the decommissioned checking host. Site lanes had
  REMOTE=1, their capacity call failed, and each claim fell back to <=10 local checks. Site landed/day had fallen from
  ~700-2,000 to ~100-200 since Dec 13. Fixed by pointing it at the new checking server.
- 10:07 fix 8f79ac5 (publisher-fetch-degrade) + step 4 retry: fetch in chunks of 16 refs; a timed-out chunk returns
  only its rows; after 2 timeouts in a row the rest go back; `prepare` passes root so objects come from the slots'
  stores via alternates (protocol.allow=never, SHA re-check); `sole publisher: status:` every 120 s.
- 10:19-10:37 publisher merged 26 PRs (one batch of 23); 22 credits acked, 4 pending; 99 rows set to retry with no
  recorded reason (`return_to_review` had no reason parameter).
- 10:42-10:44 step 5A + site gate on. 12:46-13:52 two backlog runs (#167/#168) overlapped.
- 14:12 publisher stops deciding; ~2,200 rows undecided, oldest offered 13:03Z. ~72% of PR retries were chunk fetch
  timeouts or 429s. Every tools/ change on main changes the policy tree and sends pending rows back to review.
- 14:42 site gate lands "[site] 34 files" (f7992a60c). Decision: no rollback (that lane is the target shape); restart
  the PR lane via ONE commit (takeover time + `.github/merger-restart`), never a cancel; land the retry fix
  (rows hit by a fetch timeout/429 wait up to 900 s instead of returning, every return logs a reason) together with
  the lane `checked_base` fetch-loop fix in one tools/ batch.

Proofs merged per hour (PT = UTC-8; main titles): 12 AM 1, 1 AM 94, 2 AM 58 (16 [batch]), 3 AM 44 (25 [site]),
4 AM 26, 5 AM 2, 6 AM 39 (34 [site]). Previous evening ~130-277/h. A later recount from the commits API gave
slightly different singles for 10Z; treat single hours as +/-20.

## What it teaches about rollout
1. Shadow tests the store, not the transport. The publisher's git path (fetch heads, ls-remote, push) never ran
   under load before `use`. Add a git-path shadow (prepare a turn, don't push) and a head-to-head hour before making
   any new writer the only writer.
2. Never couple a perf switch with an infra change (pooler URL, password, merger restart) in the same window. One
   change, one read, then the next.
3. Test a new connection string by hand first (`select 1` from a runner) before swapping the secret; list every holder
   of a secret before rotating it; plan when running jobs pick it up.
4. Never cancel a running merger; hand over (dispatch, wait for standby, then takeover). Cancels skip drain and saves
   and, with an untested new run, leave zero mergers.
5. Rollback criteria must be written before the switch, and someone must be able to read the evidence. Our posts
   depended on one laptop's browser; it slept 08:43-14:36Z and the other side acted alone. Keep a second reader path.
6. Publisher design rules learned: no per-row GitHub fetch; reuse slot objects; chunk and degrade; never let one
   TimeoutExpired escape a turn; log a status line per pass; record a reason on every returned row; budget a total
   time per pass.
7. Under GitHub throttling, adding a writer that also fetches makes it worse. When head fetches fail for most slots,
   cut git load (fewer slots, intake reads), don't add paths.
8. A stale dependency var can silently disable a fast path for days (`LEANFAST_URL`). When a host is retired, grep
   every var/secret/default that names it.

Traps:
- Trap 1: an Actions run keeps the workflow file and env of the commit it was created on. The batch loop created
  before step 2 never had `OMA_CREDIT_BATCH`; the first bulk calls came from the next loop hours later.
- Trap 2: `writer_requested()` treated any `use .. <abs expiry>` as requested without checking the expiry (read in code
  Dec 18; status unverified since).
- Trap 3: `credit_batch.py` turned every send error into "owed" for a whole 30-item chunk and printed nothing; the
  caller ignored its exit. Log the error class per chunk.

## Sources
- `/mnt/project-files/roadmap-10k/batching/`: SWITCHON-ASK.md, STEP2-*, STEP3-ACK, SHADOW-NOGO, SHADOW-READ2,
  PGURL-ANSWER, MERGER-RESTART*, MERGER-166-FAIL, ROLE-USERS, STEP4-GO, READ1-167, READ2-ROLLBACK, STATUS-0910,
  NO-ROLLBACK-1445, RESTART-1446, agent-dec18/ (maintainer agent posts, verbatim).
- Thread "Plan the path to 10k proofs an hour" (Dec 18); memory notes lts-dec18, lts-dec18-0745.
