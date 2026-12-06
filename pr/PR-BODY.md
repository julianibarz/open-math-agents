<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZHDkb89S5C8BsaicQGq6jd7)_

## Site claims: a timed-out check gets its second try in a later claim, not alone in this one

**Problem.** In a site claim, each check phase waits for its slowest file (`tools/check.sh` stops Lean at 30 min). After the phase, every file that timed out, ran out of memory or faulted is checked again, alone, one at a time. So one straggler holds every other file of the claim for up to another 30 min before anything lands.

On the site lane, Dec 4-5 (12 job logs, 116 claims, 2,545 claim-minutes), there were 87 of these solo re-checks, taking 360 min = **14% of claim time**. They landed nothing: 73 ended "no verdict (exit 124)", 3 "timeout", 0 accepted.

**Change.**
- **Timeouts.** "Timeout" here means only check.sh's own `timeout: ` reason, matched from its start, so no file name or Lean message can match it. On a file's first timeout, the file goes back to the queue as a `defer` with `slow: true`. It keeps its receipt and place, and is retried in 10 min (`SITE_SECOND_TRY_SECONDS`, minimum 60). The site counts this in a new table `sub_slow` (seq, n, f, at), written in the same D1 batch as the release and only while this claim holds the file. A deferral for another reason does not erase the count. The claim answer gives `slow` back.
- **Runner failures** (review note from Guillaume). A whole-reason "checker produced no verdict (exit N)" or "the checker printed no verdict" is the runner's failure, not the file's: on the site lane these usually came after about 2 min, far from any limit. Such a file goes back as a `defer` with `runnerFault: true`, which spends no attempt and is counted in `sub_slow.f`, given back as `runnerFaults`. After 3 of these (`SITE_RUNNER_FAULTS`) it is reported as a normal fault, so flaky runners cannot loop a file forever, and a few transient runner failures no longer use up a valid file's attempts (it still has its 5 counted ones after the 3 refunds).
- **Other faults** are reported as `fault`, out of memory included. The site already puts faults back and rejects a file at `MAX_ATTEMPTS` (5). The claim answer now also gives `attempts`.
- **Clearing the counts** (review note from Guillaume). A file with `slow` or `runnerFaults` that passes a check but goes back for another reason (a push that did not happen, the deadline) reports `slowPassed: true`, which deletes its `sub_slow` row in the same batch. A later timeout is then a first one again, and the 3 runner-failure refunds count per stretch without a pass, not for life. This also happens with `SITE_SECOND_TRY=0`, so stale counts never outlive a pass. A file that lands leaves an unused row; it is never claimed again. With no pass in between, at default settings, a file gets at most 9 checks: 3 refunded runner failures, 1 refunded first timeout and 5 counted faults.
- **One check alone per claim.** A file is owed a check alone when it has `slow >= 1` (its second try) or is on its last attempt (`attempts >= MAX_ATTEMPTS`). That second case means a fault caused by sharing the runner never ends a file that was never checked alone. The turn goes to the oldest receipt owed one, or, walking up its chain of undecided prerequisites in the claim (past files not owed one), to the deepest one that is owed one. Manifests sort by path, so a proof's receipt comes before its statement's, and its statement must be checked first. Blocked files are deferred before the turn is picked, through whole chains: one shared fixpoint, also run before each phase. That file is checked alone, before the rest of its phase, and its verdict stands.
  - A second timeout is rejected: `timeout: checked alone, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; make it faster and send it again (…)`.
  - Any other file owed a check alone goes back, uncounted, for a later claim, so no claim stalls twice.
  - If the run's deadline is too near for that check, the file goes back as today ("the run's deadline came before this file was checked"), never reported as a fault.
- **Prerequisites.** A file whose statement or reduction in this claim was deferred or faulted waits too, through whole chains. Before, it was checked on a tip without its prerequisite and rejected.
- **What the submitter sees.** While a receipt has `slow >= 1` and is queued, `/r/<seq>` and `/api/submissions/<id>` show a fixed note: `waiting for a check alone: a check of it ran over its time limit`. It has no diagnostics or claim ids. The final rejection reason shows as before.

**Rollout / compatibility.** The script uses all of this only when every file in the claim answer carries a numeric `slow`, `attempts` and `runnerFaults`. Until this Worker is deployed, or with `SITE_SECOND_TRY=0`, it keeps today's alone-retry, so merge and deploy order do not matter. `sub_slow` is a new table (`CREATE TABLE IF NOT EXISTS`); no existing table changes. A preview or staging D1 that ran an earlier commit of this branch has `sub_slow` without the `f` column: drop that table there before deploying (production never had it). `[batch]` PRs (`tools/batch_pr.sh`) are unchanged: their files have no queue to go back to.

**Known limits.**
- The write is atomic per receipt, not per whole report. If a claim's report is lost, its slow and runner-failure flags are lost too, and a file can get extra tries. The lease-lapse limits still bound this.
- A reduction whose own prerequisite is another reduction in the same claim is checked against the phase's starting tip, as before.

**Expected speed-up.** About 1.09-1.16x site-lane throughput alone: it saves 8-14% of claim time (the 14% solo time minus the cost of the later re-checks). Cumulative with the PRs already posted (lane groups #200340, shared open-batch map #200056, timing logs): about **1.4-1.8x**, roughly 65-83 landed files/h against ~46/h today. Estimates from the Dec 4-5 site-lane logs; arrivals are still ~645/h.

**Reviews.** Eight rounds of independent static review (OpenAI Codex and Google Antigravity). Every finding was fixed or is listed above. In the last round both found no code issue (Antigravity LGTM; Codex asked only for these description fixes, now made).

**Related.** Metavert's approved 5-min per-file cap, when it lands, sets a lower limit. This change keys on check.sh's `timeout: ` reason, so it applies to whatever the cap is.

**Tests.**
- `tests/test_site_batch.sh` case 13:
  - First timeout: defer with `slow`, its proof waits, the other files land, nothing re-checked alone, retryAt about 10 min.
  - OOM and other faults are reported as faults; a proof of a faulted statement waits.
  - exit 124 and an empty checker output: defer with `runnerFault`; on the 4th, a fault; `SITE_RUNNER_FAULTS=08` reads as eight; no `runnerFaults` in the claim: the old path.
  - A file with counts that passes and goes back sends `slowPassed` (also runner failures only, and with `SITE_SECOND_TRY=0`); one that lands does not.
  - A rejection whose text says "memory"/"timed out"/"killed" stays rejected.
  - Second try: checked alone and before the others; a second timeout is rejected and not deferred again; one that passes lands.
  - Two owed in one claim: the oldest is checked, the other waits. The real manifest order (proof receipt first) gives no deadlock, including a proof → reduction → statement chain where only the proof and the statement are owed one (mutation-checked). A newer slow statement does not displace an older slow proof.
  - On the last attempt: checked alone, first.
  - A malformed `slow` or `attempts`, an old site, or `SITE_SECOND_TRY=0`: the old alone-retry.
- `tests/submit.test.mjs`: `slow`/`attempts`/`runnerFaults` in claims; `slow`, `runnerFault` and `slowPassed` accepted only as `true` on a deferral; each counter adds to the row and keeps the other; `slowPassed` clears both; a runner failure spends no attempt; none of them change anything from a claim that does not hold the file; counted once with the release; a repeated report is a no-op; survives a later deferral; fixed note on a queued receipt; rejection reason after. 71/71 pass.
- The full `tests/test_site_batch.sh` passes except its two "tree-less sweep" checks, which fail the same way on unchanged main in our environment (git 2.43 lazy fetch).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqewy1c6x1n9wV2ejQa
