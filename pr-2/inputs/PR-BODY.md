<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZ4oYxG22Dh2KD4ynzoaR5j8)_

## Site: hint at files already on main at the door, and purge them from the queue once the batch job confirms them

**What and why.** 880 of the day's site rejections were "already on main" and 152 were "already proved" (the replacement was not shorter). Each one took a lane claim and pre-check time only to be rejected. With this PR, the batch job's background `--main-sync` purges such receipts from the queue before any claim, and the door tells the sender at once. The site's copy of main never decides anything by itself: the door refuses nothing on it (it only hints), and a purge rejects only what the batch job confirmed on main as it fetched it.

- **Door** (`lib/submitcore.ts` `mainHints`, called from `receipt()` once the receipts are stored): every file is receipted exactly as before this PR. The answer carries advisory `mainHints: [{path, reason, mainCommit}]` for receipted files that one snapshot of the site's index (`freshMainSnapshot`, at most `MAIN_INDEX_MAX_AGE_MS` old; the Worker variable can override the 30-minute window) says cannot land: `already_on_main` or `not_shorter`. Nothing is stored for a hint. The PROTOCOL text (GET /api/submit, new `mainHints` key) says it is advisory. A co-submitted {statement, proof} or {reduction, proof} always stays together.
- **Queue purge, confirmed by the batch job** (`lib/mainpurge.ts`, `lib/submitstore.ts` `purgeCandidates` / `purgeConfirm`, `tools/site_batch.sh` `purge_run`). Two new queue actions, for the batch workflow's OIDC token only and behind the same strict live / restore-guard / high-water gate:
  - `purge_candidates {paths?}` offers at most 200 receipts that the site's copy of main says cannot land: seq, path, gitBlob, the candidate's `normLen` for a proof that differs, and a guessed reason. It looks first at the receipts at the paths named, then at the **tail** (receipts received since the last purge, which includes every hinted receipt, so a hinted file is a candidate at the next purge), then at a sweep of the queue. It writes nothing. It returns the next places of its two cursors (`cursor`, `tail`), and `tailDone`: whether the tail was drained.
  - `purge_confirm {commit?, observedAt?, confirmed, cursor?, tail?}` takes at most 200 receipts the job confirmed. It rejects them through the lane's rejection path (state rejected, a reason naming the job's commit, path claim released, no credit). The same transaction stores the offer's cursors. Each UPDATE checks again that the receipt is still as offered. `commit` and `observedAt` are required with any confirmation. A round whose confirmations are lost moves no cursor.
  - The job runs it only in `site_batch.sh --main-sync`, after the sync: in the background, never waited for by a claim, within `SITE_PURGE_SECONDS` (180) and `SITE_DEADLINE`. `SITE_PURGE=0` turns it off. `purge_bounded` stops it the way PR 1's `ms_bounded` stops a sync. It runs in a subshell without fd 9 (the `--main-sync` lock), with its own deadline 6 s before the end of its budget. Its git calls go through `run_grp` (KILL 2 s after TERM), whose trap stops its groups if it is stopped itself. At the end, PR 1's shared `kill_bounded` stops every process and every process group under it, a leader-less one too: TERM, a real grace, then KILL. No git helper of the purge outlives it, and none keeps the lock from the next `--main-sync`. After the first offer it fetches origin's main (`SYNC_FETCH`, into `refs/batch/main-purge` of `--main-sync`'s own git dir: no lock or ref in the checkout) and judges each candidate on that tree, as it judges a claimed file. It confirms a regular file with the same blob, a statement or reduction at the path (`already_on_main`), or a proof there whose length, measured with `tools/prooflen.py` from main's blob, the candidate is not shorter than (`not_shorter`, both lengths sent). It runs up to `SITE_PURGE_ROUNDS` (5) rounds, until the sweep's cursor is back at 0 and the tail is drained (`tailDone`). A round starts only with at least 20 s left, and a proof is judged only with at least 15 s left. Each read of main's blob gets its time afresh and always leaves 10 s for the round's `purge_confirm`; its stdin is `/dev/null`, never the candidate list being read. A round cut short sends what it confirmed without the cursors, and so does a round whose proof could not be judged in time (a blob read stopped at its time), so a cursor never moves past an unjudged proof. The first round names the paths main added or changed since the last purge (`oma-purge-last`, kept in that git dir and moved only once that round was confirmed whole). The diff is capped at 500 paths by awk from a file, so pipefail cannot empty it.
- **tools/oma.sh**: a hinted file is a receipted file, kept like any other (`sent.tsv`, leases, no pull request in live mode, in the pull request in shadow mode). The hint is printed ("the site expects <file> to be rejected: already on main …") only when upstream main, fetched AFTER the site answered (`refs/oma/confirm-main`, deleted afterwards), confirms it. That means one of: the same blob at the path; a statement or reduction at the path; or a differing proof that is the very blob the site judged against (only for `not_shorter`) or that `tools/prooflen.py` explicitly answers `not_shorter` for. Otherwise nothing is printed. In live mode the hint step runs only after the receipted files' bookkeeping is written (`sent.tsv`, `sending.tsv`, the leases released). The whole step (the confirmation fetch and the blobs `site_hints` reads, which a partial clone fetches lazily) runs in a process group of its own, bounded by `OMA_HINT_SECONDS` (60). Its output goes to a file, printed only if the step ended in time, so a helper left behind never holds the caller's stdout open. However the step ends (in time, at the deadline, or its leader gone early while a helper lives on), its group is stopped whole: TERM, up to 2 s, then KILL; the same when the send is interrupted. Temporary files of a step stopped by KILL are removed by the next one. A hung or stopped hint step never makes a receipted file eligible for another POST.
- `normLen` and `isShorter` come from `lib/mainindex.ts` (PR 1) and are passed in. No copy of the 5%/20-character rule remains.

**The rule** (batch_check.sh / site_batch.sh, same meaning):
- `already_on_main`: the path is on main with the same bytes, or the path is a statement or reduction (those are never replaced).
- `not_shorter`: a proof is on main at the path, and the new one is not at least 5% and 20 characters shorter by prooflen.py's length.
- A shorter proof is let through as a replacement.
- "On main" means a `main_files` row of the current load (`load_gen` = `main_sync.load_gen`). Rows kept from other loads are provenance only.

**Fail-open.** No hint and no purge when there is no fresh index, the path is not in the index, the length of main's proof is unknown, or a read fails.

The purge:
- The site offers candidates only from a snapshot at most 5 minutes old (`PURGE_MAX_AGE_MS`, or `MAIN_INDEX_MAX_AGE_MS` if shorter), and only receipts received by the time that main was observed. At the first later receipt, the sweep returns to 0 and the tail waits; neither skips anything.
- It never offers or rejects:
  - any receipt a claim ever held (`sub_claim_files`) or whose lease ever lapsed (`sub_lapses`);
  - one with a sign of an earlier claim (attempts, a reason, a retry time, a keep);
  - a statement or reduction while any other receipt of its submission is still queued, claimed or quarantined, since it may be a prerequisite still needed.

  Each is checked again in the confirmation's UPDATE, with the same path and `received_at` no later than the job's `observedAt`.
- The job confirms nothing when main cannot be fetched, its tree cannot be read, a blob cannot be read in time, a length is unknown, or the site's answer is malformed. A path no longer on main (removed upstream after the site's copy was synced) or a proof main lengthened since is never confirmed. Any failure leaves the receipts queued for a claim to decide.
- It runs only while the site is live, the restore guard is open, and D1's last receipt is at its high-water mark. Each is read afresh by strict readers, so an unreadable KV is never taken for an absent key; any doubt means no purge.
- It is bounded:
  - at most 200 candidates and 200 rejections a call;
  - 2,000 receipts scanned: the named paths (their newest 16 receipts each, read by receipt number through `sub_receipts_path` first, then by primary key), then the tail (half the rest) and the sweep window, both reading at most their budget of queue ids from `sub_queue_state (state, seq)`;
  - proof bodies are read only when needed, in batches of at most 2 MB and 8 MB a call; a body larger than the budget is left alone, never a stop;
  - the sweep's cursor never moves back.

**Stack.** Base: PR 1 (`dedupe-1-main-index`). Independent of PR 3. `dedupe-all` (2 + 3) merges cleanly except the `lib/submitenv.ts` imports. Both PRs define the same `mainIndexMaxAgeMs()` (identical text), so the claim's rule, the door and the purge use the same window.

**Tests:**
- `tests/submit.test.mjs`: 99/99 pass. New tests cover:
  - the door: every file receipted with its hints; hints fail open; earlier receipts keep their answers; {statement, proof} and {reduction, proof} co-submissions stay together; the copy of main read once, after the receipts;
  - a D1 regression where upstream changed with the copy at the same commit and generation: every file is receipted with its hint, the tail offers the hinted receipts at once, and the job's fresh main confirms only what is still dead;
  - the tail waiting at the observation; a tail cut by its share of the scan reported as not drained (`tailDone` false) while the sweep's cursor is back at 0; cursors stored only with a confirmation;
  - the purge's offer and confirmation, the co-submission rule, the gate with the strict readers, the observation window and 5-minute limit, budgets and body reads;
  - query plans, never-claimed/never-lapsed/legacy exclusion, and a `main_files` row of another load never taken for main.
- `tests/mainindex.test.mjs`: 17/17 pass. These are PR 1's 16 plus the purge routes: OIDC, body validation including cursors, the gate, the offer writing nothing, and the confirmation storing the cursors.
- `tests/test_site_purge.sh` (new, added to CI): all 32 pass. It runs the job's side against a local origin, a blob-less clone and a mock site:
  - only what main as fetched after the offer confirms is sent;
  - each confirmation carries its offer's cursors; none are sent when the time runs out while judging, or when the last proof's blob read runs out of time;
  - a lost round names the same paths again;
  - more than 500 changed paths are capped, never emptied;
  - no round starts with under 20 s left;
  - rounds go on while the tail is not drained;
  - a purge fetch whose leader ends on TERM while its helper ignores TERM, at its own time in a real `--main-sync` and at `purge_bounded`'s deadline with the lock held: nothing left, the lock free, the next `--main-sync` takes it;
  - plus the round-4 cases.
- `tests/test_oma_batch.sh`: 111 pass, 0 fail. The hint tests cover:
  - hinted files receipted and in `sent.tsv`, in live mode and in a shadow-mode site;
  - hints printed only when confirmed after the answer;
  - nothing printed for stale hints, for upstream changing during the POST, or when the confirmation's fetch fails;
  - the `not_shorter`-only shortcut;
  - a hung confirmation fetch and a hung lazy blob read (each with a helper that ignores TERM), a confirmation fetch and a lazy blob read that exit at once, leaving a TERM-ignoring helper with stdout open; and a send interrupted during the step: bounded, nothing left running, the bookkeeping done before it, the batch lock free, and the next send POSTs nothing again; stale temporary files removed.
- `tests/test_oma.sh`: 136 pass, 0 fail.
- `tests/test_main_sync.sh` and `tests/test_batch_pr.sh`: pass.
- `tests/test_site_batch.sh`: only the 2 known "tree-less sweep" failures, which the base commit also has.

## Speed-up


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqeHKp8vfqpB691iPE6
