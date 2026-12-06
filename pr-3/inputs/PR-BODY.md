<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZ4oYxG22Dh2KD4ynzoaR5j8)_

## Site queue: reject filed-early proofs at the claim from the main index; hold a proof while its prerequisite waits at the site

**What and why.** 460 of the day's rejections were "filed before prerequisite". The lane claimed each one only to reject it. The door cannot refuse these: the index lags main by up to one sync, so a proof sent right after its statement merged would be refused wrongly. This PR handles them at the claim instead.

**The rule** (the owner's filed-early rule, tools/site_batch.sh / verdict_one.sh). A new proof received before its statement (or, for a step, its reduction) was on main is rejected for good. The exceptions: its prerequisite came in the same submission, or its own path is on main (a replacement). At each claim (`prereqHold`, run before the claim id is recorded):
- **Rejected** (no claim spent): a queued proof that was never claimed, which the index shows was filed early (the prerequisite's `added_at` is known and later than the proof's `received_at`, in whole seconds, like the job's `t > AT`). An unknown first addition (`added_at` null, PR 1) never rejects. This happens only when the claim names the commit of main the job fetched (`POST /api/queue claim {main}`; `tools/site_batch.sh` sends `refs/batch/main`) and the index is complete, fresh and at exactly that commit. Otherwise the job decides.
  - Candidates come from a 500-row window of `sub_prereq` that rotates across claims (keyset cursor), so a claim never scans the backlog; the job rejects what is outside the window at its own check.
  - At most 200 rejections a claim, in ONE batch of set-based UPDATEs (50 seqs each). Each UPDATE checks every condition again under `MAIN_GEN_GUARD` (the snapshot's generation) and the commit.
  - If any row did not change, nothing is held for that claim.
- **Held** (not handed out; the rest of its submission is): a queued proof, never claimed, with no keep, whose prerequisite is not on main at all in the index (known `added_at` or not: once it is on main, the index or the job decides), but waits at the site from another submission received before the proof (queued, claimed, or landed and not yet in the index).
  - At most `PREREQ_HOLD_MAX_HOURS` (72, under `KEEP_MAX_HOURS`).
  - A held proof keeps its place in the same-path order: a later receipt of its path waits behind it, its own submission's other files do not. Only earlier waiting receipts count, so every wait points to an earlier receipt and no cycle is possible.
  - The hold condition is a static predicate with explicit bound positions (window start, generation, guarded by `MAIN_GEN_GUARD`). It is applied only while a statement or reduction is outstanding, or landed within the window and not yet in the index (the newest and the oldest 500 rows of the new `sub_prereq_wait`).
  - Each lookup is bounded: a proof's wait test reads only the newest 8 earlier receipts of its prerequisite's path (`PREREQ_HOLD_PROBE`), before any state filter. If none of them still waits, the proof is not held (fail open: the job decides).
  - A proof whose prerequisite came in its own submission gets no `sub_prereq` row at all (found at insert by the submission's seq range and `sub_receipts_path`).
  - If a statement carrying the hold fails, it runs again without it for the rest of the claim (files already acquired stay acquired). The acquisition takes only the seqs the selection budgeted, so a hold that vanishes mid-claim never overshoots the budget.
- **On main** means a `main_files` row of the current load (`load_gen` = `main_sync.load_gen`). This applies everywhere the rule reads `main_files`: the prerequisite's `added_at`, the replacement exemption, the UPDATE's re-check, and both tests in the hold predicate. The rejection additionally requires `added_at IS NOT NULL`; the hold tests membership only (a row with a null `added_at` counts as on main, never as "not on main").

Code:
- `claim()` gets the `main` option, and its eligibility test is split in two: the file's own tests (`rowClaimable`, in WHERE) and the submission's (`subReady`, in HAVING of the candidate SELECT and as an uncorrelated subquery of the acquisition UPDATE), so the submission-level test runs once a submission, not once a file. The set of files selected is unchanged.
- New tables `sub_prereq` and `sub_prereq_wait` (index `(path, seq)`), filled by a bounded backfill (UNION ALL over `sub_queue_state`) and cleaned by rotating 500-row windows (cursors in `sub_meta`).
- A repeated claim id returns what it holds before any of the rule's maintenance runs.
- `lib/prereq.ts` `prerequisiteOf` is checked against `batch_lib.sh prerequisite_of`.
- `prerequisiteOf`, `MAIN_GEN_GUARD` and `mainIndexMaxAgeMs()` (the Worker's `MAIN_INDEX_MAX_AGE_MS`, the same function as PR 2's) reach the store through `lib/submitenv.ts` (`PrereqHoldDeps`).
- GET /api/submit gets a `held` entry describing the hold.

**Fail-open.** `prereqHold` never throws. Nothing is held or rejected when the index is missing, stale, mid-sync, changing or unreadable, when any read or write fails, or when the store was built without the deps. The existing `submit.test.mjs` claim tests run that way and are unchanged. A retried claim gets its files. The batch job's checks are unchanged.

**Stack.** Base: PR 1 (`dedupe-1-main-index`). Independent of PR 2. `dedupe-all` is 2 + 3 merged (only the `lib/submitenv.ts` imports conflict). Note: this touches `claim()` (its eligibility test split in two, one appended condition). Another thread is changing `claim()` (fair share), so expect a small conflict there.

**Tests:**
- `tests/prereqhold.test.mjs` (new, added to CI): 24/24 pass. Covers:
  - held then rejected, held with the prerequisite rejected, and the not-held cases;
  - a stale index, and a lagging index with the replacement on the job's main;
  - an index reset between the read and the write;
  - kept proofs and the hold's limit;
  - maintenance errors, with a retried claim getting its files;
  - siblings of a held receipt, and bounded set-based rejection;
  - a `main_files` row of another load never taken for main (prerequisite, exemption and both hold tests);
  - unknown first additions through the real `mainSync` (a net-zero add/delete between deltas: neither held nor rejected);
  - faults at the hold's SELECT and UPDATEs, with retries returning the same files;
  - holds vanishing between selection and acquisition (budget kept);
  - same-path order with a held proof, and a proof once claimed never held;
  - bounded maintenance on a large backlog (rotating windows, query plans, a repeated claim id running no maintenance);
  - query plans with the hold active (no scan of a hold table, the probe's LIMIT, the submission test once a submission), overlapping 200-file held submissions (under 50 ms a claim), many decided receipts on one prerequisite path, and the probe's bound;
  - the `prerequisiteOf` cross-check with bash.
- `tests/submit.test.mjs`: 70/70 pass
- `tests/mainindex.test.mjs`: 13/13 pass
- `tests/test_main_sync.sh`: all pass
- `tests/test_batch_pr.sh`: all pass
- `tests/test_oma_batch.sh`: 89 pass
- `tests/test_oma.sh`: 136 pass
- `tests/test_site_batch.sh`: only the 2 known "tree-less sweep" failures that the base commit also has (the claim now carries `main`)

## Speed-up


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqeHKp8vfqpB691iPE6
