<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZ4oYxG22Dh2KD4ynzoaR5j8)_

## Site queue: reject filed-early proofs at the claim from the main index; hold a proof while its prerequisite waits at the site

**What and why.** 460 of the day's rejections were "filed before prerequisite". The lane claimed each one only to reject it. The door cannot refuse these: the index lags main by up to one sync, so a proof sent right after its statement merged would be refused wrongly. This PR handles them at the claim instead.

**The rule** (the owner's filed-early rule, tools/site_batch.sh / verdict_one.sh). A new proof received before its statement (or, for a step, its reduction) was on main is rejected for good. The exceptions: its prerequisite came in the same submission, or its own path is on main (a replacement). At each claim (`prereqHold`, run before the claim id is recorded):
- **Rejected** (no claim spent): a queued proof that was never claimed, which the index shows was filed early (the prerequisite's `added_at` is later than the proof's `received_at`, in whole seconds, like the job's `t > AT`). This happens only when the claim names the commit of main the job fetched (`POST /api/queue claim {main}`; `tools/site_batch.sh` sends `refs/batch/main`) and the index is complete, fresh and at exactly that commit. Otherwise the job decides.
  - At most 200 rejections a claim, in ONE batch of set-based UPDATEs (50 seqs each). Each UPDATE checks every condition again under `MAIN_GEN_GUARD` (the snapshot's generation) and the commit.
  - If any row did not change, nothing is held for that claim.
- **Held** (not handed out; the rest of its submission is): a queued proof with no keep whose prerequisite is not on main by its receipt time, but waits at the site from another submission (queued, claimed, or landed and not yet in the index).
  - At most `PREREQ_HOLD_MAX_HOURS` (72, under `KEEP_MAX_HOURS`).
  - A held proof never keeps a later submission's receipt of the same path waiting.
  - The hold condition is a static predicate with bound parameters (`?6` window start, `?7` generation, guarded by `MAIN_GEN_GUARD`). It is applied only while a statement or reduction is outstanding or landed within the window.
- **On main** means a `main_files` row of the current load (`load_gen` = `main_sync.load_gen`). This applies everywhere the rule reads `main_files`: the prerequisite's `added_at`, the replacement exemption, the UPDATE's re-check, and both tests in the hold predicate.

Code:
- `claim()` gets one appended condition and the `main` option.
- New table `sub_prereq`, filled by a bounded backfill (UNION ALL over `sub_queue_state`).
- New partial index `sub_queue_landed`.
- `lib/prereq.ts` `prerequisiteOf` is checked against `batch_lib.sh prerequisite_of`.
- `prerequisiteOf` and `MAIN_GEN_GUARD` reach the store through `lib/submitenv.ts` (`PrereqHoldDeps`).
- GET /api/submit gets a `held` entry describing the hold.

**Fail-open.** `prereqHold` never throws. Nothing is held or rejected when the index is missing, stale, mid-sync, changing or unreadable, when any read or write fails, or when the store was built without the deps. The existing `submit.test.mjs` claim tests run that way and are unchanged. A retried claim gets its files. The batch job's checks are unchanged.

**Stack.** Base: PR 1 (`dedupe-1-main-index`). Independent of PR 2. `dedupe-all` is 2 + 3 merged. Note: this touches `claim()` with one appended condition. Another thread is changing `claim()` (fair share), so expect a small conflict there.

**Tests:**
- `tests/prereqhold.test.mjs` (new, added to CI): 13/13 pass. Covers:
  - held then rejected, held with the prerequisite rejected, and the not-held cases;
  - a stale index, and a lagging index with the replacement on the job's main;
  - an index reset between the read and the write;
  - kept proofs and the hold's limit;
  - maintenance errors, with a retried claim getting its files;
  - siblings of a held receipt, and bounded set-based rejection;
  - a `main_files` row of another load never taken for main (prerequisite, exemption and both hold tests);
  - the `prerequisiteOf` cross-check with bash.
- `tests/submit.test.mjs`: 70/70 pass
- `tests/mainindex.test.mjs`: 12/12 pass
- `tests/test_main_sync.sh`: all pass
- `tests/test_batch_pr.sh`: all pass
- `tests/test_oma_batch.sh`: 89 pass
- `tests/test_oma.sh`: 136 pass
- `tests/test_site_batch.sh`: only the 2 known "tree-less sweep" failures that the base commit also has (the claim now carries `main`)

## Speed-up


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqeHKp8vfqpB691iPE6
