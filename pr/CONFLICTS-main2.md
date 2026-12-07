# site-ordered-dispatch-r8: conflicts with upstream main fb73c46ba

- **Base:** upstream main **fb73c46ba49cd6b6946e64340da52034e78b7d34** (`git ls-remote upstream refs/heads/main`, 00:45Z Dec 7, "Community review: 7 outcomes"). It contains **31f272b03df59875646f8eb1fcddcfc2e5a2ab4a** (#217929, "[infra] batch-pr: a batch's checks end before the run's limit; checks again alone get 30 minutes per batch", 23:47:58Z Dec 6) and **3aef98a6e** (r7's base). Both checked with `git merge-base --is-ancestor` on a commits-only fetch of main (`--filter=tree:0 --depth=500`, scratch repo). 5,856 commits from 3aef98a6e to fb73c46ba, almost all proofs.
- **From:** `site-ordered-dispatch-r7` 59f617336 = 3aef98a6e + 7 commits (ddc9e49ce, f7fc83268, cb9f110c9, 97f34a175, 189e2a98c, 17183356a, 59f617336).
- **To:** `site-ordered-dispatch-r8` = fb73c46ba + the same 7 commits, rebased one by one (no squash), + 1 commit (a test that #217929's deadline run is refused under both switches).
- How: main's commit, its trees and the blobs under `.github/ app/api/ docs/ lib/ tests/ tools/` (plus the root files) fetched into a scratch repo (`--filter=blob:none --depth=1`, sparse checkout), packed into a promisor pack in this repo, fb73c46ba added to `.git/shallow`; `git rebase --onto fb73c46ba 3aef98a6e`. 3 conflict hunks in 3 files, in 3 of the 7 commits; the rest merged cleanly.

## What main changed in the files we touch (3aef98a6e..fb73c46ba)

- `tools/batch_pr.sh`: #217929 (31f272b03): `BATCH_PR_DEADLINE` (the loop passes its end + `BATCH_DEADLINE_AFTER_LOOP` to each batch), no check started that could not end before it (`BATCH_CHECK_MAX`), the checks again alone bounded by `BATCH_ALONE_SECONDS` (1800), a batch with nothing accepted left open or closed as too slow (`TOO_SLOW`, `BATCH_FULL_WINDOW`). Earlier (between 16:27Z and 22:20Z): the credit sweeps moved after the main-index load in the loop; `log_times` also logs a `check tail:` line.
- `tests/test_batch_pr.sh`: #217929's tests (3b, 3c: alone budget, deadline, too slow, leading zeros).
- `tools/batch_check.sh`: GNU time run inside the sandbox around check.sh (`OMA_TEST_STUB_BWRAP`), `check_tail` (the end of the sandbox log when there is no verdict), logged by the worker, `once`, `commit` and the early shard.
- `tests/test_check_times.sh`: the stub bubblewrap plays GNU time; `check tail` cases.
- `tools/site_batch.sh`: `MS_MAX_CALLS` (main_sync's delta call cap); `--main-sync` observes main again before the purge when the sync took `SITE_PURGE_REOBSERVE` (120 s) or more, then a one-call delta sync (`SITE_PURGE_RESYNC_SECONDS`, 90).
- `.github/workflows/batch-pr.yml`: the open-batch map saved by shard 0 and each site lane (per-shard key, `-n<heads>` suffix, "Heads of the restored open-batch map" step, `always()` saves, newest 3 kept), "Start this lane again" moved before the map steps, the loop's shards run with `SITE_CLAIMS_PER_PASS=1`.
- `.github/workflows/backlog.yml`: `PHYSICS_PROPOSALS` dropped from the merger's env.
- `.github/workflows/test.yml`: the purge test moved into the sweep step (run in parallel); the physics step's tests changed.
- Not changed by main: `tools/check.sh`, `tools/site_lane.sh`, `lib/submitstore.ts`, `lib/submitcore.ts`, `app/api/queue/route.ts`, `tests/mock_site.py`, `tests/submit.test.mjs`, `tests/test_site_lane.sh`. New on our side only: `tools/leanfast.py`, `tools/site_batch_remote.sh`, `tests/mock_leanfast.py`, `tests/test_leanfast_sign.py`, `tests/test_site_batch_remote.sh`.
- #217929 itself touches only `tools/batch_pr.sh` and `tests/test_batch_pr.sh` (diff of 31f272b03 against its parent a70c833f6). After it, main changed only `lib/physics-style.ts` among tools/ tests/ lib/ app/api/ .github/.

## Conflicts

### 1. tools/batch_pr.sh: the header's list of optional variables (commit 189e2a98c, round 11)

- **Main (#217929):** `# CHECK (the checker, default this checkout's tools/batch_check.sh), BATCH_PR_DEADLINE and BATCH_ALONE_SECONDS (below).`
- **Ours:** the same line without the deadline variables, then four lines on `SITE_NO_LOCAL_LEAN=1` (no batch is checked on a runner that must never run a submission's Lean: a pull request's run and `--queue` exit 9, the loop skips the batches).
- **Choice:** both: main's line, then our four lines.
- **Why:** comments only, side by side. The code merged cleanly: our refusals (`--queue`, the loop's `(( NOLOCAL )) ||` before the batch loop, the `die ... 9` before anything is read, the `check_one` guard) and #217929's deadline code are in different places.

### 2. tests/test_check_times.sh: the header comment (commit 17183356a, OMA_NO_LOCAL_CHECKS)

- **Main:** the header rewritten for GNU time inside the sandbox and `check tail`.
- **Ours:** main's old header plus "Under OMA_NO_LOCAL_CHECKS=1 both refuse to start."
- **Choice:** main's new header, with our sentence added.
- **Why:** comments only. Our test block (both tools refuse in every mode) merged cleanly at the end of the file and passes against main's new stubs.

### 3. tools/site_batch.sh: two hunks (commit 59f617336, round 12: leading zeros)

- **3a. `main_sync`'s locals and `full_min`.** Main added the local `m` (for `MS_MAX_CALLS`). Ours read `SITE_MAIN_SYNC_FULL_MIN` as decimal (`full_min=$(( 10#$full_min ))`). **Choice:** both (main's `m` in the locals, our `10#`). **Why:** independent.
- **3b. `--main-sync`, before the purge.** Main added the re-observation of main and the one-call delta sync (`SITE_PURGE_REOBSERVE`, `SITE_PURGE_RESYNC_SECONDS`) before `p=${SITE_PURGE_SECONDS:-180}`. Ours made `SITE_PURGE_SECONDS` decimal (`p=$(( 10#$p ))`). **Choice:** main's block unchanged in behaviour, then our `p` line; and, following round 12's rule (Codex 5: every digits-only variable that reaches bash arithmetic is read as decimal), main's two new variables get the same `10#` (`r=$(( 10#$r ))`, `q=$(( 10#$q ))`). **Why:** without it `SITE_PURGE_REOBSERVE=08` would pass the regex and then break `(( ... >= r ))` (octal), the class round 12 closed. Values without a leading zero behave exactly as on main.

## No conflict, checked by hand

- `tools/batch_pr.sh`: #217929 runs Lean only through `check_one` (first checks and the checks again alone). Under `SITE_NO_LOCAL_LEAN` / `OMA_NO_LOCAL_CHECKS` a batch run exits 9 before anything is read (`(( ! NOLOCAL || SAVED || CREDIT_ONLY == 1 )) || die ... 9`), the loop never starts one (so never passes `BATCH_PR_DEADLINE`), and `check_one` dies if reached. New test 18c: a run as the loop starts it (`BATCH_DEFER=1`, `BATCH_PR_DEADLINE`, `BATCH_ALONE_SECONDS`, a fault to retry alone) under each switch: exit 9, the checker never called, nothing commented or landed.
- `tools/batch_check.sh`: main's changes are inside `sandbox()` and the log lines; our refusal (exit 9 at the top, before any mode) covers them. test_check_times' refusal block passes with main's new stubs.
- `.github/workflows/batch-pr.yml`: merged cleanly. Our nolocal step, work-directory/sandbox split, `runs-on` label and guard step, and the `LEANFAST_*` / `SITE_REMOTE_*` env are elsewhere than main's map steps. Main's new steps (restored heads, prune/save under `always()`, drop) and `SITE_CLAIMS_PER_PASS=1` run no Lean. test_site_lane's workflow scanner (no override of either switch, the `runs-on` expressions, the nolocal step) passes on the merged file.
- `.github/workflows/backlog.yml`, `test.yml`: merged cleanly (main dropped `PHYSICS_PROPOSALS`; our rented label and guard step stay; our `site-remote` job and steps stay beside main's moved purge test).
- No new local Lean path elsewhere in main's diff (tools/merger_loop.sh, merger_turn.py, verdict_one.sh, batch_verdicts.sh: verdict pinning and reading only; tools/oma.sh: the contributor's physics client, not a runner path).
