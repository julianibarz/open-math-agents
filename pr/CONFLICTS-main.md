# site-ordered-dispatch-r3: conflicts with upstream main

**r5 (round 11).** `site-ordered-dispatch-r5` (189e2a98c) = r4 97f34a175 + one commit, on the same base, main 3aef98a6e: 3 + 2 commits above it, with no new merge and no new conflict. Upstream was not fetched again for r5 (it stalls), so a newer main is not checked here. r5's commit also touches `lib/submitcore.ts`, `lib/submitstore.ts` and `app/api/queue/route.ts` (the `noLocal` / `needsLocal` mark), on top of main's versions as they are at 3aef98a6e.

- Base: upstream main **3aef98a6e448a3739e80f8eb93396246b91badea** (`git ls-remote upstream refs/heads/main`, 16:27Z Dec 6). It contains caaef4e8831211b81cea054661b2386e7f60fc0d ("Merge main into the infra merges (#200056, #200340, #202381, #202396)", 1,009 first-parent commits below the head) and 63bac52 (site-second-try), both checked with `git merge-base --is-ancestor`.
- From: `site-ordered-dispatch-r2` 0e755111d = 63bac52 + 12 commits.
- To: `site-ordered-dispatch-r3` = main 3aef98a6e + 3 commits (the 12 squashed):
  1. `[infra] leanfast client` (tools/leanfast.py, tests/test_leanfast_sign.py: new on main, no conflict);
  2. `site claims on the checking server` (the other 11 commits, with the resolutions below);
  3. `the timing log of each server verdict, as the runner's` (new: main's timing logs on the remote path).
- A 3-way merge of each file (base 63bac52, main 3aef98a6e, ours 0e755111d), `git merge-file`. 4 conflict hunks in 3 files; batch-pr.yml and site_lane.sh merged without one.

## What main changed in the files we touch

- `tools/site_batch.sh` (+709 lines): the site's index of main (`--main-sync`, `ms_bounded`, a delta sync before each claim), the queue's purge, `added_index` moved up and generalised, `queue_api` sending the body on stdin, the claim sending `main` (the commit this run fetched), and the timing logs (`check_one` keeps the checker's stderr in `$BC/check.<i>.log`; `log_times` logs its `check times:` line after each verdict).
- `.github/workflows/batch-pr.yml` (+170): the shared open-batch map (`BATCH_MAP_KEEP`, cache restore/save/prune), the lane groups (`run-name`, input `lane`, per-lane concurrency group, `SITE_LANES`, "Start the site lanes", "Start this lane again", `SITE_LANE_END_FILE`).
- `.github/workflows/test.yml`: new steps (purge, main index, prefetch, writer trial).
- `tests/mock_site.py`: the main index state (main_state, main_sync, token_slow, ...), `main` in the request log, an optional threaded server.
- `tools/site_lane.sh`: why the lane stopped (`SITE_LANE_END_FILE`: time, short, halted). Not changed by our branch.

## Conflicts

### 1. tools/site_batch.sh: before the claim (after `time_left "$check_max"`)

- **Main:** the delta sync of the site's index of main (`if [[ ${SITE_MAIN_SYNC:-1} != 0 ]]; then ... ms_bounded delta "$b" ...; time_left "$check_max" || exit 0; fi`), then `rm -f "$BC/renewal.stop"; trap renewal_stop EXIT` and the one renewal loop.
- **Ours:** the remote block: `REMOTE` from `SITE_REMOTE_WAVES` and the three `LEANFAST_*`, `claim_n`, source `tools/site_batch_remote.sh`, the capacity call that sizes the claim (or exits / falls back to local), `rm -f` of the renewal and remote state files, the EXIT trap (`renewal_stop; r_exit` when remote, else `renewal_stop`), and `if (( ! REMOTE )); then` around the original renewal loop.
- **Choice:** both, main's sync first, then ours unchanged. Main's `rm -f "$BC/renewal.stop"; trap renewal_stop EXIT` lines are dropped because ours replaces them with a superset (the same `rm -f` plus the remote files; the same trap plus `r_exit` when remote).
- **Why:** the sync is bounded (SITE_MAIN_SYNC_SECONDS, 60) and re-checks the deadline; the capacity read should be the last thing before the claim so the claim's size matches the server's room at that moment, not 60 s earlier. The sync runs in its own processes (ms_bounded) and sets no trap, so the trap order is unchanged: nothing to cancel on the server before the claim.

### 2. tools/site_batch.sh: the claim

- **Main:** `MAIN_AT=$(... rev-parse refs/batch/main)`; the claim request `{action: "claim", claim, n: ${SITE_BATCH_MAX:-100}} + {main: MAIN_AT}` (the site rejects a proof as filed early only from an index of exactly that commit).
- **Ours:** `else` + the remote path's two renewal loops (the site claim's, the server batches' leases) + `fi`, then the claim with `n: $claim_n`.
- **Choice:** our loops, then main's `MAIN_AT` and request with `--argjson n "$claim_n"`.
- **Why:** `claim_n` is `SITE_BATCH_MAX` (default 100) when the remote path is off, so off mode sends exactly main's request; on, it is the server's room. `main` is independent of where the files are checked.

### 3. .github/workflows/test.yml: the steps after "The site's queue landed by the batch job"

- **Main:** two steps, the queue's purge (tests/test_site_purge.sh) and the site's index of main (tests/mainindex.test.mjs, tests/test_main_sync.sh).
- **Ours:** one step, the remote path (tests/test_site_batch_remote.sh and tests/test_leanfast_sign.py).
- **Choice:** all three, main's first.
- **Why:** independent steps.

### 4. tests/mock_site.py: the docstring and the request log

- **Main:** the docstring lists the main-index state files (main.json, main_files.json, main_state_error, main_drop_answer, main_state_delay, GET /oidc and token_slow); the POST log line adds `main` when the body has it.
- **Ours:** the docstring lists notrecorded, omitrows, renewslow ("this server answers one request at a time"); the POST log line adds `n`, `results` (a report's row count) and `t`.
- **Choice:** one docstring with both lists (main's first, the claim.json sentence extended with ours); one log line with all the fields: ours, then main's `main` when present.
- **Why:** both sides' tests read these fields (`jq` selects on `.action`, `.n`, `.results`, `.t`, `.main`); no test compares a whole line. The server stays single-threaded unless `MOCK_THREADS=1` (main's option), which our `renewslow` note assumes.

## Merged without a conflict, checked by hand

- **.github/workflows/batch-pr.yml.** Our 9 lines (the comment, `LEANFAST_URL`, `LEANFAST_KEY_ID`, `LEANFAST_SECRET`, `SITE_REMOTE_WAVES`, `SITE_REMOTE_ACCEPT`, `SITE_REMOTE_FAULT`) are in the env of the step "Check and land the batch", after `SHARD`. Main's changes are elsewhere: `BATCH_MAP_KEEP` and `SITE_LANES` in the job's env, the map's cache steps, the lane steps, `SITE_LANE_END_FILE` inline in the step's `run`. The same step runs a lane's own run (lane groups: `inputs.lane`, `matrix.shard` = `site-<n>`), so a lane gets our variables as the shards do. No variable is defined twice.
- **tools/site_lane.sh.** Not in our diff. Main's change (write why the lane stopped) is unrelated to the exit codes the remote path adds; exit 7 still falls into "the claim failed: again in SITE_LANE_ERROR_SECONDS".
- **tools/site_batch.sh elsewhere.** `declare` of the claim's arrays, `results`/`report`/`report_wave`, `run_phases`, `plan`, `land_accepted`: main changed none of these lines. Main's `log_times` calls are inside `run_phases` (which our branch wraps in a function), so files checked on the runner on the remote path (check mode, `LOCAL`) log their times as before. `added_index` moved up and takes arguments now; the remote path does not call it.

## The timing logs on the remote path (new commit 3)

Straightforward, so done: `r_times` in tools/site_batch_remote.sh, called after `r_verdict`'s verdict line, logs `<path> (receipt <n>) times: checking server: <...>`, the same shape as main's `log_times` (`<path> (receipt <n>) times: <...>`). The text is the last `check times:` line in the result's `log` (the server runs the commit's own tools/batch_check.sh, whose `check_times` prints it), else the result's `elapsed_ms`; neither, no line. Printable ASCII, 300 characters at most.

Not confirmed: whether the deployed lts-check puts `check times:` in the result's `log`, and whether it sends `elapsed_ms` (tools/leanfast.py's `_result` docstring lists it). If it sends neither, the remote path logs no times line, as before. A file the server accepts and the runner then checks gets both lines (the server's, then the runner's from `log_times`).
