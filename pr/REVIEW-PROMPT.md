# Review request: site claims on the remote checking server (branch `site-ordered-dispatch`)

You are one of two independent reviewers (Codex, Antigravity). Review statically. Do not trust the PR text: check every claim against the code.

## What to read
- `PR-BODY.md` (this folder): the intent, the modes, and the known limits.
- `site-ordered-dispatch.patch` (this folder): the full diff against `b90113a` (branch `site-second-try`, already reviewed LGTM). If you have the repo, use `git diff b90113a site-ordered-dispatch` on julianibarz/open-math-agents.
- Context, read-only:
  - `tools/site_batch.sh` as a whole, with `tools/batch_lib.sh` (`prerequisite_of`, `flagged_on`, `gap_wait_for`) and `lib/submitstore.ts` (`report`, `keep`, the `defer`/`slow` handling).
  - The server: lts-api `src/main.rs`, branch `lts-api-queue-r` (POST `/v1/batches`, events, lease, 429, capacity), and `deploy/lts-check` (what "accepted" / "rejected" / "fault" mean; `env_commit`).

## What the change must keep
- **Off means unchanged.** Without `SITE_REMOTE_WAVES=1` and all three `LEANFAST_*`, the run is byte-for-byte the b90113a behaviour, including the wrapping of the phase loop and the landing block into `run_phases` / `land_accepted`. Look for anything that now runs in a different order, a `declare` that became function-local, or a variable reset that changed.
- **Filing order.** An earlier open PR or batch from another author goes first. Filed-early proofs are rejected. The same path in two receipts: the earlier wins. In particular, can a proof land in `land` mode on the strength of a server check against a main newer than START, when its statement was not on START?
- **Prerequisites.** No proof lands on a statement other than the one it was checked against. Check the dependents sent in a later round on `MERGED`, and `plan()`'s `changed` / `own-landed` logic across several waves.
- **Receipts and reports.** Every claimed file gets exactly one final outcome (landed / rejected / defer / fault). Look for files that are never reported, reported twice with different outcomes, or reported as `fault` by accident: `results()` with `REPORTED`, `report_wave`, the final `report`, and the die paths.
- **Credit.** Credit holds and the sweep are unchanged. Every landed file is credited once, including those landed in a wave.
- **Leases.** The site claim's lease (the renewal loop, `held` before each push), and the server batch's `lease_s`: is it renewed during a long landing wave, cancelled at the end, and never left holding server slots?
- **Landing.** Check `land_accepted` called several times: push budget (`SITE_PUSH_MAX`), `stop` / `lapsed`, `Q` / `S` / `PENDING` resets, `took_late`, the ALONE / KEEP bookkeeping, and the "never pushed alone" deferrals at the end of each call.
- **Second tries.** A server `timed_out` counts like a local timeout (`slow`, then rejected). Nothing is re-run alone on the remote path. 429, unreachable and other non-timeout faults use no try. Is every "no try used" path bounded, or say why not?

## Look especially for
- **Races.** The background renewal loop reading `$BC/remote.batches` while it is written and removed. Event polling versus wave landing. A POST retried after a lost answer (`client_batch_id`). Two lanes sizing claims to the same `room`.
- **Failure modes.** The server down mid-claim. A 404 for a batch. Events that come back out of order or duplicated. A malformed result (base64 / JSON). `env_commit` missing, older, or not fetchable. The run's deadline (`SITE_DEADLINE`, `SITE_REMOTE_TAIL`) hit while files are in flight or a wave is pushing.
- **Bash pitfalls.** Dynamic scoping: `local i` in `remote_checks` versus the global `i` that `land_accepted` / `plan` use. Subshells that lose array writes. `set -u` on unset associative entries. Arithmetic on empty strings. `@tsv` / `read` splitting.
- **Mode semantics.** In `check` mode, is every server-accepted file really checked on the runner? Are stragglers handed to the runner rather than looped? In `land` mode, can a status-M (shorter proof) file or a file with a `sorry` warning land unchecked?
- **Signing.** Does `tools/leanfast.py call()` sign exactly what lts-api `authenticate()` verifies: the full target with its query, and the body bytes (`{}` for renew, empty for GET / DELETE)?

## Answer format
List findings by severity (blocker / major / minor / nit). For each, give `file:line` (in the patched files), what goes wrong, a concrete scenario, and a fix. Then say which tests you would add.

End with exactly one verdict line, then the list it refers to:

```
VERDICT: LGTM
```
or
```
VERDICT: CHANGES
- <finding 1, file:line>
- <finding 2, file:line>
```
