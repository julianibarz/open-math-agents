<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZ4oYxG22Dh2KD4ynzoaR5j8)_

## Site: an index of main for submit-time dedupe (main_files, main_sync)

**What and why.** About 1,500 of the site's 1,586 daily rejections are files that could be known dead before a lane claim: already on main, not a shorter proof, or filed before their prerequisite. The site can only refuse or hold them if it knows what is on main. This PR gives it that: a copy of main's file index in D1, kept up to date by the batch job. It refuses nothing by itself. The PRs stacked on it use it.

- D1 tables `main_files` (path, blob, norm_len, added_at, load_gen) and `main_sync` (commit, synced_at, observed_at, gen, load_gen, pending, pending_at, sync_id, seq).
- Store: `mainSnapshot(paths, now, maxAgeMs?)` reads the record and the paths' rows in ONE `db.batch` (at most 500 paths a statement, `json_each`). It never throws and returns null when the index cannot be used. `mainSync(request, now)` applies one chunk in one transaction. `mainIndex` and `mainSyncState` read metadata.
- `lib/mainindex.ts`: `freshMainSnapshot` (the fail-open wrapper), `freshMainIndex` (metadata only), `MAIN_GEN_GUARD` (a SQL condition for writes that act on index evidence), `normLen`, `stripLean` and `isShorter` (matching tools/prooflen.py exactly), and main_sync body validation.
- `POST /api/queue {action: "main_sync"}` sends one chunk of a sync (at most 2,000 entries). `POST {action: "main_state"}` reads the record. Both need the batch workflow's OIDC token. `GET /api/queue` no longer shows anything of the index.
- Batch job: `tools/main_sync.py` plans a delta or a full load from the trees. `tools/site_batch.sh` sends deltas before a claim, within `SITE_MAIN_SYNC_SECONDS` (60) and `SITE_DEADLINE`. Full loads run only in the new `site_batch.sh --main-sync`, which `batch_pr.sh` runs with the sweeps. `SITE_MAIN_SYNC=0` turns it off.

**The rule.**
- **Chunks.** Each chunk carries the job's `syncId` and its number `seq`. Chunk k applies only after chunk k-1 of the same sync. A delta's first chunk applies only from the recorded commit. A full load's first chunk applies only when there is no record, when the record is the one the job read (`expect`), or when the sync in progress is stale (15 min). A chunk that was already applied answers `ok` again without writing. The last chunk publishes the index.
- **Generations.** `gen` goes up when a reset starts and at every publish that may change the index. It does not move on a plain confirmation of the same commit. A write guarded by `MAIN_GEN_GUARD` at a snapshot's `gen` writes nothing if the index changed since that read.
- **Membership by load.** A `main_files` row is on main only if its `load_gen` equals `main_sync.load_gen`. A reset starts a new load in O(1) and writes no rows. A removed path keeps its row (and its first `added_at`) but leaves the index.
- **Provenance.** `added_at` is the oldest first-parent addition. Full loads compute it over the whole history and also send paths that are no longer on main (`gone`). Deltas keep the site's value.
- **Freshness** counts from `observed_at`, when the job observed the commit on main (just before its fetch), clamped to now.
- **The job's side.** The job reads the record through `main_state` after its fetch. Ancestry checks use `GIT_NO_LAZY_FETCH` and timeouts. If the site's commit is not in the clone, main is fetched once more. The job never resets the index to an older commit or on an unknown relation.
- **Bodies** go to curl on stdin, and the token goes through the environment, never in argv.
- **normLen** follows prooflen.py: comments and Python whitespace removed, string literals kept, length in code points, lone surrogates counted as U+FFFD. Only regular files are indexed. Blob lengths are cached, and only missing blobs are fetched, in bounded batches.

**Fail-open.** `mainSnapshot` and `freshMainIndex` are null when there is no index, a sync is in progress, main was observed more than `MAIN_INDEX_MAX_AGE_MS` (30 min) ago or in the future, or anything fails. Callers then behave exactly as today. A sync that fails or runs out of time is logged and never blocks or fails the claim. An unreadable record means nothing is sent, never a full load. The batch job keeps all of its own checks.

**Stack.** Base: `main`. PR 2 (on main / purge) and PR 3 (filed early) build on this one and are independent of each other. `dedupe-all` is 2 + 3 merged.

**Tests** (local; the oma tests ran in a temporary copy with `data/`):
- `tests/submit.test.mjs`: 70/70 pass
- `tests/mainindex.test.mjs`: 12/12 pass (concurrent loads, retries, stale takeover, provenance across removals, observedAt, the one-batch snapshot and `MAIN_GEN_GUARD`, lone surrogates, body validation, the route and `main_state`)
- `tests/test_main_sync.sh`: all pass (lost answers re-sent, stale takeover, absent/newer/diverged records, a ~400 KB chunk on stdin, time budgets, the blob cache, cat-file validation)
- `tests/test_batch_pr.sh`: all pass
- `tests/test_oma_batch.sh`: 89 pass, 0 fail
- `tests/test_oma.sh`: 136 pass, 0 fail
- `tests/test_site_batch.sh`: only the 2 known "tree-less sweep" failures that the base commit also has

## Speed-up


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqeHKp8vfqpB691iPE6
