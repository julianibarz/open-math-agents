# Bulk verdict credit

Implemented `POST /api/verdict/batch` and opt-in client batching. Changes are left uncommitted in this worktree.

## API and storage

Request: `{"oidc":"<workflow token>","items":[<existing verdict payload without oidc>, ...]}`. Accepts 1–500 items. Response: `{"results":[{"index":0,"status":200,"body":{"ok":true}}, ...]}` in input order. Envelope errors use HTTP 400/401; individual refusals and transient failures retain their own status and body.

- `app/api/verdict/batch/route.ts`: validates the envelope, verifies the existing trusted workflow identity, and calls the existing single handler for each item. Item tokens and maintainer headers cannot override the envelope identity. Receipt and fragment-URL workflow restrictions remain enforced.
- `lib/creditbatch.ts`: request-local token memoization and write staging, with at most 16 item preparations in flight. No staged acknowledgement reaches the caller before the store answers.
- `lib/ghoidc.ts`: reuses verified tokens only within that batch request. Ordinary token verification is unchanged.
- `lib/db.ts`: captures verdict/reduction/event writes only inside batch staging and commits one group per backing desk. Supabase and biology D1 stay separate. Missing, malformed, or lost store responses leave the affected items retryable.
- `lib/deskd1.ts`: uses one D1 transaction/batch for supported credit writes, deduplicates events on replay, and retains the maximum recorded points. Unsupported reductions remain retryable, matching the existing D1 limitation.
- `supabase/migrations/034_verdict_batch.sql`: adds an authenticated bulk RPC and private acknowledgement table. One PostgreSQL transaction contains per-item savepoints; identical successful operations are serialized and replay their durable results. Existing verdict functions enforce scoring and reduction rules. Failed items are not cached.

**Apply migration 034 before enabling the clients against Supabase.** It was not applied here. If unavailable, bulk writes fail retryably; there is no silent single-call fallback. Children of a newly staged reduction may return `step_not_registered_yet` until the parent commits, and succeed on a later retry. This avoids granting credit against uncommitted parent state.

`app/api/verdict/route.ts` and `lib/ledger.ts` are unchanged. The independent KV ledger remains on its existing path; `credit.sh` still emits its usual ledger entry during preparation. KV does not offer transactions, and the new verdict endpoint does not rewrite that ledger.

## Clients

- `tools/credit.sh`: `OMA_CREDIT_BATCH=1` enables batch transport; default remains the original single endpoint. Internal `CREDIT_PREPARE=<file>` performs the same merge ownership, exact receipt, and source checks without sending credit. `credit.sh --batch INPUT.jsonl OUTPUT.jsonl` submits prepared items.
- `tools/credit_batch.py`: dependency-free transport. Input JSONL rows are `{id,item}`; output rows contain `{id,status,body,state}`, where state is `ok`, `refused`, or `owed`. Splits at 500 items, obtains one OIDC token per HTTP chunk, correlates indexed answers, and never acknowledges missing, malformed, or ambiguous results. A one-item request keeps the 15-second timeout; larger batches have a bounded timeout of up to 420 seconds.
- `tools/credit_retries.py`: the opt-in drain attempts up to 500 records per pass, flushing after 50 prepared items or 30 seconds of preparation so its existing 300-second outer deadline does not discard the entire pass. The existing retry checkpoint format, attempt ordering, and exact head/merge verification remain intact. Exact receipts are cleared only on an explicit success; ordinary terminal refusals retain the existing completion behavior. Interruptions leave unacknowledged records pending.
- `tools/batch_pr.sh`: collects eligible per-file credits and then flushes; existing hold, review-flag, dry-run, and sweep-marker decisions remain intact.
- `tools/site_batch.sh`: collects eligible receipt credits in both landing and sweep paths, then updates only individually answered states. Held/withheld entries retain their states. Both shell flows clear stale response files before sending.

## Tests

New coverage:

- `tests/verdict-batch.test.mjs`: real route and OIDC verification with offline dependencies; 500-item boundary, malformed envelopes, authentication, mixed outcomes, source checks, proof/disproof, reduction, statements, shorter proofs, receipt ownership, replay, and concurrent request isolation.
- `tests/credit-batch-d1.test.mjs`: real D1 SQL against in-memory SQLite; one transaction, replay/event deduplication, maximum points, mixed supported/unsupported operations, rollback and recovery.
- `tests/credit-batch-store.test.mjs`: real database dispatch/staging with offline transports; unchanged single RPC, bulk RPC, desk separation, and malformed/lost responses.
- `tests/test_credit_batch.py`: 10,400 items split into bounded calls; partial/malformed replies, exact receipts, interruptions, incremental retry progress, default-off behavior, and socket-free integration of both shell credit loops.
- `tests/credit-batch.sql`: PostgreSQL fixture for authentication, limits, mixed outcomes, and replay. Added for a scratch database; **not run**, because PostgreSQL tools are unavailable and service contact is prohibited.

Commands and results:

- `node --experimental-strip-types --test --test-skip-pattern='the production migration file' tests/verdict-batch.test.mjs tests/credit-batch-d1.test.mjs tests/credit-batch-store.test.mjs tests/verdictcaller.test.mjs tests/ghoidc.test.mjs tests/mergedsource.test.mjs tests/deskd1.test.mjs`: **43 passed**. The excluded existing test requires `migrations/bio-desk/0001_bio_desk.sql`, absent from this sparse checkout. The initial unfiltered existing-suite run had 29 passes and this one missing-file failure.
- `python3 tests/test_credit_retries.py` with installed GNU coreutils first on PATH: **14 passed**. An initial run with macOS `date` failed the existing merge-time fixture; GNU `date` resolved it.
- `python3 tests/test_credit_batch.py`: **10 passed**, including stale-acknowledgement rejection after a sender failure.
- `python3 tests/test_writer_credit.py`: **1 passed**.
- `bash tests/test_batch_pr.sh`: **all checks passed** on the compatibility rerun, using installed GNU coreutils and a temporary shim translating bare GNU `sed -i` to BSD `sed -i ''`. The initial run stopped at that existing GNU-only invocation; no test source was changed.
- `bash tests/test_site_batch.sh`: **blocked**; the sandbox rejects the mock server's localhost socket bind (`PermissionError: Operation not permitted`). Stopped the run after confirming this cause. The new socket-free tests exercise the changed credit functions directly.
- `bash -n tools/credit.sh tools/batch_pr.sh tools/site_batch.sh`, Python compilation, and `git diff --check`: **passed**.

No dependencies were installed; no application build was attempted without node_modules. No deployment, migration application, live credit drain, commit, or push was performed. An attempted read of the missing migration through this partial Git clone triggered an implicit lazy fetch; DNS blocked it, the command was stopped, and subsequent Git/test runs used `GIT_NO_LAZY_FETCH=1`. No external service was reached.

## Rollback

Unset `OMA_CREDIT_BATCH` or set `OMA_CREDIT_BATCH=0` in the merger/batch job environment and restart the affected workers. Credits return to the existing single endpoint and retry policy. Pending checkpoint rows remain valid. Migration 034 can remain installed and unused; rollback does not require dropping stored acknowledgements or changing the single endpoint.
