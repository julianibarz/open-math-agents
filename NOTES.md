# Build C: mirror-final-credit

Built on `claude/tenx-mirror-final-credit`, base `8476788`. **Default OFF; build only.** No commit,
push, deployment, network request or installation was performed. Guillaume's OK is required to land;
a future `[infra]` PR requires maintainer/manual merge.

## Changes and files

Provisional credit lives in D1 and never enters the award store. Exact main-index evidence promotes
it to final credit; mismatch, expiry or explicit abandonment withdraws it without deducting points.
Existing legacy credit behavior is preserved. The 041/042 reference files were read only and remain unchanged.

- Lifecycle, schema upgrade and guards: `lib/acceptshadow.ts`, `lib/acceptenv.ts`, `lib/submitstore.ts`,
  `lib/submitcore.ts`, `app/api/queue/route.ts`, `app/api/verdict/route.ts`.
- Default-off switch and schema marker: `cloudflare.config.ts`, `migrations/submissions/0022_mirror_final_credit.sql`.
  Following migration 0015, the marker is safe to repeat; runtime owns idempotent column/index additions.
- Pending/withdrawn receipt display: `components/RecentReceipts.tsx`, `app/track/page.tsx`.
- Post-landing reporting/expiry hook and audit: `tools/accept_mirror.sh`, `tools/accept_mirror.py`,
  `tools/credit_check.py`, `.github/workflows/credit-check.yml`.
- Tests: `tests/acceptenv.test.mjs`, `tests/acceptroute.test.mjs`, `tests/acceptshadow.test.mjs`,
  `tests/track.test.mjs`, `tests/verdict-batch.test.mjs`, `tests/test_mirror_final_credit.py`.
- Documentation: `docs/accept-mirror.md`, `NOTES.md`.

## Switches and defaults

- Worker `OMA_MIRROR_FINAL_CREDIT="0"`: OFF. `"1"` changes new live accepts to provisional credit.
  Existing `OMA_ACCEPT_CREDIT="0"` remains OFF; its live gate and arming period are still required.
- Repository/script `OMA_MIRROR_FINAL_CREDIT`: unset defaults to `0`. Enabling it selects the Build C
  audit and a separate expiry job every 15 minutes; the audit's Postgres role remains read-only.
- Proposed pending lifetime: **seven days**, fixed at acceptance; retries cannot extend it. Expiry
  processes up to 2,000 rows per run using a deadline index, including while the kill switch is set.
- Turning the new switch off does not convert existing provisional records into payable credit.
  Keep it enabled for audit/expiry while draining; pause intake with credit OFF and kill ON.

## Exact transitions

| Transition | Stored result |
|---|---|
| Eligible checker acceptance → PROVISIONAL credit | Queue `accepted/provisional`; accept `credit_stage=provisional`, `mirror_state=pending`, fixed deadline; no award or points |
| PROVISIONAL → FINAL on mirror confirmation | Fresh, complete main index at the reported SHA must contain the exact blob; deadline valid and kill off. Atomically set stage `final`, mirror `done`, queue `landed/owed`, actual landing SHA |
| FINAL → payout recorded | Existing award sweep processes `owed/held/withheld → ok/refused`; stage stays final; original receipt link preserves idempotency |
| PROVISIONAL → REVOKED | Re-check mismatch, expiry, or authenticated `mirror_abandoned`/`mirror_conflict`: queue `rejected/revoked`, mirror/stage `revoked`; release path/dedupe holds; no award-store write or negative balance |

Shadow/refused accepts retain normal queue behavior. There is no revoked → provisional/final or
automatic final → revoked transition. A mismatch after finalization sets the existing kill switch
for manual investigation. Re-check revocation and kill are one D1 transaction. D1 finalization and
Postgres payout are separate; failed payouts remain retryable. `credited` in the accept response is
the existing lane acknowledgement; `creditStage` distinguishes provisional credit.

## What reads see

| Read | Provisional | Final | Revoked |
|---|---|---|---|
| Leaderboard/ranks and profile score/proof history | Excluded | Existing totals/history after successful payout, with normal escrow/review rules | Excluded; no debit |
| Profile recent receipts, tracking page, submission JSON | Explicit pending/revocable credit | Normal landed receipt/history | Explicit withdrawn credit |
| `mirror_pending` | Listed; read-only | Absent | Absent |
| `owed` / verdict payout | Excluded / 409, also after switch rollback | Eligible under existing landing rules | Excluded / 409 |
| Build C credit-check | Must have zero own award-log events; pending, any award is red | Exactly one; unpaid obligation is pending, settled missing/duplicate award is red | Zero own awards is valid withdrawal; a leaked award is red |

Credit-check retains old pending rows and includes late finalizations/withdrawals in its window.
A different identity may legitimately earn a withdrawn path. Partial/inconsistent D1 exports fail
closed. The immutable 041 award log and 042 SELECT permissions are unchanged.

## Offline checks

- **414/414 Node tests passed** across `acceptshadow`, `acceptroute`, `acceptenv`, `acceptlane`,
  `acceptadmit`, `acceptledger9`, `acceptledger10`, `acceptledger12`, `acceptaudit`, `submit`, `track`,
  and `verdict-batch`, using `node --experimental-strip-types --no-warnings --test tests/<name>.test.mjs`.
  Covers default-off compatibility, exact landing evidence, payout blocking, retries, kill/expiry,
  transaction rollback, authorization and schema ordering.
- `python3 -I tests/test_mirror_final_credit.py`: **9/9 passed**.
- `python3 -I tests/test_credit_check.py` and `python3 -I tests/test_status_snapshot.py`: **all cases passed**.
- `bash -n tools/accept_mirror.sh`, script default-off execution, Python syntax, Ruby YAML parsing of
  the workflow, and `git diff --check`: **passed**.
- Unavailable: `tests/track-cache.test.mjs` failed to start because `typescript` is absent. Full
  `tsc --noEmit`/site build/render tests could not run without installed dependencies; no install attempted.
  Live Cloudflare/GitHub/Postgres integration and 041/042 database application were not run.

## Open questions / requirements before rollout

1. Obtain Guillaume's approval, including the proposed seven-day deadline and post-final mismatch policy.
2. Connect the reporting hook to the incoming bulk publisher after push, main fetch and `main_sync`.
   The named mirror script/document were absent from this base's Git tree. This build supplies the
   reporting/expiry hook, **not a publisher**, and does not enable or schedule bulk publishing.
3. Confirm 041/042 deployment, initialize the additive D1 schema via a shadow accept/summary, then
   validate payout retries and mirror/expiry operation against live services before enabling switches.
   D1 and Postgres audit reads are separate snapshots; investigate/recheck transient discrepancies.
