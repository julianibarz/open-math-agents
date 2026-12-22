# Mirror-final credit — Build C, not approved for rollout

Guillaume's approval is required before landing or enabling this build. No switch is enabled here.
On base `8476788`, neither `tools/accept_mirror.sh` nor this document existed in the Git tree.
The new script is a **post-landing reporting and expiry hook**, not a bulk publisher. The incoming
bulk mirror must call it after its push and main-index sync; this build does not add or schedule a publisher.

## Switches

`OMA_MIRROR_FINAL_CREDIT="1"` on the Worker changes **new live accepts** to provisional credit.
It defaults to `"0"` in `cloudflare.config.ts`. `OMA_ACCEPT_CREDIT="1"` and its existing arming period
are still required for live acceptance. Shadow-only acceptance never creates provisional credit.
With the new switch off, new accepts retain main's existing credit-at-acceptance behavior.

The same repository variable, `OMA_MIRROR_FINAL_CREDIT`, defaults to `0` in `credit-check.yml`.
It enables the audit's Build C interpretation and a separate expiry job every 15 minutes. The
script also requires the environment variable to be exactly `1`; unset/`0` exits without I/O.
Keep the audit mode enabled while any Build C records are in its window, including revoked records.

The proposed expiry is **seven days after live acceptance**, fixed by `MIRROR_CREDIT_TTL_MS`.
Retries never extend it. Expiry takes effect on the next maintenance run (up to 2,000 rows per run);
the finalization transaction already refuses reports at or after the deadline.

## State machine

| Transition | D1 state | Award store |
|---|---|---|
| Checker accepted, but admission/signature/priority checks fail or shadow-only | Normal queue/shadow behavior | No Build C credit |
| Eligible live accept → PROVISIONAL | `sub_queue.state=accepted`, `credit=provisional`; `sub_accept.credit_stage=provisional`, `mirror_state=pending`, fixed `credit_expires_at` | No call, no award, no points |
| PROVISIONAL → FINAL on confirmed mirror | `credit_stage=final`, `mirror_state=done`, `mirror_sha`, `mirror_at`; queue becomes `landed`, `landed_sha=mirror_sha`, `credit=owed` | Existing credit sweep can now write the award under the original receipt link |
| FINAL → payout acknowledged | Existing `owed/held/withheld → ok/refused` rules; stage stays `final` | Existing scoring, escrow, idempotency and 041 logging apply |
| PROVISIONAL → REVOKED on failed re-check | `credit_stage=revoked`, `mirror_state=revoked`; queue `rejected`, `credit=revoked`, reason `recheck_mismatch`; `accept_kill` set in the same transaction | Nothing to subtract |
| PROVISIONAL → REVOKED on expiry or explicit abandonment/conflict | Same terminal state, reason `mirror_expired`, `mirror_abandoned` or `mirror_conflict` | Nothing to subtract |

There is no revoked → provisional/final transition and no automatic final → revoked transition.
A matching re-check, accept replay, or late mirror report cannot resurrect a withdrawn credit.
A mismatch after finalization sets the existing kill switch for operator investigation; it never
creates a negative balance. Rejected provisional rows release their path reservation and receipt dedupe
hold so a new submission can compete normally. Existing legacy credits are never relabeled or withdrawn.

Acceptance, finalization and revocation each update their D1 records atomically. The Postgres award
write is deliberately later: a failed payout stays `owed` and retries through the existing path.
There is no claim of an atomic transaction spanning D1 and Postgres.

`accept.results[].credited` remains the existing lane acknowledgement so old clients stop submitting
an accepted file. New rows additionally return `creditStage: "provisional"`; `credited` alone is not
a promise of final points. Provisional rows never appear in `owed`, direct/batch verdict calls reject
them, and queue `credit` reports cannot change them to `ok`, even after the new flag is turned off.

## Mirror contract

1. Obtain the existing authenticated `mirror_pending` page. It is read-only and includes both legacy
   pending mirrors and Build C pending rows. Existing holds and publisher reservations still apply.
2. The bulk publisher lands the exact receipt bytes on main. It must preserve receipt attribution
   and use the existing publisher reservation rules. Do not award credit from the accept response.
3. Fetch main and complete the normal `main_sync` for its current tip, including the mirror's files.
4. With `OMA_MIRROR_FINAL_CREDIT=1`, call
   `bash tools/accept_mirror.sh report pending-page.json <main-tip-sha>` from that checkout.
   `prepare` with the same arguments emits the report JSON offline, without authentication or network.

The hook checks the local `origin/main` tip, exact paths, regular-file modes, git blobs and SHA-256
bytes. Read-only git calls disable lazy fetch. It does not commit, push, or write proof files.
Reporting uses `SITE_OIDC` in memory or the GitHub Actions identity endpoint; tokens are never logged
or written to disk, redirects are refused, and errors are fixed text. The queue still requires the
`batch-pr.yml@main` identity for finalization and explicit revocation.

The server independently requires a complete main index at the reported SHA, observed no more than
30 minutes ago and not in the future, containing the exact accepted blob in its published generation.
It also requires an unexpired provisional row, no failed re-check and no kill switch. A stale, partial,
missing or different main index leaves the row provisional. `mirrored` returns 409 `mirror_not_confirmed`
if requested Build C rows remain provisional or revoked; valid rows in the same report may already
have finalized. Retrying a completed report changes nothing. Sync the new tip and retry after a race
with another publisher. Unknown receipt IDs are unconfirmed when Build C is enabled; switch-off
legacy reports retain the original no-op behavior.

`accept_mirrored` logs successful reports. It is an audit event, not the evidence used to award credit.
The default-off hook is **not wired into a publisher** in this base; integrate it with the incoming
mirror before enabling acceptance. The expiry job is wired but gated off.

## Withdrawal and kill switch

`mirror_expire` selects up to 2,000 expired provisional rows. `credit-check.yml@main` is authorized
for this action only; the normal batch workflow can also call it. Its isolated workflow job has
OIDC permission but no credit-store credentials. The credit audit job and 042 role remain read-only
apart from the audit's existing D1 status snapshots.

The batch workflow may explicitly call `mirror_revoke` with 1–2,000 receipt `seqs` and reason
`mirror_abandoned` or `mirror_conflict`. This action and expiry require the new switch, but work
while `accept_kill` is set, even if credit/shadow intake is off. Re-check mismatches revoke existing
provisional rows regardless of the new switch, in the same D1 transaction as the kill record.

For a pause, disable `OMA_ACCEPT_CREDIT` and set `OMA_ACCEPT_KILL`, keeping the Build C switch and
expiry job enabled to withdraw pending rows. Merely switching Build C off never turns existing
provisional rows into legacy credit. Do not roll the binary back to code unaware of these states
while live acceptance is enabled. Drain/revoke pending rows first and retain the schema/audit history.

## Reads and credit-store compatibility

| Reader | PROVISIONAL | FINAL | REVOKED |
|---|---|---|---|
| Leaderboard, ranks and point totals | Excluded: no solution, reduction, event or award is written | Existing totals after successful payout; existing escrow/review rules still apply | Excluded; no debit |
| Profile scores/proof history | Excluded | Existing final credit history after payout | Excluded |
| Profile recent receipts, tracking page, submission JSON | Explicit pending/revocable credit | Normal landed receipt and existing credit history | Explicit withdrawn credit, no points deducted |
| `mirror_pending` | Listed until finalized/revoked | Not listed | Not listed |
| `owed` / direct verdict payout | Excluded / 409 | Eligible under existing landing rules | Excluded / 409 |
| Build C `credit-check` | Expects **zero** own award-log events; zero is pending, any award is red | Expects exactly one; `owed/held/withheld` with none is pending, settled missing or duplicate is red | Expects zero own award events; clean withdrawal is not missing final credit, a leaked award is red |

Audit D1 exports include the stage, deadline and landing/mirror fields and fail closed on inconsistent
or partial rows. Old provisional rows stay in scope beyond `--since`; late finalizations and withdrawals
enter via `updated_at`. A withdrawn receipt does not prevent a different identity from earning the path,
but its own award is always an error. The existing per-path duplicate checks still apply.

The read-only reference 041 defines `public.oma_credit_awards` as append-only, unique by
`(source, problem_id, link)`; 042 grants full-view SELECT to the audit role. Neither migration, role,
trigger, award table nor scoring function is changed or copied into this branch. Provisional credit
is stored only in D1. Applying 041/042 remains a separate rollout prerequisite for the audit.

The D1 migration `0022_mirror_final_credit.sql` is a schema marker, following migration 0015.
Runtime `ensureAcceptSchema` owns the three nullable column additions and tolerates an existing column;
the migration is safe in either order and on repeat. After deploying, run a normal shadow accept/summary
before enabling the audit mode so the columns exist. Legacy rows retain NULL stage and their original semantics.
