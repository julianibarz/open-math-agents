# Mirror-final credit — Build C

Policy: credit stays provisional at acceptance and becomes final when the proof lands on main with that receipt’s attribution.
Provisional credit is never shown as points; points already earned do not change. This build remains
**off by default**. It does not enable or schedule a bulk publisher.

## Switches and lifecycle

Worker `OMA_MIRROR_FINAL_CREDIT="1"` changes new live accepts to provisional credit. Its default in
`cloudflare.config.ts` is `"0"`. Existing `OMA_ACCEPT_CREDIT="1"`, admission checks and the arming
period remain required. Script and repository `OMA_MIRROR_FINAL_CREDIT` also default to `0`.
The script exits without I/O unless the value is exactly `1`; the repository variable selects the
credit audit's Build C rules. Keep the audit in this mode while Build C records remain in scope.

| Transition | D1 result | Points |
|---|---|---|
| Eligible live acceptance | Queue `accepted/provisional`; accept `provisional/pending`; path and receipt reserved | No award or points |
| Confirmed landing | Accept `final/done`; queue `landed/owed`, actual landing commit in `landed_sha` | Existing sweep can award under the original receipt link |
| Payout recorded | Existing `owed/held/withheld → ok/refused`; stage remains final | Existing scoring and idempotency apply |
| Re-check mismatch or explicit abandonment/conflict | Accept `revoked/revoked`; queue `rejected/revoked`; release path and dedupe reservation | No award, deduction or negative balance |

There is **no expiry or time-based revocation**, including for an r1 database that still contains
an obsolete `credit_expires_at` column/index. They are ignored; no destructive schema cleanup is
needed. New schemas add only nullable `credit_stage` and `credit_reason`. Migration 0022 remains an
idempotent marker; `ensureAcceptSchema` owns the additive upgrade.

A re-check mismatch also sets the existing kill switch in the same D1 transaction. A final receipt
is never automatically revoked, and a revoked receipt cannot be revived by a replay. Finalization
and payout are separate transactions; failed payouts remain retryable.

## Publisher contract

The precise function and CLI contract is in `NOTES.md`, under
**Finalization interface (for the publisher, build F)**.

After a confirmed push, the publisher fetches main and completes `main_sync` at tip **U**, then calls
`finalize_landed([{path, blob, commit: L}, ...], U, repo=checkout)` from `tools/accept_mirror.py`, or:

```sh
OMA_MIRROR_FINAL_CREDIT=1 bash tools/accept_mirror.sh finalize landed.json "$U" --repo "$checkout"
```

`L` is the first commit on main's first-parent history containing the exact blob at that path.
An unrelated later tip `U` is not a substitute. For merges, `L` is the main merge commit, not the
branch commit. The hook verifies the local main ref, full history, regular-file mode, first landing,
Git blob and receipt SHA-256 bytes with lazy fetch disabled. Missing history fails closed.

**Matching bytes alone never finalize a receipt.** L must carry exactly one matching
`Receipt: <seq> <path> <handle> <entryHash>` line, with no competing receipt for that path.
The supported landing format is a single-parent commit authored and committed by
`github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com>`, with subject
`[site] N files (claim c...)` or `(claims c... c...)` naming the receipt’s stored claim.
Sole-publisher commits also carry `Published-by: oma-sole-publisher` exactly once as the last
line; direct site commits may omit it. The publisher marker alone is insufficient.
Manual PR merges, copied trailers, another receipt/author/entry hash/claim, or attribution added
only in U remain held. Even though a merge’s first landing is its main merge commit, this hook
requires the supported site attribution format and does not authorize manual merges from bytes.
No journal-only alternative is implemented.

The function paginates `mirror_pending`, matches the supplied paths/blobs to receipts, and sends
`mirrored` with `{seqs, mirror_sha: U, landings: [{seq, path, blob, commit: L,
attribution: {handle, entryHash, claim}}]}`. Build C’s pending page supplies those attribution
fields. The server compares them with its stored receipt and claim, and checks the exact blob
against a complete main index at U. It honors `MAIN_INDEX_MAX_AGE_MS`, clamped to 30 minutes,
rejects future observations and uses the published generation. A missing accept blob falls back
to the receipt blob. The authenticated producer attests L and its actual commit attribution;
D1 has no Git history. Every producer must use this verification contract. The transaction records
`sub_accept.mirror_sha=U` and `sub_queue.landed_sha=L`.
Stale, partial, wrong-blob or mismatched evidence leaves the receipt provisional. A kill blocks
finalization. Partial success returns 409; retry the list after refreshing main and the index.
Completed rows are immutable and retries cannot award twice.

Missing or foreign attribution raises `AttributionConflict` (a `Refused` subclass), and the CLI
exits 1 with a fixed conflict diagnostic. It sends no finalization for that page and does not
revoke automatically. Resolve a confirmed foreign landing with the existing authenticated
`mirror_revoke` action and reason `mirror_conflict` (or `mirror_abandoned` for abandonment).
Only provisional reservations are withdrawn; final credit and awarded points never decrease.

Only the existing `batch-pr.yml@main` OIDC identity may report or explicitly revoke. Tokens stay in
memory (`SITE_OIDC`, or the Actions OIDC endpoint); redirects are refused and CLI failures use fixed
messages. The hook never commits, pushes, writes proof files or writes awards.

## Existing runner integration and recovery

With the switch on, `site_batch.sh` retains provisional accept acknowledgements in its landing set.
Legacy acknowledgements without `creditStage` and explicit final acknowledgements are dropped as
before. Its renewal requests include `withProvisional:true`; the Worker honors this only with the
feature enabled and kill off (intake may be paused), returning this claim's pending provisional reservations
alongside live leases. This prevents the pre-push renewal from discarding accepted work. Revoked,
final, other-claim and killed reservations are never returned as pending.

After confirmed landings, `site_batch.sh` builds the exact `(path, blob, commit)` list, fetches main,
attempts the bounded delta sync (respecting `SITE_MAIN_SYNC`), and invokes `finalize`. Before its
credit sweep it invokes `reconcile`, which finds already-landed pending receipts in local main
history. A lost notification, killed run or failed index sync can therefore be retried without
expiring a reservation. Recovery does not publish work that has not landed; that remains the
publisher's responsibility.

`prepare PAGE LANDED U` emits the report JSON offline. `reconcile U` performs recovery. All commands
accept `--repo` and `--main-ref` (default `refs/remotes/origin/main`; the runner uses `refs/batch/main`
or its slot ref). Command exit 0 means successful processing/no-op, not points paid; exit 1 leaves
confirmation incomplete. Never infer that an unmatched or already-final receipt earned new points.

## Withdrawal, rollback and audits

`mirror_revoke` accepts 1–2,000 receipt numbers and reason `mirror_abandoned` or `mirror_conflict`.
It is enabled only by Build C, works during kill/disabled intake, and only revokes provisional rows.
`mirror_expire`, its workflow job and its extra OIDC permission/allowlist entry are removed.
Disabled new actions and unknown actions retain the original 400 response and exact error hint.

Turning Build C off does not make existing provisional/revoked rows payable. With Build C still
on, `OMA_ACCEPT_CREDIT=0` and `OMA_ACCEPT_SHADOW=0` pause intake without blocking pending reads,
reservation renewal or finalization. Kill still blocks draining; explicit withdrawal remains
available while killed. Do not run a binary unaware of these states against live intake.
Legacy NULL-stage rows retain their original behavior.

Provisional/revoked rows are excluded from `owed` and direct/batch payout, including after switch
rollback. The audit requires zero own award events **of every kind**, including `shorter`, for these
receipts. Final/legacy receipts and per-path solve counts still distinguish legitimate replacements
under another identity. Old provisional rows stay in scope beyond the audit window; late transitions
enter via `updated_at`. Partial or inconsistent D1 exports fail closed.

With Build C on, `/r/<seq>` exposes the receipt’s `credit` state, and `/api/ledger-status`
reports `mirror_final_credit: true` and separates `provisional`/`revoked` counts from `credited`.
With it off, these endpoints keep their original response shape. The shared accept schema still
adds nullable lifecycle columns even while off; strict DDL identity is not claimed.

The immutable 041 award log and 042 read-only role, scoring, and existing point balances are unchanged.
The audit workflow retains only its existing status-snapshot writes; it has no expiry/OIDC job.
Initialize the runtime schema and validate the publisher, main sync, payout retry and audit against
live services before enabling the switches.
