# Build C round 2 — Codex and Neon review r1 fixes

Updated the worktree based on `7e97d3e`. All behavior changes remain behind
`OMA_MIRROR_FINAL_CREDIT`, default **OFF**. No network requests, installations,
worktree commits or pushes were performed. An eventual `[infra]` PR needs a maintainer/manual merge.

## What changed

Neon P1-1 through P1-4 are addressed:

- **P1-1:** the expiry job and its unauthorized OIDC call are removed; `credit-check.yml`
  stays read-only apart from its existing status snapshots. No new workflow identity is allowed.
- **P1-2:** finalization records actual first landing L separately from indexed main tip U.
  The L→U producer/D1/sweep/verdict regression still awards a solve, not a `shorter` event.
- **P1-3:** there is no seven-day expiry or age-based revocation. A year-late landing can finalize;
  obsolete expiry fields do not affect it. No expiry policy approval is needed.
- **P1-4:** FINAL now requires attribution in L to this exact receipt, not just identical bytes.
  The hook verifies the bot/site commit format, matching claim and unique Receipt line containing
  seq/path/handle/entry hash. D1 independently binds the producer’s attribution to its receipt and
  claim. Manual PR landings, other identities, ambiguous trailers and later-added attribution
  cannot finalize the provisional receipt. Conflicts stay held for explicit `mirror_conflict`
  withdrawal; awarded points and final receipts never go down.

The earlier round-2 work is preserved:

- Removed the seven-day deadline, time-based revocation, expiry job and its OIDC allowance.
  Provisional credit remains reserved until finalization, re-check mismatch or explicit
  abandonment/conflict. Obsolete r1 database expiry columns/indexes are ignored; new schemas
  do not create them. Existing points and final credit are unchanged.
- Finalization records the actual first main landing **L** in `sub_queue.landed_sha` and the
  separately verified main-index tip **U** in `sub_accept.mirror_sha`.
- Added the publisher function/CLI below. Wired finalization into `site_batch.sh` after confirmed
  landings and recovery before its sweep. Provisional accept acknowledgements remain in the
  landing set. Switched renewal retains the original claim's pending provisional reservations,
  so the pre-push lease check does not discard them.
- The audit checks every award kind, including `shorter`, for provisional/revoked identities,
  while preserving legitimate later replacement handling. Disabled new actions and the default
  error hint now match the original response bytes.

Additional inexpensive P2 fixes:

- **P2-1 (partial):** disabled action/response compatibility is restored; legacy mirror reports
  use one update without lifecycle columns, and the extra confirmation read is switch-gated.
  Shared schema initialization still adds nullable lifecycle columns (see Open questions).
- **P2-2:** Build C can read, renew and finalize existing provisional receipts with intake and
  shadow off. Kill continues to block draining; no new acceptance is enabled.
- **P2-3:** finalization respects the configured main-index freshness limit (capped at 30 minutes)
  and uses the receipt’s git blob when the accept row’s blob is NULL.
- **P2-4:** with Build C on, `/r/<seq>` exposes credit state and `/api/ledger-status` exposes the
  feature switch and separate provisional/revoked counts, excluded from credited. Off shapes stay unchanged.

Changed files (all uncommitted round-2 changes):

- Lifecycle/API: `lib/acceptshadow.ts`, `lib/submitstore.ts`, `lib/acceptenv.ts`,
  `app/api/queue/route.ts`, `app/r/[seq]/route.ts`, `app/api/ledger-status/route.ts`,
  `lib/ledgerstatus.ts`, `lib/ledgerstatusenv.ts`, `migrations/submissions/0022_mirror_final_credit.sql`.
- Producer/runner/audit: `tools/accept_mirror.py`, `tools/accept_mirror.sh`, `tools/site_batch.sh`,
  `tools/credit_check.py`, `.github/workflows/credit-check.yml`.
- Tests: `tests/acceptshadow.test.mjs`, `tests/acceptroute.test.mjs`, `tests/acceptenv.test.mjs`,
  `tests/verdict-batch.test.mjs`, `tests/ledgerstatus.test.mjs`, `tests/ghoidc.test.mjs`,
  `tests/test_mirror_final_credit.py`.
- Documentation: `docs/accept-mirror.md`, `NOTES.md`.

## Switches and defaults

Worker, runner/CLI and audit `OMA_MIRROR_FINAL_CREDIT` remain unset/`0` by default; only `1`
enables Build C. Existing `OMA_ACCEPT_CREDIT=0` and `SITE_ACCEPT_SHADOW=0` defaults are unchanged.
Live acceptance still requires its existing gates and arming period. With Build C on, existing
receipts can drain with `OMA_ACCEPT_CREDIT=0` and `OMA_ACCEPT_SHADOW=0`; finalization still requires
kill off. No timeout or expiry switch remains. No switches were enabled.

Switching Build C off preserves the legacy request/response behavior; existing provisional/revoked
receipts remain unpayable. Keep Build C audit mode while such records remain in scope. Existing
041/042 award logging, permissions and scoring are unchanged.

## Finalization interface (for the publisher, build F)

**Python:** import `tools/accept_mirror.py` and call:

```python
finalize_landed(landed, index_sha, *, repo=".",
                main_ref="refs/remotes/origin/main", send=None)
```

**CLI:** after a confirmed push, fetch main and complete `main_sync` at its tip U, then run:

```sh
OMA_MIRROR_FINAL_CREDIT=1 bash tools/accept_mirror.sh finalize landed.json "$U" \
  --repo "$checkout" --main-ref refs/remotes/origin/main
```

`landed`/`landed.json` is a JSON array of 1–2,000 unique paths:
`[{"path":"proofs/A.lean","blob":"<40 lowercase hex>","commit":"<L: 40 lowercase hex>"}]`.
Paths are regular Lean files under `proofs/`, `statements/` or `reductions/`. L must be the **first
commit on U's first-parent history containing that exact blob at the path**. Supply L even when
an unrelated U followed it. The checkout must have complete,
non-shallow local history, trees and the matching receipt blobs; the hook disables lazy fetching.
It verifies L, U, path, mode, blob and receipt SHA-256 bytes before reporting.

**Attribution is mandatory for FINAL.** L must be a single-parent site commit authored and
committed by `github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com>`, with
subject `[site] N files (claim c...)` or `(claims c... c...)` naming this receipt’s stored claim.
It must contain exactly one matching `Receipt: <seq> <path> <handle> <entryHash>` line, and no
competing receipt for the path. Sole-publisher commits carry `Published-by: oma-sole-publisher`
once as their last line; direct site commits may omit it. The marker alone is insufficient.
Entry hashes are required; Build C has no legacy identity fallback. Manual merges or journal-only
attribution are not supported by this hook and remain held. Copying a Receipt line into a PR or
adding it in U cannot establish attribution in L.

The function reads `mirror_pending` in pages of 200, including `handle`, `entryHash` and `claim`,
checks commit attribution, and sends:
`{action:"mirrored", seqs:[...], mirror_sha:U,
landings:[{seq,path,blob,commit:L,attribution:{handle,entryHash,claim}},...]}`.
D1 independently matches these fields to its receipt/claim and checks its fresh, complete,
published main-index snapshot at U. Freshness uses the configured `MAIN_INDEX_MAX_AGE_MS`, capped
at 30 minutes; NULL accept blobs fall back to receipt blobs. The authenticated producer attests
Git history/L and the actual attribution in L; D1 does not contain Git history. Alternate
producers must satisfy the same contract, not merely attach fields copied from the pending page.
Finalization atomically changes provisional to final/landed/owed; the existing sweep pays later.

`send=None` uses the production `/api/queue` transport. `send(body)` is an injectable transport
returning parsed response JSON; it must raise on HTTP/transport failure. Authentication remains
`batch-pr.yml@refs/heads/main` OIDC, supplied via in-memory `SITE_OIDC` or Actions OIDC environment.
Build F must use that authorized reporting context. No new workflow identity is permitted.
Tokens are not written or logged; redirects are refused.

Returns `{ok:true, matched:N, updated:N}`; no matches is a successful no-op for ordinary/already-final
landings, not proof of payout. Disabled function calls return `disabled:true` without I/O; the
CLI exits silently with status 0. Enabled CLI prints the result and exits 0, or emits a fixed
error and exits 1. On failure, retain the landed list, refresh main/index and retry. A 409 may
follow partial finalization; completed rows are immutable and replay is safe.

An attribution mismatch raises `AttributionConflict` (a `Refused` subclass); the CLI emits a fixed
conflict diagnostic and exits 1. No finalization is sent for the conflicting page; earlier pages
may already be final. The receipt remains provisional and reserved. After confirming a foreign
landing, use `{action:"mirror_revoke", seqs:[...], reason:"mirror_conflict"}` in the same authorized
context (or `mirror_abandoned` for abandonment). This explicit transition withdraws only provisional
credit and releases its reservations. Neither this hook nor elapsed time auto-revokes anything;
final credit and points remain immutable.

`prepare PAGE LANDED U` emits request JSON offline. `reconcile U` recovers lost notifications from
pending receipts already present on fetched main; both accept the same repository/ref options.
`site_batch.sh` calls `finalize` after landing and `reconcile` before credit sweep, with bounded
fetch/sync/report attempts. Recovery leaves unlanded work reserved for the publisher. It never
pushes, awards points or revokes by elapsed time.

## Offline checks

- **446/446 Node tests passed**, zero failures/skips, using
  `node --experimental-strip-types --no-warnings --test` on:
  `acceptshadow`, `acceptroute`, `acceptenv`, `acceptlane`, `acceptadmit`, `acceptledger9`,
  `acceptledger10`, `acceptledger12`, `acceptaudit`, `submit`, `track`, `verdict-batch`,
  `ledgerstatus`, `ghoidc` (`tests/<name>.test.mjs`).
- **21/21 Python tests passed:** `python3 -I tests/test_mirror_final_credit.py`.
- `python3 -I tests/test_credit_check.py` and `python3 -I tests/test_status_snapshot.py`:
  **all cases passed**.
- `bash -n tools/accept_mirror.sh tools/site_batch.sh`, Python AST parsing of both changed
  Python tools and their test, workflow YAML parsing with Ruby's standard YAML library,
  and `git diff --check`: **passed**.
- Regressions cover manual PR/cross-receipt same-byte landings, wrong handle/entry hash/claim,
  copied/ambiguous trailers, attribution added only later, legitimate direct/publisher landings,
  no premature payout, explicit conflict withdrawal, final-credit immutability, replay,
  paused-intake draining/renewal, configured freshness, NULL-blob fallback and public status.
  The existing synthetic L→U producer/D1/actual-sweep/verdict test still passes.
- Not run: full TypeScript/site build/render checks (`node_modules` and `tsc` absent; no install),
  full shell/mock-service harness (HTTP and commit/push fixtures), or live
  GitHub/Cloudflare/Postgres integration. Changed shell functions were exercised with offline
  adapters. Workflow job/permission removal is covered by the offline regression.

## Open questions and limits

- **P2-1 remains partially open:** shared `ensureAcceptSchema` still adds nullable `credit_stage`
  and `credit_reason` columns during legacy/shadow initialization. Runtime readers and rollback
  protection share that schema; separating it safely is a broader refactor. No points or awards
  change, but strict switch-off DDL identity is not claimed.
- Build F must use the documented attributed-landing interface under the existing authorized
  workflow identity. This implementation supports site commit trailers, not journal-only or
  manual-merge attribution. Those cases stay held for explicit conflict/abandonment resolution.
- Live publisher/main-sync/finalization/payout retry behavior still needs integration validation
  before rollout. No expiry policy question remains.

No network, installations, git commits or pushes were performed. Existing round-2 changes remain
uncommitted. The eventual `[infra]` PR requires maintainer/manual merge.
