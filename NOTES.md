# Build C round 4 — final acknowledgement and fail-closed startup

Based on HEAD `c421828`. Changes are uncommitted. No network, installs, repository
commits or pushes were performed. An eventual `[infra]` PR requires maintainer/manual merge.

## What changed

- The enabled `mirrored` endpoint explicitly acknowledges only receipts observed
  in FINAL / done state through `finalized:[seq,...]`. `finalize_landed` requires
  that acknowledgement for its receipt before returning `status:"final"`.
  Missing, ambiguous, malformed or lost responses remain retryable; acknowledged
  replays with zero updates still succeed. F retains each journal entry until its
  explicit per-receipt final acknowledgement.
- A requested but refused Build C configuration disables live acceptance credit.
  Without explicit shadow, acceptance stays disabled; with shadow, it cannot
  create owed or provisional credit. Legacy landing/report credit still works.
- Added refusal, missing/wrong acknowledgement and lost-response replay coverage;
  updated the existing sweep fixture to use the acknowledgement contract.
- Switch-off behavior and response bytes are preserved. `tools/site_batch.sh`,
  `.github/workflows/credit-check.yml` and `.github/workflows/batch-pr.yml` remain
  byte-identical to `dc3e425`. No changes outside the two requested P1s.

Files changed in this round:

- Runtime: `app/api/queue/route.ts`, `lib/acceptenv.ts`, `tools/accept_mirror.py`.
- Tests: `tests/acceptenv.test.mjs`, `tests/acceptroute.test.mjs`,
  `tests/verdict-batch.test.mjs`, `tests/test_mirror_final_credit.py`.
- Documentation: `NOTES.md`.

## Switches and defaults

| Setting | Default | Contract |
| --- | --- | --- |
| `OMA_MIRROR_FINAL_CREDIT` | `0` / unset | Requests C only when `1`. |
| `OMA_PUBLISHER_MIRROR` | `0` / unset | Must be `1`: build F's publishing/recovery path is active. |
| `OMA_MAIN_WRITER` | empty / unset | Must be exactly `sole-publisher`: trusted deployment assertion that F is the only main writer. |

The Worker checks on module initialization and each use; a refused configuration
logs once per isolate. The function/CLI checks before Git, input-file or HTTP I/O.
When C is requested, missing, mixed or unknown writer configuration disables C
and live acceptance credit, even if `OMA_ACCEPT_CREDIT=1`. Explicit shadow stays
shadow-only; ordinary landing credit is unchanged. With C off/unset, existing
acceptance behavior is unchanged. `OMA_ACCEPT_CREDIT`, `OMA_ACCEPT_SHADOW` and
`OMA_ACCEPT_KILL` retain their default `0`; arming is unchanged. No switch was enabled here.
The standalone read-only credit audit retains its explicit C mode; its workflow is
restored to baseline and no longer sets that mode automatically.

`OMA_MAIN_WRITER` is an explicit **deployment assertion**, not a Git permission
probe. F/deployment must first fence all other writers (legacy site/batch lanes,
PR/API mergers, maintenance jobs and direct main writes), establish F's durable
handoff/recovery path, then set these values consistently on the Worker and F.
`OMA_PUBLISHER_MIRROR=1` alone is insufficient. Clear C before allowing another
writer. C does not change branch permissions, discover live writers or wire F.

## Finalization interface (for the publisher, build F)

**One producer, including recovery:** F must durably journal accepted work and its
receipt identity **before provisional acceptance can release its claim**. F owns
publishing any journaled work that has not landed. Journal the attempted L and
retain recoverable blob objects before pushing. After an ambiguous push, F must
reconcile that attempt with main before classifying it as confirmed. Acceptance,
local commit creation and a successful process exit are not push confirmation.

After **each confirmed push**, F restores the required Git objects, obtains the
confirmed main tip U, completes `main_sync` at U, then calls:

```python
finalize_landed(landed, index_sha, *, repo=".",
                main_ref="refs/remotes/origin/main", send=None)
```

Import from `tools/accept_mirror.py`. Equivalent CLI:

```sh
OMA_MIRROR_FINAL_CREDIT=1 OMA_PUBLISHER_MIRROR=1 OMA_MAIN_WRITER=sole-publisher \
  bash tools/accept_mirror.sh finalize landed.json "$U" \
  --repo "$publisher_checkout" --main-ref refs/remotes/origin/main
```

`landed` / `landed.json` is an array of 0–2,000 journal records:

```json
[{
  "seq": 123,
  "path": "proofs/A.lean",
  "blob": "<40 lowercase hex Git blob ID>",
  "commit": "<40 lowercase hex landing L>",
  "sha256": "<64 lowercase hex receipt body digest>",
  "handle": "alice",
  "entryHash": "<64 lowercase hex receipt entry hash>",
  "claim": "c123"
}]
```

Use immutable identities from F's journal, not a new pending-page scan. `seq` is
unique per call; two receipts for the same path may be processed independently.
Paths are regular `.lean` files under `proofs/`, `statements/` or `reductions/`.
L must be the **first commit on U's first-parent history containing that blob at
that path**. L is mandatory even if U is later. Bytes need not remain at U.

L must be a single-parent commit authored and committed by
`github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com>`, with
subject `[site] N files (claim c...)` or `(claims c... c...)` containing the stored
claim. Its message must have exactly one matching
`Receipt: <seq> <path> <handle> <entryHash>` line, no competing receipt for that seq
or path, and exactly one `Published-by: oma-sole-publisher` line, last. Attribution
added in a later commit, a manual merge, or a journal entry alone is insufficient.

The repository may be bare or sparse. It must have complete, non-shallow history
and the referenced trees/blobs. F must materialize missing objects in the Git
object database from its durable source before retrying. C sets
`GIT_NO_LAZY_FETCH=1`, reads blobs by object ID and checks their receipt SHA-256;
it never fetches missing objects or substitutes working-tree/pending-response bytes.

For each verified record C sends a separate authenticated `/api/queue` request:

```text
{action:"mirrored", seqs:[seq], mirror_sha:U,
 landings:[{seq,path,blob,commit:L,attribution:{handle,entryHash,claim}}]}
```

D1 independently binds seq/path/blob/handle/entryHash to its stored receipt, and
claim to both its acceptance and queue row. It requires a fresh, complete,
observed main-index snapshot at U, honoring `MAIN_INDEX_MAX_AGE_MS` capped at
30 minutes, kill off and no mismatching recheck. **The authenticated publisher
attests Git history and attribution at L**; D1 has no historical Git trees and
therefore does not require the old blob to remain in current `main_files`.
Finalization atomically writes FINAL, queue `landed`/`owed`, `landed_sha=L`,
`mirror_sha=U`, and releases the acceptance reservation. The existing award sweep
pays later; this interface neither writes awards nor changes earned points.

The enabled endpoint returns `{ok:true,updated:0|1,finalized:[seq]}` for a
single-receipt request only after observing that receipt's `credit_stage="final"`
and `mirror_state="done"`. The same explicit acknowledgement is required on an
idempotent replay (`updated:0`). Legacy/null-stage rows are not included in
`finalized`, and a switch-off response retains its original `{ok:true,updated:N}`
shape. `finalize_landed` treats that legacy response, a missing/malformed/wrong-seq
acknowledgement, or a lost response as `retry`, never `final`.

`send=None` uses the production transport. An injected `send(body)` must return
parsed response JSON or raise on a request failure. Production identity remains
`batch-pr.yml@refs/heads/main` OIDC, via in-memory `SITE_OIDC` or the Actions OIDC
environment. F must use that authorized reporting context; no additional workflow
identity is allowed here. Redirects are refused; raw exceptions/tokens are not logged.

An enabled call returns:

```text
{ok: boolean, matched: N, updated: N,
 results:[{seq:123,status:"final",updated:1},
          {seq:124,status:"conflict"}, {seq:125,status:"retry"}]}
```

`matched` counts locally verified requests attempted; `updated` counts acknowledged
transitions. `final` requires the API's explicit `finalized:[seq]` acknowledgement;
`final` with `updated:0` confirms an idempotent replay. `ok` is true only
when every row is final. `conflict` means invalid/duplicate/mismatched journal or
commit attribution; `retry` includes missing objects, transport errors and API
refusals. Malformed identities without an integer seq return `seq:null`. No result
auto-revokes a receipt. Global envelope/main-history validation can raise before
any request; retain the input journal on that failure.

**Restart contract:** F replays every unresolved, confirmed landing from its own
durable journal through this same function, restoring objects and refreshing U's
index as necessary. Persist successful per-receipt acknowledgements independently;
retain conflicts for explicit resolution and retry other failures without blocking
later records. **F may retire a journal entry only after receiving that seq's
`status:"final"` from `finalize_landed`**; HTTP 200, top-level `ok`, an update count,
or a successful process exit alone is insufficient. A crash after the API commits but before the journal acknowledgement
is safe: replay returns final with zero updates. A disabled result is never an
acknowledgement. Unlanded journal entries stay F's publishing responsibility.

Disabled function calls return `{ok:true,disabled:true,matched:0,updated:0}` without
I/O. The CLI is silent/status 0 while C is off; a requested but invalid startup
configuration logs the refusal and exits 2. Enabled CLI prints per-receipt JSON
and exits 0 only for all-final results, otherwise 1. Global errors produce a fixed
diagnostic and exit 1. F must retain unresolved rows on any failure or disabled run.

Explicit `mirror_revoke` with `mirror_conflict` or `mirror_abandoned` remains the
withdrawal interface for confirmed conflicts/abandonment; recheck mismatches revoke
while C is enabled. Neither age nor retry count revokes credit. FINAL is immutable.
The round-2 `prepare` and `reconcile` commands and path/blob/commit-only input are
removed. There is no legacy-runner fallback or independent recovery sweep.

## Offline checks

- **451 distinct Node tests passed** after updating the sweep fixture's old mocked
  response to include `finalized`. Its 12-test suite passed on rerun; the other
  suites passed on their first run. Used
  `node --experimental-strip-types --no-warnings --test` with `tests/<name>.test.mjs`:
  `acceptshadow`, `acceptroute`, `acceptenv`, `acceptlane`, `acceptadmit`,
  `acceptledger9`, `acceptledger10`, `acceptledger12`, `acceptaudit`, `submit`,
  `track`, `verdict-batch`, `ledgerstatus`, `ghoidc`.
- **22/22 Python tests passed:** `python3 -I tests/test_mirror_final_credit.py`.
- `python3 -I tests/test_credit_check.py` and `python3 -I tests/test_status_snapshot.py`:
  **all cases passed**.
- Shell syntax (`bash -n tools/accept_mirror.sh tools/site_batch.sh tools/oma.sh`),
  Python AST parsing, and `git diff --check`: **passed**.
- Regression coverage includes refused startup with shadow off/on, legacy landing
  credit after refusal, switch-off/no-DDL behavior, unchanged baseline bytes,
  explicit final acknowledgements, legacy no-op responses, wrong receipt IDs,
  lost-response replay, and L→U→D1→actual credit sweep classification.
- Not run: full TypeScript/site build (`node_modules` and `tsc` unavailable; no
  installs), `tests/test_oma.sh` (mock HTTP and git commit/push fixture harness,
  sparse data absent; client unchanged), live GitHub/Cloudflare/Postgres integration
  or build F end-to-end publishing/restart tests (F is not in this worktree).

## Open questions / deployment requirements

- Build F must implement and validate the documented durable pre-accept handoff,
  post-push calls and journal replay, including object restoration. C supplies the
  interface only; this change does not claim to deliver F's recovery producer.
- F/deployment must substantiate `OMA_MAIN_WRITER=sole-publisher` by fencing every
  other main writer and supply the existing authorized OIDC context. The local gate
  validates that assertion, not live repository permissions. Leave C off until this
  integration is established and tested.
