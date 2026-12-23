# Accept mirror (tools/accept_mirror.sh)

Status: OFF by default (`SITE_ACCEPT_MIRROR` unset or not `1`). Go-live order: `docs/accept-live-runbook.md` (on `claude/accept-live-r1`).

With `OMA_ACCEPT_CREDIT=1`, a signed checking-server acceptance puts the file in state `accepted`,
`mirror_state = 'pending'`: **checked, waiting to land**, with no credit, ledger entry, points or leaderboard count.
The mirror puts up to `ACCEPT_MIRROR_MAX` (2000) files on main in one commit and sends `mirrored` only after
its push succeeds on the exact `LIVE` parent it checked (or after recovering its verified first-parent mirror commit from main).
That report sets `mirror_state = 'done'`, latches finality and makes credit owed to the normal ledger sweep.
Retries are idempotent. Later catalogue edits, index reloads and history expiry cannot undo finality.

Finality uses Git ordering, not runner clocks or `main_sync_hist` catalogue confirmation. The earlier `laneAdmit`
catalogue gate is unchanged. Definitively skipped rows return to the normal queue without credit through
`mirror_requeue`; inconclusive holds stay pending for later passes until resolved and never expire into skips.
The append-only receipt chain stays unchanged. Both switches remain off by default.

## Known issues

From the r14 reviews (fresh Codex LGTM, Neon CHANGES 4). Neither found a content or wrong-skip P1: no path lands wrong
content or skip-lists a valid row. All are liveness, and the first two can hold most rows on a main as busy as the real
one, so fix them before go-live:

- The first 24-hour window can exceed `ACCEPT_MIRROR_HISTORY_COMMITS` (32000) on a busy main (~4,000 first-parent
  commits/hour gives ~96,000), and an over-cap graph then holds the whole batch, even `env_commit == LIVE` and rows the
  workspace already proved. Fix: start from a small window around the nearest usable anchor, narrow an oversized
  window before retrying, and never let a blocked graph veto ancestry proved elsewhere.
- One-generation `--deepen=1` continuation past an old-dated first-parent commit is too slow for the 90-second
  budget, and progress is lost on retry because the next `--shallow-since` fetch re-shallows the repo. Fix: larger
  bounded steps, and resume saved continuation progress across passes.
- `basis_scan` still runs one `merge-base --is-ancestor` (plus `cat-file -e`) per env per scan. Fix: one charged
  `rev-list LIVE` pass matched against all envs.
- The workspace clone (`batch-pr.yml`, `--depth 500`) and `fetch_main` (`--depth=500`) use all-parent depth with
  `--filter=blob:none`, so on real main they can pull nearly all ~385k commits and their trees and hit the job's
  7-minute cap. The separate graph cannot protect a clone that never completes. Fix: a bounded workspace fetch
  (`--depth=1` or a small capped window), getting the merger's history needs from the bounded graph.
- (P2) Reaching the first-parent root counts as complete even when a merged side branch is still shallow.

## Go-live preconditions

Keep the receipt binding (same site seq, or the persisted claim’s batch with matching path/bytes and signed identity) and the `flagged_on LIVE` gate in the
live path. Review flags are not read by this tree-only basis check; checking them against current main remains a
separate go-live requirement. Before enabling credit or the mirror:

- Deploy `laneAdmit` and the r7 `main_sync_hist` resets.
- Verify there are **0 pre-laneAdmit `mirror_pending` rows**; deploying admission does not revalidate old accepts.
- Never roll the Worker back to a pre-laneAdmit site while credit/lane keys are enabled.
- Keep `main` protected. For any force-push, rewrite or rollback, set `OMA_ACCEPT_KILL=1`, reconcile pending rows
  whose signed `env_commit` left main, and only then re-enable acceptance/mirroring. History resets alone do not
  reconcile already accepted rows.

## Queue actions (app/api/queue; batch-pr.yml's OIDC token on main, like every lane action)

Implemented in `app/api/queue/route.ts` (`lib/submitstore.ts` `mirrorPending`, `mirrored`, `mirrorRequeue`). All three actions answer only
while `OMA_ACCEPT_CREDIT` is `1` and the kill switch is off.

`mirror_pending {limit, after?}` (read only) returns:

```json
{"ok": true, "more": false,
 "files": [{"seq": 1, "path": "proofs/x.lean", "sha256": "<hex64>", "gitBlob": "<hex40>", "content": "<the file>",
            "acceptedAt": "2026-12-18T20:00:00.000Z", "envCommit": "<hex40 or null>",
            "acceptance": {"seq": 1, "claim": "<claim>", "hzKeyId": "<id>", "hzSeq": 1712, "acceptedAt": "2026-12-18T20:00:00.000Z"},
            "receipt": {"record": "<canonical JSON string>", "sig": "<base64>", "key_id": "<id>"}}]}
```

- Rows are accepted receipts with `mirror_state = 'pending'`, in ascending `seq` order, with `seq > after`.
- The site returns at most `limit` rows (`limit` is capped at 2000; default 200) and stays within its own byte cap.
  `more: true` means more rows remain. A row whose body cannot be served yet ends the page there (`more: true`), so a
  page can be empty while `more` is true; the tool then stops this round and the next run tries again.
- `envCommit` is the receipt's environment commit; the tool takes the one inside the signed record first.
- `content` is served the same way as a claim's `content`, from the files' bucket.
- `git_blob` is accepted as a synonym of `gitBlob`.

`mirrored {seqs, acceptances, mirror_sha, already?, lagSeconds}` returns `{ok, updated}`. It records that the bytes of those
receipts are on main in `mirror_sha` (40 hex) and sets `mirror_state = 'done'` and `mirror_at`. `seqs` holds 1 to 2000
receipt numbers, so `ACCEPT_MIRROR_MAX` is capped at 2000. It is idempotent (only rows still `pending` in state
`accepted` change; `updated` counts them). It latches finality and changes credit to `owed`; the ledger sweep then
credits the row against `mirror_sha`. A repeated report never changes the recorded commit or landing time.

- `already: true` means recovery found a first-parent `[site] N files (claim m...)` commit by the mirror identity, with the exact `Mirrored: seq path sha256` trailer and matching blob. `mirror_sha` names that commit, even after later basis edits or proof replacements.
- `lagSeconds` is `{min, median, max, n}`: the time in seconds from `accepted_at` until the file was on main.

`mirror_requeue {seqs, acceptances, reason}` returns `{ok, updated}`. `seqs` holds 1 to 2000 receipt numbers and `reason` is a
short nonempty string such as `basis_changed`, `receipt_mismatch`, `mirror_conflict` or `already_proved:<detail>`.
An already-proved skip is shown to the contributor as the queued receipt’s reason, without credited wording.
`acceptances` echoes each row’s persisted `acceptance`, in `seqs` order. Both mutations compare the claim, signed key/counter and acceptance time inside the transaction; stale reports cannot touch a newer acceptance. The skip cache includes this identity too. Legacy null binding fields are compared exactly.

Only pending accepted rows change: they return to `queued`, lose their mirror reservation, have no credit,
restore `attempts = MAX(attempts - 1, 0)`, and yield to the normal checking lanes. A final (`done`) row is never requeued by this action. It uses the same
OIDC authentication and switch gates as `mirrored`.

**Rollback settlement.** Turning credit off or activating the kill switch preserves already-mirrored finality, but pauses settlement of remaining `owed`/`held` credit into `oma_solutions`. Re-enable the credit sweep after reconciliation to settle those rows; a final receipt display does not mean that paused ledger work has completed.

**Kill switch.** The site refuses all three actions with HTTP 409:

- `accept_killed` when `OMA_ACCEPT_KILL` is `1` or the D1 kill row (`sub_meta 'accept_kill'`, set by a re-check
  mismatch) is present;
- `accept_credit_off` when `OMA_ACCEPT_CREDIT` (or `OMA_ACCEPT_SHADOW`) is not `1`.

The tool also treats HTTP 403 or 423 with any of these errors as a refusal (for older or future sites):

- `accept_killed`
- `accept_off`
- `accept_credit_off`
- `accept_disabled`
- `mirror_disabled`
- `mirror_off`

HTTP 404 (a site without the actions) counts as a refusal too. The tool then stops at once, pushes nothing and exits 0.
It asks `mirror_pending` again right before every push, so a switch thrown during a run also stops it.

## What one round does

0. **Before anything.** With `SITE_ACCEPT_MIRROR=1`, the pinned keys are mandatory. Without `ACCEPT_MIRROR_KEYS`, or
   with no usable key in it, the tool exits 1 before any call to the site or GitHub (and the job's first step fails).
   - A key is taken only when its id is the first 16 hex characters of the sha256 of the raw key.
   - A test key id (`hz1-test*`, or any id containing `test`) is never taken. There is no switch for test keys.
1. **Read.** It reads pages of `ACCEPT_MIRROR_PAGE` (200) rows after a cursor, up to `ACCEPT_MIRROR_MAX` rows
   (2000 at most, the most `mirrored` takes) and `ACCEPT_MIRROR_MB` (64) MB of content. A first row over the byte cap is
   taken alone.
   - The cursor (`$BC/mirror.cursor`, kept for the whole job) moves past every row read, stuck ones included, so rows
     held inconclusively never starve the later ones. It goes back to 0 at the end of the queue,
     so stuck rows are looked at again once per pass. A run goes back to 0 at most once, and only when it started past
     the first row, so rows stuck at the head of the queue are read once a run, not every other round.
   - The cursor is saved only once the round is done. A round that the run's deadline (`ACCEPT_MIRROR_DEADLINE`)
     stops before its push (the deadline itself, a push gap that runs past it, or less than 60 s left for the site's
   check before the push) ends the run and keeps the cursor,
     so the next pass reads those rows again; so does a round that fails or is stopped.
   - The byte cap reached at the first row of a later page takes nothing of that page and keeps the cursor past the
     rows read (it never goes back to 0 there).
   - An empty page with `more: true` (a row the site cannot serve yet) ends the round and keeps the cursor.
2. **Check.** It checks every row against the bytes served. The receipt record’s `path`, `verdict == "accepted"`,
   `sha256` and `git_blob` must match. Its signed key/counter must match the persisted acceptance identity; an independent counter is allowed with the same claim/batch binding the site accepts. The row's own `sha256` and `gitBlob` must match too. The Ed25519 signature over
   the record's exact bytes must verify under a pinned key.
   - The Land-audit commit is the record's `snapshot_commit // env_commit` (then the row's `envCommit`). It must be 40
     hex. Otherwise the row is skipped, so no commitless `Land-audit:` line can trip a false land-audit stop.
   - The fields are read with a `\x1f` separator and a closing `END` field: an empty or missing field (a null record,
     an empty path) never shifts the others.
   - Any mismatch with an identifiable receipt number is logged and requeued without credit. It is never mirrored.
3. **Compare with main.** It fetches main into a blob-less clone, 500 parent generations deep (`--depth=500`
   on every fetch, which does not cap the number of commits).
   No checkout is made. The already-proved recheck reads its four trusted base files and, only for length comparisons,
   the relevant incumbent proof blobs. The comparison and the commit are made once per commit of
   main: the waits for the merger's turn and the push gap fetch again and reuse them while main has not moved.
   - **Recover first:** verify this receipt’s first-parent mirror commit before basis or conflict classification. Incomplete shallow history cannot establish that a landing never happened.
   - **Check the accepted basis (`basis_on_live`):** before adding a file on
     main, the signed record's `env_commit` must be an ancestor of fetched main (`LIVE`). Compare watched trees with
     one `diff-tree -r --no-renames --name-only` per distinct env and LIVE, using NUL-separated paths,
     with `GIT_NO_LAZY_FETCH=1`, then match each row's paths in Bash:
     - the root's `content/proposals/<root>.json` and `content/physics/problems/<root>.json`;
     - the whole filename-derived statement/reduction prerequisite chain to the root (at most 32 hops), **union**
       the signed record's `prereqs`: hz1's array of `{path, blob, module}` objects (module is ignored), or the
       site's `{path: blob}` map. Each path must be a safe relative `statements/` or `reductions/` `.lean` path,
       following the site's `PRE_RE` directory rules (up to eight nested directories, no `..` anywhere); each blob
       must be 40 lowercase hex characters. Valid paths are deduplicated, including extra/transitive imports and
       colliding module spellings. Missing/null prerequisites, malformed objects/blobs, string arrays, absolute
       paths and other file kinds hold the row. An empty array or map cannot remove the structural chain;
     - changed statement/reduction paths whose module matches a watched prerequisite, including colliders added
       after acceptance. Use `check.sh`'s filename mapping (non-ASCII-alphanumeric characters become `_`, with
       `OMAStatements.S_` or `OMAReductions.R_`). Normalization is per Unicode character, even under `LC_ALL=C`:
       `demo—id.R1.lean`, `demo-id.R1.lean` and `demo_id.R1.lean` name the same module. Like the checker, only
       top-level library files supply these modules. These matches come from the same per-env diff,
       without reading any additional trees or blobs;
     - `tools/lint.py`, `tools/landing_recheck.py`, `tools/prooflen.py` and `data/problem_twins.json` for every file kind, and `tools/large_proofs.txt` for proofs;
     - `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`;
     - `tools/check.sh`, `tools/oma_guard.lean`, `tools/oma_audit.lean`, `tools/oma_stage.lean`,
       `tools/step-disproofs-enabled`, and `tools/proof_checkout.py`.
     Additions, removals and mode changes count. Empty catalogue output, empty/self/cyclic or overlong prerequisite
     chains, and helper/tree-read errors hold inconclusively. No checker or catalogue blob is fetched/read.
     The check runs again before a new push after main moves. A recovered successful push uses its already-checked
     parent and exact pushed commit; later edits do not invalidate that completed landing.
   - **Changed basis:** a watched tree difference causes an immediate `basis_changed` entry in `$BC/mirror.skip`
     only after env→LIVE ancestry is proven. Otherwise a difference may be a prerequisite that landed after a
     stale LIVE: hold the row, then check it again on current main. This is the **only basis reason** that enters
     the job's skip list and requeues the row without credit. Inconclusive holds are neither mirrored nor requeued.
   - **Already proved, before every new landing plan:** after recovering completed landings and checking the basis,
     run `tools/lint.py --already-proved` with `lint.py`, `landing_recheck.py`, `prooflen.py` and
     `data/problem_twins.json` read from the exact `LIVE` parent that `commit-tree` will use. This mode needs
     proof presence and lengths, not the rest of the catalogue or a site index. Exact-path tree queries check
     the target, each enclosing reduction/step target using the normal lint’s filename rules, and its twin. The twin table is shared with
     `lib/taken-core.ts`; the incumbent comparison calls `prooflen.canonicalize` and `prooflen.shorter`, the
     same rule used by `batch_check.sh`, `site_batch.sh replace_len` and `verdict_one.sh` (5% and 20 characters).
     A hit is skip-listed as `already_proved:<detail>` and identity-bound requeued without credit before any push.
     Missing/unreadable recheck inputs hold inconclusively. A shorter proof still follows the mirror's existing
     path-conflict policy. A moved main invalidates the plan and repeats this check on the new exact parent.
   - **Batch additions:** compare every candidate's watched paths/modules with the **whole batch's additions**,
     for candidates still needing a landing. Hold affected dependents and rebuild the
     add/report lists before writing the commit. For example, a proof of `demo-id` cannot land or be reported
     alongside a new `statements/demo_id.lean`. These provisional batch holds are retryable, not skip-listed;
     if the collider lands, the next pass checks its actual env→LIVE change.
   - **Inconclusive basis:** non-ancestry, missing/unfetchable commits, shallow boundaries, an unproved env,
     Git errors, malformed prerequisites, fetch timeouts, truncated fetches and exhausted budgets all hold the
     row as `basis_unchecked` for this pass. **Holds never expire into skips**, regardless of age or repetition.
     Full tree-fetch failures only lower scheduling priority within this job (`$BC/mirror.basis-failed`);
     they never make a row ineligible. The workflow does not restore/save this file or hold state across jobs.
     Keep `$BC`/workspace across passes for the cursor, the known landing, job-local scheduling/skip state and successfully fetched
     env trees; start a new job with a fresh `$BC` and use only one mirror writer per workspace.
     Each enabled run emits one summary line, including runs with no holds:
     `accept-mirror: held_over_24h=<count> oldest_held_h=<hours>`. It covers distinct basis-held rows observed
     in that run, deduplicated across rounds and retries; a later successful basis check removes the hold.
     Ages come from the row's `acceptedAt`, not first observation. The count uses ages strictly over 24 hours;
     oldest age is rounded down to whole hours (0 with no known age). Invalid/missing/future dates contribute
     no age. LtS can alert on these metrics without changing retry eligibility.
   - **Same blob already on main:** without a verified mirror commit for this receipt, requeue as a duplicate/conflict without credit. Pending duplicates of one path cannot both land, even with identical bytes.
   - **Other bytes on main:** this is a `mirror_conflict`. The tool logs it, adds a warning annotation with the commit
     that set main's bytes, and requeues the file without credit. It is not looked at again in this job (`$BC/mirror.skip`). The
     other files still go ahead. Looking up that commit shares one budget for the whole run, `ACCEPT_MIRROR_ORIGIN_S`
     (120 s; each look at most 60 s, never past the deadline); once it is spent, the conflicts left are still noted and
     warned about, with "not looked up".
   - **Main's bytes came from a merged pull request** (for example a shorter proof accepted over a PR-merged one): a
     `mirror_conflict_pr_merged`, with the pull request's number. The site's path barrier should have refused that
     accept. That barrier (merged PRs stay a path barrier until main_sync passes the merge) is live P1-2 of the
     shadow-accept review, fixed site-side on `claude/shadow-accept-r2`. Until then, these rows need the site's
     decision; the mirror never retries them in the job.
   - **Two pending receipts for one path with different bytes:** only the lower `seq` is mirrored; the other receipt is requeued without credit.
4. **Commit.** It builds one commit on main as fetched, using a temporary index (read-tree, update-index,
   `write-tree --missing-ok`, every step with `GIT_NO_LAZY_FETCH=1`, as `tools/batch_lib.sh`). Without `--missing-ok`,
   write-tree fetched each of main's ~156k existing blobs one at a time. The commit has:
   - the subject `[site] <n> files (claim m<time><rand>)`;
   - the github-actions[bot] identity;
   - one `Mirrored: <seq> <path> <sha256>` line per file;
   - one `Land-audit: leanfast <path> <commit>` line per file, so `tools/land_audit.py` audits the file, because no
     stock check ran.

   The commit has no `Receipt:` line. Because of that, `site_commits` (which requires `claim c<digits>`) and
   `tools/site_split.sh` never treat it as a landing to credit.
5. **Push.** The push follows the same etiquette as the landings, using the `tools/batch_lib.sh` helpers:
   - the merger's turn: `merger_yield_for` first, then `merger_push_ok` again after the site's kill-switch check (which
     can take minutes), and the push's timeout from it. Every wait for the merger (both checks) is capped together at
     `SITE_LAND_YIELD_CAP` (600) seconds from the first, or 90 waits; past that it pushes as outside any turn;
   - the push gap (`gap_wait_for`, `BATCH_PUSH_GAP`, `BATCH_PUSH_STAMP`);
   - `--force-with-lease` on main as fetched.

   If main moved or the server failed, it fetches main again, rebuilds the commit and retries with backoff, up to
   `ACCEPT_MIRROR_TRIES` (6) times. A push whose answer was lost counts as done if the commit is found on main. A
   refusal a retry cannot change (a protected branch, a declined push or a missing permission) stops the run. Nothing
   of a round (its files, a lost push) is carried into the next round.
6. **Report.** It sends `mirrored` and logs the mirror lag (min, median and max). Before the call, it saves the exact
   landing report in `$BC/mirror.report-pending.json`. If a report fails, the files are on main: the tool adds a
   warning, sets the cursor back to 0, runs no more rounds and exits 5. The next pass retries that exact report before
   reading rows, so those landed files cannot be requeued because of a later catalogue edit. The site latches finality
   once, even if the previous response was lost. A new job without that local report recovers the exact landing from main’s first-parent mirror commits before any basis/conflict checks. This also covers cancellation between push and local report persistence. The workflow makes one last report-only drain attempt on normal turnover.

   Definitively skipped rows are grouped by reason and sent to `mirror_requeue` before any further push. Inconclusive
   holds without a skip-list entry stay pending on the site. If a requeue report fails,
   the cursor resets to 0 and the tool stops with exit 5; the pending rows are retried next pass. A successfully requeued
   row leaves `mirror_pending` and is handled by the normal queue. Rows without a usable receipt number can only be logged.

The tool pushes nothing while `.github/publisher-lanes` is `use` on main, or while `.github/land-audit-stop` is on main.
In both cases it exits 3. It reads both right after each fetch of main, and first at the start of each round: while one
is on, it reads no row of the queue, checks no signature and plans nothing. A switch edited on main after the job started (its blob in neither the clone nor the job's
checkout) is fetched once; if that fails, the tool pushes nothing (fail closed).

## Running

- In `batch-pr.yml`, the `lane=mirror` input runs the `accept_mirror` job, only when `SITE_ACCEPT_MIRROR=1`.
- The repository variable `ACCEPT_MIRROR_KEYS` (hz1's production public keys, `{key_id: base64}`) must be set, or the
  job fails at its first step.
- The clone is `--depth 500`, blob-less, capped at 7 minutes and tried once more, and every fetch of main is
  `--depth=500` too. The merger's turn reads main's last 200 first-parent commits and the push gap its last hour.
  Older accepted environments use a separate temporary bare commit-only graph under `$BC`, removed by
  EXIT/INT/TERM traps. It has no workspace alternates or shared object directory and never uses `--unshallow`.
  Fetch the exact `LIVE` with `--filter=tree:0 --shallow-since=@<epoch>`. Start one day before the earliest
  locally available committer date among LIVE, the saved landing and the signed envs. If a path is still
  missing, double that margin within the time budget. If widening stops at the same first-parent shallow
  boundary, continue from that boundary with `--deepen=1`, targeting the boundary commit instead of LIVE
  or all shallow PR tips. This crosses intervening commits with arbitrarily old committer dates without
  opening a years-wide date window over old PR forks. Scan after each generation so a larger step cannot
  overshoot a nearby env and reach the root before proving it. Continue until the env is proved
  or a cap/budget is reached; reaching either limit logs a retryable hold. Dates select downloaded history
  only; an env is eligible only after an actual parent path to LIVE is proved.

  After **every** fetch, including failed fetches, run `rev-list --count --all` (with a 10-second validation
  timeout). `ACCEPT_MIRROR_HISTORY_COMMITS` is the hard retained-graph maximum: **32000**, configurable
  1–1000000, replacing `ACCEPT_MIRROR_HISTORY_DEPTH`. A count above the cap or an unreadable count deletes the
  graph, logs `commits=… cap=… … holding rows`, and holds the batch without adding to `mirror.skip`.
  A graph that is no longer shallow is also discarded. The cap is checked after transfer: a dense time
  window may download more than the cap, but that graph is never scanned or used. The graph's fetch/scan
  allowance is 90 seconds, including widening and boundary continuation; it does not inherit the workspace
  clone's seven-minute cap.

  A confirmed mirror push atomically saves its commit to `$BC/mirror.last-main` **before** reporting to the
  site, including when the report fails or the push response was lost. Its presence on LIVE's first-parent
  chain is checked again for each LIVE. An unreached saved landing logs `known commit … holding unresolved
  rows`; an env positively proved ancestral is its own anchor, including `env_commit == LIVE`. Unresolved
  envs stay held when the saved landing or their own path cannot be reached within the cap/budget.

  `rev-list --first-parent` reads main's spine; `merge-base --is-ancestor env LIVE` must succeed before an
  env is classified, including first-parent matches. Errors hold that env for the round, never authorizing
  a watched-content skip. Missing env objects remain eligible for history recovery. The identity case
  `env == LIVE` and already proven paths need no new command. An isolated env fetch is never injected into
  the ancestry graph.
  Both the first-parent walk and each merge-base call are timed and charged to the shared allowance, with
  the deadline recomputed before each subprocess. Missing paths never establish a negative ancestry result.

  One graph serves all envs on a LIVE. A timed-out widening retains an earlier valid shallow graph and removes
  its stale shallow/ref locks; positive paths already proved for that LIVE remain usable. `$BC/mirror.graph-window`
  saves the attempted/next window for retries, including across script invocations. A different LIVE resets
  to the initial one-day margin. Reuse the graph if the workspace's first-parent chain reaches its old
  LIVE (including our own next push); a larger jump or rewrite starts a fresh graph. Malformed prerequisites
  and empty batches take no graph or tree budget. Only envs with proven ancestry are eligible for tree recovery.

  Env trees already present in the workspace are reused with lazy fetch disabled; otherwise fetch only that env:
  `git -c fetch.negotiationAlgorithm=noop fetch --depth=1 --filter=blob:none --no-write-fetch-head origin <env>`.
  Main's workspace fetch still uses 500 parent generations. Every Git operation, including the switch's lazy
  fetch, inherits one authorization header. Git's own URL matcher compares scopes in config order; an earlier less-specific header
  can remain active until an empty reset. Every matching scope is reset before installing GH_TOKEN, or the
  workspace authorization when GH_TOKEN is unset. With no matching scoped header, the credential uses
  `http.<origin-url>.extraheader`, never the unscoped key. Non-HTTP origins do not undergo HTTP URL matching.
  Credentials use `GIT_CONFIG_COUNT/KEY/VALUE`, never argv. Tests use real Git HTTP requests and `GIT_TRACE_CURL`
  to count Authorization headers, including mixed unscoped/scoped configurations.

  Each new round or changed LIVE gets a fresh network budget of `max(120, 90 + 5 + ACCEPT_MIRROR_ENV_S)` seconds
  (**155 seconds** by default). All graph fetches and scans together share 90 seconds; graph setup/cleanup cannot
  consume the reserved full env-tree attempt. The run deadline caps every attempt, with 65 seconds reserved
  for the final site check and push. Tree recovery uses two tiers, without any acceptance-age cutoff:

  1. Envs that have not failed a full tree-fetch attempt in this job.
  2. Envs that have already failed a full attempt in this job.

  Within each tier, process oldest acceptance first. An env shared by multiple valid rows uses their oldest
  acceptance date; equal dates use commit-id order. Missing, invalid, pre-2000 or over a day in the future
  acceptance dates use the current time for scheduling only. The job-local `$BC/mirror.basis-failed` set
  carries failures across passes, clears an env when its tree is fetched or found locally, and is never a
  skip list or cross-job cache. A timeout (exit 124 or 137) counts as a full failure only when its cap is at
  least the configured per-env allowance. A timeout truncated by remaining budget or deadline keeps its
  existing tier; a non-timeout failure counts even on a shorter cap. Deferred envs keep their priority too.
  Each tree fetch gets `ACCEPT_MIRROR_ENV_S` (default **60 seconds**, configurable 1–3600), capped at the
  remaining budget. There is no per-env division or artificial 5-second floor. Already-proved paths and
  `env_commit == LIVE` remain usable after budget exhaustion. Fetches use `timeout -k 5`; a killed env fetch's workspace
  `shallow.lock` is recovered after the fetch exits and before the next `fetch_main`, including after a restart.
  The workspace must be exclusive to this serial mirror, with no concurrent Git writers.

  Changed-path lists are computed once per distinct env/LIVE, never once per row or watched path; immutable tree
  and signed-row watched-path caches survive LIVE retries. Watch-list helpers use Bash path operations and direct
  output capture without per-row/per-hop subprocesses. Invalid budget/commit-cap knob values use their defaults.
- Inside a run, the tool is called every 5 minutes. Exit 3 (a switch) and exit 5 (a failed report) wait the same 5
  minutes as exit 0, so the job never restarts (and clones) in a tight loop.
- When that variable is 1, the loop's shard 0 starts the job. After that, each run starts its own next run.
- Tests: `bash tests/test_accept_mirror.sh`.
