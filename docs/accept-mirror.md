# Accept mirror (tools/accept_mirror.sh)

Status: OFF by default (`SITE_ACCEPT_MIRROR` unset or not `1`). Go-live order: `docs/accept-live-runbook.md` (on `claude/accept-live-r1`).

With `OMA_ACCEPT_CREDIT=1`, a signed checking-server acceptance puts the file in state `accepted`,
`mirror_state = 'pending'`: **checked, waiting to land**, with no credit, ledger entry, points or leaderboard count.
The mirror puts up to `ACCEPT_MIRROR_MAX` (2000) files on main in one commit and sends `mirrored` only after
its push succeeds on the exact `LIVE` parent it checked (or after checking identical bytes already on `LIVE`).
That report sets `mirror_state = 'done'`, latches finality and makes credit owed to the normal ledger sweep.
Retries are idempotent. Later catalogue edits, index reloads and history expiry cannot undo finality.

Finality uses Git ordering, not runner clocks or `main_sync_hist` catalogue confirmation. The earlier `laneAdmit`
catalogue gate is unchanged. Held or skipped rows return to the normal queue without credit through
`mirror_requeue`. The append-only receipt chain stays unchanged. Both switches remain off by default.

## Go-live preconditions

Keep the receipt/row sequence check (`rcs == rseq`, enforced by this script) and the `flagged_on LIVE` gate in the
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
            "receipt": {"record": "<canonical JSON string>", "sig": "<base64>", "key_id": "<id>"}}]}
```

- Rows are accepted receipts with `mirror_state = 'pending'`, in ascending `seq` order, with `seq > after`.
- The site returns at most `limit` rows (`limit` is capped at 2000; default 200) and stays within its own byte cap.
  `more: true` means more rows remain. A row whose body cannot be served yet ends the page there (`more: true`), so a
  page can be empty while `more` is true; the tool then stops this round and the next run tries again.
- `envCommit` is the receipt's environment commit; the tool takes the one inside the signed record first.
- `content` is served the same way as a claim's `content`, from the files' bucket.
- `git_blob` is accepted as a synonym of `gitBlob`.

`mirrored {seqs, mirror_sha, already?, lagSeconds}` returns `{ok, updated}`. It records that the bytes of those
receipts are on main in `mirror_sha` (40 hex) and sets `mirror_state = 'done'` and `mirror_at`. `seqs` holds 1 to 2000
receipt numbers, so `ACCEPT_MIRROR_MAX` is capped at 2000. It is idempotent (only rows still `pending` in state
`accepted` change; `updated` counts them). It latches finality and changes credit to `owed`; the ledger sweep then
credits the row against `mirror_sha`. A repeated report never changes the recorded commit or landing time.

- `already: true` means the files were on main before the mirror ran. `mirror_sha` is then main's tip at the time it
  looked.
- `lagSeconds` is `{min, median, max, n}`: the time in seconds from `accepted_at` until the file was on main.

`mirror_requeue {seqs, reason}` returns `{ok, updated}`. `seqs` holds 1 to 2000 receipt numbers and `reason` is a
short nonempty string such as `basis_changed`, `basis_unchecked`, `receipt_mismatch` or `mirror_conflict`.
Only pending accepted rows change: they return to `queued`, lose their mirror reservation, have no credit,
and yield to the normal checking lanes. A final (`done`) row is never requeued by this action. It uses the same
OIDC authentication and switch gates as `mirrored`.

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
     whose reports failed never starve the later ones. It goes back to 0 at the end of the queue,
     so stuck rows are looked at again once per pass. A run goes back to 0 at most once, and only when it started past
     the first row, so rows stuck at the head of the queue are read once a run, not every other round.
   - The cursor is saved only once the round is done. A round that the run's deadline (`ACCEPT_MIRROR_DEADLINE`)
     stops before its push (the deadline itself, a push gap that runs past it, or less than 60 s left for the site's
   check before the push) ends the run and keeps the cursor,
     so the next pass reads those rows again; so does a round that fails or is stopped.
   - The byte cap reached at the first row of a later page takes nothing of that page and keeps the cursor past the
     rows read (it never goes back to 0 there).
   - An empty page with `more: true` (a row the site cannot serve yet) ends the round and keeps the cursor.
2. **Check.** It checks every row against the bytes served. The receipt record's `seq`, `path`, `verdict == "accepted"`,
   `sha256` and `git_blob` must match. The row's own `sha256` and `gitBlob` must match too. The Ed25519 signature over
   the record's exact bytes must verify under a pinned key.
   - The Land-audit commit is the record's `snapshot_commit // env_commit` (then the row's `envCommit`). It must be 40
     hex. Otherwise the row is skipped, so no commitless `Land-audit:` line can trip a false land-audit stop.
   - The fields are read with a `\x1f` separator and a closing `END` field: an empty or missing field (a null record,
     an empty path) never shifts the others.
   - Any mismatch with an identifiable receipt number is logged and requeued without credit. It is never mirrored.
3. **Compare with main.** It fetches main into a blob-less clone, 500 commits deep (`--depth=500` on every fetch: a
   merge of a pull request that forked before the clone's boundary would otherwise bring that branch's whole history).
   No checkout is made, and no blob of main's is ever read. The comparison and the commit are made once per commit of
   main: the waits for the merger's turn and the push gap fetch again and reuse them while main has not moved.
   - **Check the accepted basis (`basis_on_live`):** before adding a file or reporting identical bytes already on
     main, the signed record's `env_commit` must be an ancestor of fetched main (`LIVE`). Compare watched trees with
     one `diff-tree -r --no-renames --name-only` per distinct env and LIVE, using NUL-separated paths,
     with `GIT_NO_LAZY_FETCH=1`, then match each row's paths in Bash:
     - the root's `content/proposals/<root>.json` and `content/physics/problems/<root>.json`;
     - the whole statement/reduction prerequisite chain to the root (at most 32 hops);
     - `tools/lint.py` for every file kind, and `tools/large_proofs.txt` for proofs;
     - `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`;
     - `tools/check.sh`, `tools/oma_guard.lean`, `tools/oma_audit.lean`, `tools/oma_stage.lean`,
       `tools/step-disproofs-enabled`, and `tools/proof_checkout.py`.
     Additions, removals and mode changes count. Empty catalogue output, empty/self/cyclic or overlong prerequisite
     chains, and helper/grep/tree-read errors hold definitively. No checker or catalogue blob is fetched/read.
     The check runs again before a new push after main moves. A recovered successful push uses its already-checked
     parent and exact pushed commit; unrelated later edits do not invalidate that completed landing.
   - **Changed or definitively unreadable basis:** `basis_changed` holds the row, logs a warning, and adds it to
     `$BC/mirror.skip` for the job. This includes missing signed environments and a readable env demonstrably
     outside LIVE's history after excluding a stale LIVE and uncertainty at the shallow boundary. Held rows are
     never mirrored; they are reported through `mirror_requeue`.
   - **Inconclusive ancestry:** an env outside the bounded window or unavailable, an env ahead of LIVE, clock-skew
     ambiguity, a missing acceptance date supporting only a negative result, budget/deadline exhaustion, or a fetch/init failure/timeout holds the row (`basis_unchecked`)
     without adding it to `mirror.skip`, and returns it to the normal queue without credit. Ancestry decisions are specific to `(env, LIVE)`;
     tree availability, commit timestamps and row watched-path lists are reused across LIVE changes. Failed fetches
     retry in a later round or pass; a failed shared graph attempt is not repeated for every row.
   - **Same blob already on main:** reported with `already: true`, and no commit is made for it.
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
   once, even if the previous response was lost. A new job without that local report finds identical bytes on main
   and checks them before reporting `already: true`.

   Held/skipped rows are grouped by reason and sent to `mirror_requeue` before any further push. If this report fails,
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
  Older accepted environments use one temporary bare commit-graph repo under `$BC`, initialized before it is
  assigned and removed by EXIT/INT/TERM traps. Its initial fetch is
  `fetch --filter=tree:0 --shallow-since=<oldest pending acceptedAt minus one day> origin +$LIVE:refs/heads/main`.
  No window is set for an empty batch. The window widens when later rounds contain older acceptances. Once an env
  commit is fetched, its committer timestamp can widen the window to one hour before that timestamp, bounded at
  30 days before the oldest acceptance seen. A wider window refetches the same graph even if LIVE has not moved.
  Thus an unchanged row can recover within the bounded checks, including when the environment predates acceptance
  by several days. Successful history is otherwise fetched once per LIVE, with the force refspec. No depth
  escalation or commit-count ceiling remains. An already local env provably ancestral in the 500-deep workspace
  needs no history fetch.

  Missing, invalid, pre-2000 or over a day in the future `acceptedAt` uses seven days before the run started
  (plus the one-day margin), never `--shallow-since=@0`. Such a fallback never justifies a negative ancestry result. Positive ancestry
  proofs still pass. No isolated env commit is copied into the graph. An absent env is definitively off-main only
  when the graph has full history, or its timestamp is more than one hour beyond both the fetched cutoff and the
  newest actual shallow boundary. Envs newer than LIVE or known to descend from it remain inconclusive; raw parent
  edges are also checked because a depth-1 env fetch hides them from workspace merge-base. Git ancestry errors,
  including exit 128, remain inconclusive. These timestamp checks conservatively hold rows near clock-skew gaps.

  Env trees already present in the workspace are reused with lazy fetch disabled; otherwise fetch only that env:
  `git -c fetch.negotiationAlgorithm=noop fetch --depth=1 --filter=blob:none --no-write-fetch-head origin <env>`.
  Main's workspace history stays 500 deep. Every Git operation, including the switch's lazy fetch, inherits one
  authorization header. All `http.*extraheader` values are read, and Git's URL matcher selects the effective scope
  against the actual origin URL. Empty values reset earlier values; later non-auth headers do not hide auth.
  Every matching scope (including repository-specific keys) is reset before installing GH_TOKEN, or the workspace's
  effective authorization when GH_TOKEN is unset. Credentials use `GIT_CONFIG_COUNT/KEY/VALUE`, never argv.

  Each new round or changed LIVE gets a fresh 120-second network budget, capped by the run deadline with 65 seconds
  reserved for the final site check and push. The shared graph fetch gets first use, up to 90 seconds; per-env tree
  fetches divide what remains, counting only envs missing trees after workspace fast paths. Each tree attempt gets
  5–15 seconds; with fewer than five seconds available it is deferred. One slow env cannot consume the whole
  allowance. Newly learned timestamps are combined into one widening refetch. Fetches use `timeout -k 5`; a failed
  graph fetch leaving a lock discards that temporary repo so later rounds can recreate it. Local graph checks remain
  usable after the network budget is spent (10-second local timeout, bounded by the deadline). Changed-path lists
  are computed once per env/LIVE, not once per row or watched path; immutable tree and watched-path caches survive
  retries. Inconclusive rows return to the normal queue without entering the job's skip list.
- Inside a run, the tool is called every 5 minutes. Exit 3 (a switch) and exit 5 (a failed report) wait the same 5
  minutes as exit 0, so the job never restarts (and clones) in a tight loop.
- When that variable is 1, the loop's shard 0 starts the job. After that, each run starts its own next run.
- Tests: `bash tests/test_accept_mirror.sh`.
