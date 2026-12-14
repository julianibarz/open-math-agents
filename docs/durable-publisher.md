# Durable proof publisher

The publisher needs an active `.github/merger-dedicated-writer` control. PR #188696 includes a one-hour trial for 16 review slots, with up to 32 PRs per dedicated push. The ordinary merger continues serving the remaining slots.

## Database and canary

1. Apply [migration 028](../supabase/pending-review/028_merger_handoff.sql) to isolated Postgres. Create a dedicated login with connection access to that database and privileges inside `merger_handoff` only. The merger calls the schema's functions with the login's own table and sequence permissions.

   ```sql
   grant usage on schema merger_handoff to oma_merger;
   grant select, insert, update, delete on all tables in schema merger_handoff to oma_merger;
   grant usage, select on all sequences in schema merger_handoff to oma_merger;
   grant execute on all functions in schema merger_handoff to oma_merger;
   ```

2. Set `OMA_WRITER_PG_URL` as a GitHub Actions repository secret. If the endpoint uses a private CA, set the Actions repository variable `OMA_WRITER_PG_CA_PEM` to the provider's public CA certificate in PEM format. For Supabase, use the root certificate for the chosen endpoint. The runner verifies both the server certificate and hostname. From `main`, manually run the **backlog** workflow with **writer_database_preflight** enabled. This checks the connection and schema without starting a publisher.
3. Capture the queue checkpoint, a fixed sample of the oldest eligible revisions, and a baseline for check admission, decisions, publication and credit. Use the normal runner handover so the successor receives the secret. Confirm the previous writer has ended. The successor enforces the shared push gap from `.github/merger-push-gap`, with a minimum of 91 seconds. Keep `tools/merge_by_git` enabled. Set the following controls with a short expiry that fits the successor's job deadline.

   ```text
   .github/merger-review-order       use <expiry-unix-second>
   .github/merger-dedicated-writer   use 16 <expiry-unix-second> 32
   ```

   For a trial delivered in its activation PR, use `use 16 pr-188696 32` with that PR's number. The runner reads GitHub's merge time on `main` and admits work until exactly one hour after that timestamp. A restart uses the same deadline. Missing merge confirmation leaves trial admission closed and is retried on the next refresh. The review-order expiry and runner deadline still apply. Removing the control ends admission early through the usual drain.

4. Track decisions against new eligible heads, accepted heads waiting to publish, the oldest eligible wait, fresh check delivery, and credit settlement. An underfilled selection logs whether it exhausted the queue or reached the scan limit. Also look at the final successful push size before considering a larger batch.

## Roll back and retire the publisher

1. Remove `.github/merger-dedicated-writer` from `main` to stop new handoffs. Keep the database secret and CA available while the old merger reconciles any staged push against Git, settles credits, and returns pending reviews to the ordinary queue. Keep the normal publication cooldown. If the database is unavailable during this step, recover connectivity before retiring the publisher.
2. Once drained, coordinate a normal handover so the previous publisher process is stopped and has saved its final checkpoint. Keep the activation control absent. Fetch the remote `merger-state` checkpoint written after the drain and extract its files into a fresh temporary directory. Record the current `merger-writer-owner` SHA. Use the same DB connection environment as the writer to validate the saved snapshot. For a custom CA outside Actions, point `OMA_WRITER_PG_CA_FILE` at its absolute path.

   ```sh
   checkpoint=$(mktemp -d)
   git fetch origin refs/heads/merger-state
   git archive FETCH_HEAD queue.tsv done.list writer-turns.tsv | tar -x -C "$checkpoint"
   python3 -I tools/writer_admission.py verify-teardown "$checkpoint"
   ```

3. The check requires closed admission, no staged attempt or pending reviews, settled credits and cooldown, and a saved queue row with its filing-order claim or a terminal exact-head receipt for every returned review. Confirm the checkpoint and observed owner are still current and the publisher remains stopped. Delete only the owner SHA you verified. If the lease fails, recheck the state before any retry.

   ```sh
   git push "--force-with-lease=refs/heads/merger-writer-owner:$observed_owner_sha" \
     origin :refs/heads/merger-writer-owner
   ```

4. Verify the owner ref is absent, then start a fresh ordinary merger and check its checkpoint, exact-head receipts, and credit recovery. Remove the Actions secret only after the ordinary merger has resumed. Keep the database and checkpoint until recovery is confirmed.

## Phase B shadow store (PB1, migration 035)

1. Apply [migration 035](../supabase/pending-review/035_publisher.sql) on top of 028 (`psql -1 -v ON_ERROR_STOP=1 -f`), then re-run the `grant` block above: 035 adds `review_file`, `publisher_limits` and new functions. `offer` changes signature; the migration (and its rollback) carry its `EXECUTE` grants over. The sole publisher's limits live in `merger_handoff.publisher_limits` (one row), not in code. They apply only while `in_use`, which only the sole publisher's admission sets (`admission(window_end, true)`, under `merger-publisher use`). Until then, and after any close or 028-style `admission(window_end)` (switch off, drain, the dedicated writer), `effective_limits()` answers 028's values: pending 512, stage members 64, credit stop 256, claim batch 32, cool-down 90 s, admission window 75 s, release hold 90 s. So applying 035 with the switch off changes no limit.
   - 028 rows have no filing time. They are back-filled with `filing_known = false` and `to_timestamp(pr)` (PR-number order, which is GitHub's creation order). An offer answers `closed` while an undecided row of the other kind (known against unknown filing time) shares one of its paths, so a 1970 stand-in is never compared with a real filing time: on every path the undecided rows are all 028-era PR rows in PR order, or all rows with real filing times.
2. Put `shadow <expiry-unix-second>` in `.github/merger-publisher` on `main`. Every review slot then runs `writer_admission.py offer ... --shadow` after an accepted decision, before today's merge, which is unchanged. The offer writes a row with disposition `shadow` that is never pending, staged, credited or blocking. Each offer logs one `vlog.txt` line, `#<pr> <head> shadow offer: <status> <ms>ms`. An offer is cut off after 3 s (`OMA_PUBLISHER_SHADOW_TIMEOUT`). A timeout or an offer slower than 2 s skips offers for the next minute. Any failure only logs.
3. Measure the offer latency from those lines (p50/p99, target under 100 ms) and the parity of shadow rows against first-parent merges. `merger_handoff.prune_shadow(interval '7 days')` drops old shadow rows.
4. Roll back: delete `.github/merger-publisher`, or write `off`. Without the file nothing is offered. [035_publisher_rollback.sql](../supabase/pending-review/035_publisher_rollback.sql) restores 028. It refuses while an attempt is staged, or while any batch or site row is undecided, was decided less than 72 hours ago, or has an unacknowledged credit; past that, it deletes the lane rows and their credits.

## Sole publisher (Phase B, PB3)

`.github/merger-publisher` holds `use <expiry-unix-second> [width]`. While it says `use` (and `tools/merge_by_git` is on main), `tools/writer_publish.py` runs as the only writer to `main` for the PR lane. Absent, `off`, `shadow`, expired or malformed: today's path, unchanged. The width is the chain length per push, 1 to 60, default 60.

- Review slots offer each accepted, re-linted decision (`tools/publisher_offer.sh`, `writer_admission.py offer-lane`) and end: exit 0 on `acknowledged`, `merged` or `conflict`; exit 75 with the review row and its file turn kept on `full`, `closed`, `retry` or any error. The dispatcher re-reviews such a row and does not count it as a failure.
- `git_merge.sh` is inert: a new request exits 3 (`publisher owns main`), and a leader hands every waiting request back (DEFER). A slot whose request comes back that way offers its decision instead of discarding it.
- The publisher owns `/tmp/oma-last-group-push` (plus `.publisher` with the last push's start). It takes only the gap (`.github/merger-push-gap`, at least 30 s) and the push kill (`MERGER_PUSH_KILL`, 150 s) from `merger_spacing.sh`. A turn starts a gap after the previous push started. It writes none of `writer-block-main`, `writer-next-push`, `writer-has-claims` or `writer-publisher-ready`, and removes them once no attempt is staged.
- Admission is kept open by its own thread: `admit_until = now() + 15 min`, refreshed once a minute, whatever a turn is doing.
- Between turns it selects the earliest-filed undecided row per path (`merger_handoff.frontier`), fetches missing heads and checks new rows with `inputs_match` (trusted lint with `--id-cache`) in a process pool, each worker in its own worktree (`OMA_PUBLISHER_PREPARE_WORKERS`, default 4; 0 checks serially). Results are cached by `(main, review inputs)`; only a `main` moved by another writer invalidates them.
- A turn: one `ls-remote`, the prepared rows, one GraphQL eligibility read per 32 members, the chain build, the ordinary reviews read again (a live order lease or saved file turn of an older PR on a planned path drops the plan; that row waits), `stage(plan, gap)` (which refuses a member with an older undecided row on any of its paths, and while staged `offer` refuses older rows on those paths), one atomic push (timeout: the push kill), reconcile, `confirm`, then credit is handed to `writer_credit.py`. `publisher-status.json` records turns, rebuilds, merges and push seconds.
- A turn that pushes nothing (nothing ready) puts the next turn a whole gap later: an idle publisher runs one `ls-remote` per gap, and the passes in between only read the store. A staged attempt that cannot be reconciled yet is polled every 10 s.
- A lost `confirm()` reply does not wedge the publisher: when the attempt is gone, the owner ref is the plan's `owner_after`, and main and the journal carry the plan, the publisher takes that owner and settles the plan (journal restore and credit) instead of reading its own push as another writer's.
- Under `use` nothing else writes `main` for the PR lane: `writer_api_merge` (the merge API, `merger_spacing.sh`) refuses with 75, and `tools/backlog_pass.sh` does nothing.
- The dispatcher's copy of the control (`$GITHUB_WORKSPACE/base`) decides whenever it exists, in both directions: a slot's stale `use` does not outlive a switch off, and a slot that sees `use` first does not act before the dispatcher starts the publisher.

Requires migration 035 (lane columns, `review_file`, `publisher_limits` in use, `frontier`, the two-argument `stage`, the 15-minute `admission(window_end, true)` and, in use, a `release_fenced` hold of at least the push kill) and the `offer-lane` CLI.

### Cut-over

1. Apply 035 and run PB1 (shadow offers) for at least 2 h with parity of at least 99.9%. Keep `OMA_WRITER_PG_URL` configured. Record the 30-minute baseline of first-parent merges, pushes and merges per push.
2. In one PR, add `.github/merger-publisher` with `use <expiry> 60` and remove `.github/merger-dedicated-writer` if it is present. The expiry must fall inside the runner's deadline; the publisher also stops admitting at the runner's `END`.
3. Ordinary groups drain on their own. Slots that see the control offer instead of calling `git_merge.sh`. A request already in the spool is handed back by the now-inert leader and offered. A push in flight finishes: the publisher's clock starts from its end stamp. At its next refresh (at most 120 s) the dispatcher sees the control, enables the store (restarting in place if needed) and starts the publisher, which fences `merger-writer-owner` and opens admission. Offers made before then answer `closed` and are retried (exit 75).
4. Watch `merger_out.txt` (`sole publisher:` lines), `publisher-status.json`, `vlog.txt` exit codes (0 and 75 only after an acceptance), pending depth and the oldest pending age, for at least 2 h before PB4.

### Roll back and drain

1. Delete `.github/merger-publisher` (or let it expire). The publisher reconciles or fences any staged attempt, closes admission, returns every undecided PR-lane review to ordinary review (`return_to_review`: review row, file turn, disposition `retry`), and exits. Slots use `git_merge.sh` again as soon as they see the control gone. The ordinary leader respects the publisher's last clock stamp.
2. Keep the database secret until `writer_credit.py` has acknowledged every credit. Then retire the owner ref with the teardown above.

## Lanes through the publisher (Phase B, PB4)

`.github/publisher-lanes` on `main` holds `use <expiry-unix-second>`. It needs the sole publisher (`merger-publisher use`) to be running. Absent, `off`, `shadow` or expired: the `[batch]` and `[site]` lanes push themselves, as before.

- A lane offers ONE row per landing (`writer_admission.py offer-lane batch <pr> <head> <PR created_at>` or `offer-lane site <claim> <receipt-set key> <earliest receivedAt>`), then waits for its decision (`wait`, 1200 s at most). `files[].mode` is the review mode, as in the PR lane: `new`, or `replace` for a shorter proof of one already on main. A `[site]` file also carries its own receipt's time (`files[].filing_at`): the store orders each path by that file's time, not by the row's earliest. The request also carries the lane's `commit`, its `message` and `objects_ref`. For `[batch]` that ref is `refs/pull/<n>/head`. For `[site]` it is the staging tag `refs/tags/oma-lane/site/<claim>/<commit12>`, whose commit holds only the row's files and has no parent (never main's tree, so never a `.github/workflows` change, which `GITHUB_TOKEN` may not push); a refused staging push is logged with git's reason. These go to `review.landing`, which offer does not compare.
- After `merged <commit>` the `[batch]` lane fetches that commit (and its first parent) before its credit and holds read it. A `[site]` lane records in its outbox only the files that landed in that commit.
- Each turn the publisher pushes these commits in this order:
  1. The PR chain.
  2. One 2-parent commit (main so far, the batch head) per `[batch]` row, with the lane's message verbatim.
  3. ONE single-parent `[site]` commit by `github-actions[bot]` for every `[site]` row of the turn. Its subject is `[site] N files (claim cX)` or `(claims c1 c2 ...)`. Its body is every row's `Receipt:` lines, then the sorted unique `Submitted-by:` lines.
- Every row in the push gets `merged <commit>`. The journal records the lane commits as a version-2 receipt, which PR credit recovery skips.
- A row with any file that cannot land on main as it is now goes back whole (`return_lane`), and `wait` answers `returned <reason>`. The reasons are:
  - `path-on-main`, `not-shorter` or `no-incumbent`.
  - `objects-missing`: the blobs could not be fetched from `objects_ref`.
  - `duplicate-receipt`: the entry hash is already in a merged or earlier undecided `[site]` row.
  - `held`: listed in `tools/merger_hold.txt`.
  - `invalid`.
  - `publisher-off`: the control was removed.
  - `pr-changed`: a `[batch]` row whose pull request is no longer open at the offered head, read in the same final GraphQL guard as the PR rows.
  - `flagged`: a statement the row's files name is flagged in review (`content/open_review.json`, `content/community_review.json`) on main now.
  - `prerequisite-changed`: the statement or reduction a file is checked against changed between the row's `checked_base` and main, and the push does not carry it.
  - `lint`: main moved the lint inputs (`tools`, `data`, `content/proposals`) since `checked_base`, and the row's files fail `tools/lint.py` on the proposed tree.
  - `checked-base-missing`, `check-error`, `unbuildable`: the row could not be re-checked or applied; the rest of the turn goes on without it.

  The lanes get their own share of each turn (`frontier_by_lane`; `[batch]` rows at least a quarter of the width when waiting), so PR rows cannot starve them. The publisher fetches a `[batch]` row's head commit even when its blobs are cached, and holds the main lock (`/tmp/oma-git-merge-main.lock`) and re-reads the switch right before each push.

  The lane plans again. An offer of the same key replaces a returned row. `conflict` means only that the stored row is live and has other inputs: the lane waits on it.
- The publisher does not report landings to `/api/queue` and does not credit the lanes' rows. The lanes do both on the returned commit. They then settle the store's credit per file they actually credited, by the landed commit: `writer_admission.py settle-items <lane> <commit> <path>...` (or `settle-items <lane> -` with `<commit> <path>` lines; `settle_lane_items`). A row's credit is acknowledged once every file of it is settled; a held credit stays open until the batch sweep credits it, and the [site] outbox keeps `credited` rows until they are settled, so a runner crash or an unreachable store is replayed. `credit_stop` counts lane credits for 72 hours only.
- Staging tags of decided rows, and tags no row names after 10 minutes, are deleted by the publisher's sweep: at most one `ls-remote` and one push every 10 minutes.
- No limit needs changing at cut-over. The sole publisher's `stage(plan, gap)` is start-based and never reads the cool-down; for any attempt the sole publisher staged (`attempt.sole`), `release_fenced` holds `greatest(310, cooldown_seconds)` s, even after the switch went off. Back on the dedicated writer, its own `admission(window_end)` restores 028's limits.
- **Round 3.**
  - *Dependents.* After the push is built, every lane member is checked again on what actually lands before or with it. A member that was left out (unbuildable, or a PR row `group_commits` refused) takes its dependents with it, transitively, until nothing more is dropped. The final tree is then verified on each member's own landing commit (`landed_tree_problem`). A prerequisite must be either as at `checked_base` or landed by this push. A prerequisite that is absent must be absent at `checked_base` too and be no file of an undecided row outside the push. Otherwise the reason is `prerequisite-dropped`.
  - *Reasons name the file.* A reason about one file names it: `returned not-shorter proofs/x.lean`. The lane keeps that file's place (site) or rejects it (batch), and offers the rest again at once.
  - *Last steps before the push.* The eligibility read (GraphQL: the PR rows and `[batch]` rows, one read per pull-request number and head) runs inside `publish_chain`, under the main lock and `writer-dispatch.lock`. The filing-order read (`waiting()`, live leases, saved turns) and the switch follow it, and then the push. A member found ineligible there is returned, and the rest is built and read again in the same turn.
  - *Width.* With width 1 (or whenever the `[batch]` share would take the whole width while PR rows wait), the slot alternates between the lanes turn by turn.
  - *Switch-off.* At a switch-off, admission closes before a staged attempt is recovered. The staging-tag sweep runs whenever the lanes' switch is on, even after a restart.
  - *Lanes.*
    - `checked_base` is the main the lane's checks ran on (`START`), not the main of its latest plan.
    - A lane reads the switch again before every re-offer. Off, the landing pushes itself, as with the switch off.
    - Parallel `[batch]` members fetch main into `refs/batch/lane/<PR>`.
    - The site claim size is decided per claim, not at workflow start.
    - Each wait call is at most 3600 s.
  - *Settles.* The sweeps settle a landing in the store only when it is the publisher's (round 4: its journal, `publisher_landing`; round 3 read the switch in the landing's tree), never because the secret is set: with the switch never on, nothing asks the store. The store is settled before the site's credit state is written. A file whose store settle failed is recorded `owed`, not credited. Only landings the site acknowledged are marked `reported` in the outbox; the replay reports the others again.
- **Round 4.**
  - *One revision per pull request.* A plan holds at most one head of a pull-request number, across PR and `[batch]` rows (the earliest filed; another head waits for a later turn). The final GraphQL guard reads each number once per snapshot.
  - *Who supplies a prerequisite.* A prerequisite another member lands counts only when that member is of the row's own check (the same `[site]` claim), or lands exactly the version at `checked_base`. Another lane's version is `prerequisite-changed`. "Absent and not pending" reads every undecided row of the store, not just the turn's selection.
  - *Reasons.* A returned reason may name a file of any length the store accepts (no 200-character cap).
  - *Cut-over barrier.* With the switch off, the sole publisher holds `writer-block-main` while a staged attempt is unresolved and until `drain()` has returned every row; it recovers under the main lock, and on exit leaves the barrier in place for the next writer while an attempt is staged.
  - *Unknown filing time.* An undecided PR row of unknown filing time (028-era) is given back to review each turn and never published as it is; the re-review offers it again with its `createdAt`.
  - *Journal names landings.* A lane receipt's commit message lists `Landed: <commit>` for every `[batch]`/`[site]` commit it journals. The lanes' sweeps settle a landing only when the journal names it (`publisher_landing`), not by `.github/publisher-lanes` (the publisher lands rows still queued after the switch went off). An unreadable journal settles nothing and records the site credit `owed`.
  - *Site lane.* A merged answer whose commit cannot be fetched is not recorded landed (the row stays offered; the replay checks each receipt's `Receipt:` line and file in the commit before marking it merged). A row left undecided is waited for (sliced, `lane_wait`) before the switch is read again, and its files are never pushed meanwhile; a receipt offered under another claim is never pushed. The publisher gets the queue's head, as a push would (files kept before go alone; a refused group stays split), and a staging push declined for some files splits the group instead of stopping the handoff.
  - *Staging sweep.* Also runs when the store holds `[site]` rows undecided or decided in the last week.
- **Round 5.**
  - *No remote call while off.* Every `[batch]`/`[site]` commit the publisher builds ends with the line `Published-by: oma-sole-publisher` (`writer_publish.PUBLISHED_BY`, `batch_lib.sh PUBLISHED_BY`). `publisher_landing` reads the journal only for a commit that carries it; any other commit is "not the publisher's" from the commit alone. So with both switches off and no publisher history, the batch and site sweeps (and every `CREDIT_ONLY` child) make exactly main's git and gh calls, and an unreachable GitHub never turns a lane's own landing into `owed`. The line is only a filter: the journal still decides. The journal is read once per run (`PUBLISHER_JOURNAL_DIR`, shared with the sweep's children), shallow (from a day before the oldest landing asked about), into a bare repository of its own, never the lane's clone.
  - *Recovered landings settle.* A site run that takes a publisher landing from main's history ("landed earlier") settles its store credit even when the run offered nothing itself. If the journal cannot be read, that file's credit is `owed`.
  - *Restart with the control off.* The ordinary writer (`writer_publish.Publisher`) gives every undecided `[batch]`/`[site]` row back to its lane (`publisher-off`) when no staged attempt is open and the sole publisher's control is off. Rows offered before a restart, or in an admission window a previous process left open, no longer stay undecided.
  - *Lost offer answer.* A `[site]` offer whose answer is lost (`refused error`) becomes the run's pending row. The next wave waits for its decision before it reads the switch; a row the store never took answers `returned missing`.
- **Round 6.**
  - *Whose landing: the store, not GitHub.* The journal read of rounds 4-5 is gone (`publisher_journal_read`, `PUBLISHER_JOURNAL_DIR`). Whether a commit on main is the sole publisher's `[batch]`/`[site]` landing is the decision store's own record: migration 035 `merger_handoff.publisher_landings(commits)` names each commit a batch or site row landed in, `confirmed` (its credit exists: `confirm()` ran) or `staged` (a member's merge in the staged attempt: pushed, perhaps, and not confirmed yet). CLI: `writer_admission.py publisher-landings` (commits on stdin; prints `store 028` on a store without 035, else `store 035` and `<commit> confirmed|staged` lines). The lanes ask it through `publisher_landings_load` (`tools/batch_lib.sh`), ONE call per sweep for every commit it is about to credit: the batch sweep for every `[batch]` commit of its window (the answers go to `PUBLISHER_LANDINGS_FILE`, which its `CREDIT_ONLY` children read, so they ask nothing), the site sweep for every owed landing, a site run for every landing it did not push itself and was not answered `merged` for (landed earlier, a `SITE_SPLIT=land` rerun's own landing, one found on main, the claim job's). No GitHub call is added to any sweep.
  - *When the store is asked.* Only with its secret (`OMA_WRITER_PG_URL`; `PUBLISHER_CLI` in tests) and only when there is a commit to ask about. The first call of a run also reads the catalog; on a 028-only store the answer `store 028` is kept for the run (`PUBLISHER_STORE`, exported to the sweep's children) and nothing more is asked: every commit is then a lane's own, main's behaviour. With no secret nothing is asked at all. A store that cannot be read decides nothing: those credits stay `owed` (the site's) or unsettled (the batch's paid marker brings the sweep back).
  - *"none" is not settled.* `settle-items` answers `none` for a landing whose attempt is staged and not confirmed (no credit row yet). The lanes now read the answers (`settle_answers_ok`): only `settled`/`partial` count. A site file whose settle answered `none` is recorded `owed`, not credited, and the outbox's replay keeps it `credited` until a settle answers; the batch's paid sweep settles its paid publisher landings at every sweep until the store answers `settled`.
  - *The `Published-by` line* is still written by the publisher, as a hint for people reading main. Nothing decides by it. (Round 7: the lanes decide by it whether to ask the store.)
  - *Barrier around a sole-publisher push.* `_publish_chain` raises `writer-block-main` before its stage and lifts it only once nothing is staged and the switch is still on; a publisher killed after its push leaves it up for `recover()` (or `drain()` after a switch-off).
  - *Same-claim restart.* A `SITE_SPLIT=land` rerun takes a row an earlier run of the same claim offered and that is still undecided in the outbox as its pending row (`lane_restore_pending`), waited for before the switch is read; the push path refuses any receipt offered and undecided under any claim, this one included (`outbox_offered_any`).
- **Round 7.**
  - *Whose landing: the commit first, then the store.* `publisher_landing` / `publisher_landings_load` (`tools/batch_lib.sh`) first read the landing commit itself, locally (`publisher_line`: `git cat-file` and `git log --no-walk`, no remote call). A commit WITHOUT the line `Published-by: oma-sole-publisher` is a lane's own push: main's behaviour, with no store call whatever the secret, the URL or the store's health. So with both switches off, a store outage, a bad CA or a missing grant changes nothing. A commit WITH the line needs the store's answer (`publisher-landings`, as in round 6). No secret, a store that cannot be read, `store 028`, or `store unknown` all mean unknown (`2`): nothing is settled, a site credit is recorded `owed`, and the sweep asks again. A line-carrying commit is never taken as a lane's own.
  - *Assumption.* The sole publisher has written the line on every `[batch]`/`[site]` commit since round 5 (`writer_publish.lane_commit`), and it has never run live. So no publisher landing without the line exists in production. Nothing else writes the line. If the publisher ever ran live before the line existed, those landings would be treated as lanes' own and their store credits would stay open (the 035 rollback refuses then, which shows it).
  - *Schema named explicitly.* 035 creates `merger_handoff.schema_version` with the row `('035', 7)`; the rollback drops it. `writer_admission.py publisher-landings` answers:
    - `store 028` when none of 035's tables exist;
    - `store 035` only when the row says revision 7 or later and `publisher_landings(text[])` exists;
    - otherwise `store unknown`: an earlier 035 that lacks the function, the row or that revision.
  - *Frontier deadlock-free.* `merger_handoff.eligible()` is used by `frontier`, `frontier_by_lane`, `pending`, and both `stage()` overloads. It returns the rows that are first on every one of their paths (the per-path rule). It also returns the head row (the earliest undecided row by `(filing_at, id)`) when the head's wait cannot end by itself: no row it transitively waits for is first on all its paths. That happens when per-file filing orders cross (A first on x, B first on y), or in any longer cycle. Properties:
    - While a row waits, some row is always eligible.
    - Eligible rows never share a path.
    - Otherwise the order is exactly the per-path order.
    - Tests: `test_writer_admission.py` (crossed pair, three-row cycle beside an unrelated row, a non-cycle wait that keeps the per-path order) and `test_publisher_recheck.py` (the real publisher lands the head of a crossed site/batch pair).
- **Owner secret.** Every `batch-pr.yml` step that lands or credits a row needs the repository secret `OMA_WRITER_PG_URL` and the variable `OMA_WRITER_PG_CA_PEM` (written to `OMA_WRITER_PG_CA_FILE`). Those steps are the work job, `site_claim`'s "Claim" (round 7: it credits a claim with no work, or one whose receipts all landed earlier) and `site_land`'s "Land, report and credit". Only the owner can set them. Without them, a lane under `use` finds the store unreachable and keeps its files' place. A credit of a line-carrying landing stays `owed` until a job with the secret credits it (the credit sweep); a lane's own landing never needs them.
