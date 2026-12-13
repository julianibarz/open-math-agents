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

## Phase B shadow store (PB1, migration 034)

1. Apply [migration 034](../supabase/pending-review/034_publisher.sql) on top of 028 (`psql -1 -v ON_ERROR_STOP=1 -f`), then re-run the `grant` block above: 034 adds `review_file` and `publisher_limits` and replaces `offer`. Limits live in `merger_handoff.publisher_limits` (one row), not in code.
2. Put `shadow <expiry-unix-second>` in `.github/merger-publisher` on `main`. Every review slot then runs `writer_admission.py offer ... --shadow` after an accepted decision, before today's merge, which is unchanged. The offer writes a row with disposition `shadow` that is never pending, staged, credited or blocking. Each offer logs one `vlog.txt` line, `#<pr> <head> shadow offer: <status> <ms>ms`. An offer is cut off after 3 s (`OMA_PUBLISHER_SHADOW_TIMEOUT`). A timeout or an offer slower than 2 s skips offers for the next minute. Any failure only logs.
3. Measure the offer latency from those lines (p50/p99, target under 100 ms) and the parity of shadow rows against first-parent merges. `merger_handoff.prune_shadow(interval '7 days')` drops old shadow rows.
4. Roll back: delete `.github/merger-publisher`, or write `off`. Without the file nothing is offered. [034_publisher_rollback.sql](../supabase/pending-review/034_publisher_rollback.sql) restores 028. It refuses while batch or site rows exist.

## Sole publisher (Phase B, PB3)

`.github/merger-publisher` holds `use <expiry-unix-second> [width]`. While it says `use` (and `tools/merge_by_git` is on main), `tools/writer_publish.py` runs as the only writer to `main` for the PR lane. Absent, `off`, `shadow`, expired or malformed: today's path, unchanged. The width is the chain length per push, 1 to 60, default 60.

- Review slots offer each accepted, re-linted decision (`tools/publisher_offer.sh`, `writer_admission.py offer-lane`) and end: exit 0 on `acknowledged`, `merged` or `conflict`; exit 75 with the review row and its file turn kept on `full`, `closed`, `retry` or any error. The dispatcher re-reviews such a row and does not count it as a failure.
- `git_merge.sh` is inert: a new request exits 3 (`publisher owns main`), and a leader hands every waiting request back (DEFER). A slot whose request comes back that way offers its decision instead of discarding it.
- The publisher owns `/tmp/oma-last-group-push` (plus `.publisher` with the last push's start). It takes only the gap (`.github/merger-push-gap`, at least 30 s) and the push kill (`MERGER_PUSH_KILL`, 150 s) from `merger_spacing.sh`. A turn starts a gap after the previous push started. It writes none of `writer-block-main`, `writer-next-push`, `writer-has-claims` or `writer-publisher-ready`, and removes them once no attempt is staged.
- Admission is kept open by its own thread: `admit_until = now() + 15 min`, refreshed once a minute, whatever a turn is doing.
- Between turns it selects the earliest-filed undecided row per path (`merger_handoff.frontier`), fetches missing heads and checks new rows with `inputs_match` (trusted lint with `--id-cache`) in a process pool, each worker in its own worktree (`OMA_PUBLISHER_PREPARE_WORKERS`, default 4; 0 checks serially). Results are cached by `(main, review inputs)`; only a `main` moved by another writer invalidates them.
- A turn: one `ls-remote`, the prepared rows, one GraphQL eligibility read per 32 members, the chain build, `stage(plan, gap)`, one atomic push (timeout: the push kill), reconcile, `confirm`, then credit is handed to `writer_credit.py`. `publisher-status.json` records turns, rebuilds, merges and push seconds.

Requires migration 034 (lane columns, `review_file`, `publisher_limits`, `frontier`, the two-argument `stage`, the 15-minute `admission` and a `release_fenced` hold of at least the push kill) and the `offer-lane` CLI.

### Cut-over

1. Apply 034 and run PB1 (shadow offers) for at least 2 h with parity of at least 99.9%. Keep `OMA_WRITER_PG_URL` configured. Record the 30-minute baseline of first-parent merges, pushes and merges per push.
2. In one PR, add `.github/merger-publisher` with `use <expiry> 60` and remove `.github/merger-dedicated-writer` if it is present. The expiry must fall inside the runner's deadline; the publisher also stops admitting at the runner's `END`.
3. Ordinary groups drain on their own. Slots that see the control offer instead of calling `git_merge.sh`. A request already in the spool is handed back by the now-inert leader and offered. A push in flight finishes: the publisher's clock starts from its end stamp. At its next refresh (at most 120 s) the dispatcher sees the control, enables the store (restarting in place if needed) and starts the publisher, which fences `merger-writer-owner` and opens admission. Offers made before then answer `closed` and are retried (exit 75).
4. Watch `merger_out.txt` (`sole publisher:` lines), `publisher-status.json`, `vlog.txt` exit codes (0 and 75 only after an acceptance), pending depth and the oldest pending age, for at least 2 h before PB4.

### Roll back and drain

1. Delete `.github/merger-publisher` (or let it expire). The publisher reconciles or fences any staged attempt, closes admission, returns every undecided PR-lane review to ordinary review (`return_to_review`: review row, file turn, disposition `retry`), and exits. Slots use `git_merge.sh` again as soon as they see the control gone. The ordinary leader respects the publisher's last clock stamp.
2. Keep the database secret until `writer_credit.py` has acknowledged every credit. Then retire the owner ref with the teardown above.

## Lanes through the publisher (Phase B, PB4)

`.github/publisher-lanes` on `main` holds `use <expiry-unix-second>`. It needs the sole publisher (`merger-publisher use`) to be running. Absent, `off`, `shadow` or expired: the `[batch]` and `[site]` lanes push themselves, as before.

- A lane offers ONE row per landing (`writer_admission.py offer-lane batch <pr> <head> <PR created_at>` or `offer-lane site <claim> <receipt-set key> <earliest receivedAt>`), then waits for its decision (`wait`, 1200 s at most). `files[].mode` is the review mode, as in the PR lane: `new`, or `replace` for a shorter proof of one already on main. The request also carries the lane's `commit`, its `message` and `objects_ref`. For `[batch]` that ref is `refs/pull/<n>/head`. For `[site]` it is the staging tag `refs/tags/oma-lane/site/<claim>/<commit12>`. These go to `review.landing`, which offer does not compare.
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

  The lane plans again. An offer of the same key replaces a returned row. `conflict` means only that the stored row is live and has other inputs: the lane waits on it.
- The publisher does not report landings to `/api/queue` and does not credit the lanes' rows. The lanes do both on the returned commit. They then settle the store's credit of the row with `writer_admission.py settle <lane> <ref_key> <head>` (`claim_credit_lane`, `acknowledge_credit`). Without that, unsettled credits reach `credit_stop` and offers answer `full`.
- Staging tags of decided rows, and tags no row names after 10 minutes, are deleted by the publisher's sweep: at most one `ls-remote` and one push every 10 minutes.
- At cut-over set `update merger_handoff.publisher_limits set cooldown_seconds = 0`. The sole publisher's `stage(plan, gap)` is start-based and never reads it. `release_fenced` still holds at least 310 s. Set it back to 90 when you return to the dedicated writer.
