PR 2 response to round 4 (round 5 change), branch dedupe-2-onmain-purge, commit 8e956a9f9 (on 4c8b6d4db, base dedupe-1-main-index 595b943ff)

INTEGRATOR DECISION: implemented as written
- POST /api/submit refuses nothing because of the mirror. The already_on_main / not_shorter refusals and onMainRefusals are removed. The gen-guarded commit is also gone: MainGuard, CommitResult "main_moved", the `main` param of store.commit, sub_guard id 4, MemStore.mainGen/mainGuards. mainCommit at the top level is removed. Every file is receipted as before this PR, and the PROTOCOL `rejected` text is back to the base text.
- The answer carries advisory `mainHints: [{path, reason, mainCommit}]` (lib/submitcore.ts mainHints). It is read from one freshMainSnapshot after a successful commit, covers receipted files only, and fails open to no hints. A new PROTOCOL key, `mainHints`, says it is advisory.
- Hinted receipts become purge candidates promptly and boundedly. purgeCandidates has a TAIL stretch: the queued receipts after sub_meta 'purge_tail' (that is, everything received since the last purge, hinted receipts included), using half the scan budget left after the named paths. It reads from the (state, seq) index and waits at the first receipt received after the observation. The window sweep is unchanged. A hinted statement or reduction is still never offered while its co-submitted proof waits (PURGE_LONE).
- oma.sh: a hinted file is a receipted file (sent.tsv, leases, live: no PR; shadow: in the PR). site_hints prints "the site expects <file> to be rejected: already on main (...)" only when refs/oma/confirm-main, fetched after the POST, confirms it. The confirm logic is the old site_drop's. site.dropped, site_drop and release_dropped are removed, along with the PR fallback for refusals and the `|| die` appends they needed.
- Codex #1/#2 and Antigravity #1 are moot: nothing is refused, so co-submissions stay intact.

NON-BLOCKING NOTES
- Cursor only on confirm: purge_candidates writes nothing and returns `cursor` and `tail`. purge_confirm takes `cursor?`/`tail?` and stores them in the same D1 batch as the rejections. commit/observedAt are now required only with a confirmation, so an empty confirm can move the cursors. purge_run always sends purge_confirm after judging a whole offer, with the cursors. If it runs out of time while judging, it sends the confirmations without the cursors and stops. A lost round therefore moves nothing and is offered again.
- Time floors: a round starts only if `ms_end - now >= 20`, and a proof is judged only if `>= 15` is left. (ms_secs only guarantees 2 s, which was the bug.)
- SIGPIPE: diff-tree now writes to $PG_DIR/diff; grep (|| true) | awk 'NR<=500' caps it. $lastf (oma-purge-last) is written only after round 1's purge_confirm was answered and not skipped, with the offer judged whole. A skipped/closed or lost round leaves it, so the same paths are named again.
- oma.sh `|| die` on site.unresolved: that append only existed in site_drop, which is removed.

TESTS (run3.sh, plus a re-run of test_oma_batch after one expectation fix)
- submit.test.mjs 98/98.
  - Rewritten door tests: all receipted + hints; fail-open; earlier receipts; co-submission {statement, proof} and {reduction, proof} receipted together with the prerequisite hinted; one read after a conflict.
  - D1 regression: upstream removed a statement and lengthened a proof with the copy at the same commit/gen. All files are receipted with hints. The tail offers the hinted proofs (not the statement, whose proof waits). The job's fresh main confirms only the still-dead one, and purge_tail moves with the confirmation.
  - Cursors stored only by confirm (a lost round is offered again). The tail waits at the observation.
  - The window tests now pin purge_tail so they measure the window alone.
- mainindex.test.mjs 14/14: the route rejects bad cursor/tail and a confirmation without commit; an empty confirm stores the cursors; an offer writes none.
- test_site_purge.sh 27/27. New: cursors per confirm; an empty confirm with the cursor; a lost round re-names paths and oma-purge-last moves after a confirmed round; 600 changed paths give 500; no round with under 20 s; a partial judge sends no cursors.
- test_oma_batch.sh 96/0. New hint tests: live and shadow-site receipted; confirmed hint printed; stale, changed-during-POST and fetch-failed print nothing; the not_shorter-only shortcut.
- test_oma.sh 136/0; test_main_sync, test_batch_pr rc=0; test_site_batch only the 2 known tree-less sweep failures (as on base).

RECONCILIATION
- API to PR 1 unchanged: freshMainSnapshot, normLen, isShorter. MAIN_GEN_GUARD is no longer imported by the door (it stays in PR 1). The sub_guard table is PR 1's/base's; this PR no longer uses id 4.
- PR 3 / dedupe-all: submitenv mainIndexMaxAgeMs is unchanged except one doc line ("give hints" instead of "refuse"). The import conflict noted before is unchanged.
- The doc at /mnt/project-files/dedupe/pr-2.md is rewritten for the hint + tail + cursor-on-confirm behaviour (attribution lines, SPEEDUP_PLACEHOLDER and trailer kept).

INTEGRATION (on PR 1 round 5, 8f807e3dc): PR 1 now runs every bounded git call of the batch job in a process group of its own (run_grp). The purge's two reads of main's blob in pg_len (cat-file blob, hash-object) used a bare timeout(1); they go through run_grp too (commit "[site] dedupe on PR 1 round 5: the purge's blob reads in process groups of their own (run_grp)"). Every other timed git call of the purge already went through mgit, which is run_grp.
