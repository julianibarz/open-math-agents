All four requested P1s and the two specified P2s are fixed locally on `claude/tenx-proofs-shard-publisher`. HEAD remains `a83a5c3b2c644a5daa5927a0e6988229e25726e9`. No network access, installation, worktree commit/push, PR creation, or proof migration was performed. Tests used disposable local Git fixtures, including file-only fixture pushes.

The accepted rule is preserved: both layouts hold that stem, even with identical blobs. Index snapshots record conflicts per logical stem and retain presence with `normLen: null`; the representative blob is not permission to land or credit either layout. Other stems continue syncing and finalizing. Twin/ancestor checks count presence in either layout as already proved. Large snapshots use one tree traversal with bounded argv; the real-Git regression moving 81,000 synthetic names produces no logical delta.

Credit launches now share the selected publisher checkout, including mirror, non-mirror, and replacement checkouts. Confirmed main is recorded before credits become claimable. Enabled non-mirror fetches retain history and repair inherited shallow checkouts; bootstrap credit passes leave rows unclaimed until the checkout is ready. Review-state and evidence lookups accept logical or valid storage paths. Publisher reads normalize saved/live writer turns without rewriting their files.

Files changed:

- `tools/main_sync.py`: per-stem conflicts, presence without length evidence, conflict recovery/backfill handling, bounded bulk-move queries, and directory-alternate handling.
- `tools/writer_finalize.py`: isolated-mode helper loading; existing per-receipt holds work with the non-aborting index sync.
- `tools/writer_publish.py`: saved/live turn normalization, twin presence checks, retained credit history, and confirmed main refs.
- `tools/group_commits.py`: conflicted twins count as already proved without blocking unrelated PRs.
- `tools/merger_loop.sh`: export the selected credit checkout, clear stale selections on restart, and avoid launching retries without a selection.
- `tools/writer_credit.py`: check checkout readiness before claiming credits.
- `tools/writer_admission.py`: normalize review-state paths and match intake/API evidence across valid candidates.
- `tests/test_writer_finalize.py`, `tests/test_writer_shard_admission.py`, `tests/test_writer_shard_publish.py`, `tests/test_writer_shard_credit.py`, new `tests/test_writer_shard_sync.py`, and `tests/test_merger_loop.sh`: regressions for these fixes.
- `NOTES.md`: this summary.

`OMA_PROOFS_SHARDED=1` remains the sole opt-in. Unset, `0`, and other values remain off; `OMA_SHARD_READ` does not enable it. `OMA_PUBLISHER_CREDIT_REPO` is an internal checkout pointer, not an enable switch. Existing mirror/final-credit switches and defaults are unchanged. Switch-off comparisons against `5cb9ea8` pass for admission requests/Git calls, publication trees/commit bytes, and index queries/payloads; disabled credit/fetch/ownership paths are also covered.

Offline validation used Python `-B -I`, file-only Git transport, disabled database tests, installed GNU `date`, and blocked external transports. Counts below are unique completed tests, excluding repeat runs.

| Suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 42 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_credit.py` offline subset | 26 | 13 | 1 |
| Publisher offline group: publish, widen, admission, guard, recheck, receipts | 169 | 74 | 0 |
| `test_writer_layout.py` | 12 | 0 | 0 |
| `test_writer_shard_admission.py` | 22 | 0 | 0 |
| `test_writer_shard_publish.py` | 17 | 0 | 0 |
| `test_writer_shard_credit.py` | 17 | 0 | 0 |
| `test_writer_shard_sync.py` | 4 | 0 | 0 |
| `test_credit_retries.py` | 22 | 0 | 0 |
| **Total** | **482** | **87** | **1** |

The failure is the existing macOS `test_run_capped_also_stops_what_gnu_timeout_started`: approximately 6 seconds against a less-than-4-second assertion. The exact test also fails at approximately 6 seconds with `writer_credit.py` loaded from `5cb9ea8`; the timed implementation is unchanged.

All four requested merger shell suites passed: `test_merger_loop.sh` (36 numbered cases: 20 startup/export, 8 rollover, 3 checkpoint, 5 credit-selection), `test_merger_spacing.sh` (spacing checks and 6 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh` (the latter two do not report case counts). `test_main_sync_facts.sh` passed all 10 scenarios with sharding OFF and ON, including Node parsing checks. Changed Python files compile in memory; changed shell files pass `bash -n`; `git diff --check` passes. Both protected files match HEAD byte for byte.

Unavailable/excluded checks: 87 PostgreSQL cases skipped; five publisher local-HTTPS cases and four credit transport/socket cases excluded. The credit exclusions were `test_bulk_prepares_with_the_real_credit_sh`, `test_bulk_reads_the_merged_files_in_one_graphql_query_and_credit_sh_reads_no_github`, `test_ledger_raw_read_ends_by_its_end_and_writes_no_line`, and `test_bulk_slow_raw_read_falls_through_before_the_cap_and_the_row_is_not_sent`. Extra shell suites `test_writer_trial.sh` and `test_writer_admission_shadow.sh` were attempted but could not complete because `flock` is unavailable. Full `test_main_sync.sh` requires a local HTTP server and was not run. Live PostgreSQL/GitHub/R2 and external accept-mirror integration were not run.

Remaining coordination/open questions:

- `tools/merger_turn.py` was not edited. Its shared saved-turn parser, checkpoint/restore, and lease comparisons still need switch-gated logical normalization. A shared normalization hook would let the other team remove the temporary publisher-side reader duplication.
- `tools/verdict_one.sh` was not edited. Its `state` call is now accepted by admission. The coordinated worker rollout should write logical identities in `publish_order_path` and `intake_keep_turn`, compare those identities logically, and keep physical paths for source/lint reads.
- Mirror bundles and `HeadIndex` remain path-independent. The absent accept-mirror adapter and external watched-path/proof-reader rollout remain dependencies; this work does not establish their end-to-end readiness. The other, unrequested review P2s concerning subprocess cost and mode hardening remain outside this round.
- The first enabled non-mirror observation may need a full-history fetch under the existing timeout. If unavailable, credits remain unclaimed until recovery succeeds.

The eventual `[infra]` PR requires a maintainer/manual merge. No PR was created.
