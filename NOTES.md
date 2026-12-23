Implemented locally on `claude/tenx-proofs-shard-publisher`; HEAD remains `5cb9ea8adcc14b7d4dc699413ea1df64115f1039`. No network, installation, repository commit/push, PR creation, or Lean-source migration.

`OMA_PROOFS_SHARDED=1` is the only enabling value. Unset, `0`, and other values leave the legacy behavior in place. `OMA_SHARD_READ` is deliberately not reused: the parked implementation enables all three kinds, prefers flat paths, and fences cross-layout replacements, which does not fit this proofs-only logical/storage separation. The small callback-based resolver and duplicate-entry fencing adapt the useful parts of that branch; no wholesale merge or generic Git/HTTP adapter was imported.

Logical names remain `proofs/<stem>.lean` in admission, ownership/reservations, journal messages, receipts, D1, and credit. New proof storage is `proofs/<sha256(full ASCII stem)[:2]>/<stem>.lean`, using lowercase hex. Readers probe the shard first and the flat path second. Both entries present is a conflict, even for identical blobs, symlinks, or directories: no landing or credit. A lone existing flat proof is replaced in place until the bulk move; a lone sharded proof is replaced at its shard. A flat PR from before the move can replace a sharded incumbent. `proofs/README.md` remains top-level. Mapping primitives are generic; statements and reductions are not enabled.

Files changed:

- `tools/writer_layout.py`: the one canonical logical/storage helper, validation and duplicate-layout fence.
- `tools/writer_admission.py`: resolve immutable head/base and trusted lint-file storage; keep admitted identities logical.
- `tools/writer_paths.py`: bounded dual-candidate unresolved-head presence, with logical cache keys and conservative unknown answers.
- `tools/writer_publish.py`: logical live-worker ownership, cached tree resolution, sparse incumbent/replacement checks, logical lint presence, twins/ancestors within and across landing units, physical tree writes and independent readback, and the local credit-checkout handoff.
- `tools/group_commits.py`: ordinary PR-group source resolution, storage writes, conflict/twin filtering, and independent physical diff verification.
- `tools/writer_finalize.py`: resolve journal proof storage; recheck landing/current-main layouts for every credit attempt, including persisted pending rows.
- `tools/main_sync.py`: logical proof index keys and before/after comparison; pure moves cause no D1 key churn, duplicate layouts hold.
- `tools/writer_credit.py`: both credit transports verify local head/parent/landing/current-main evidence, derive logical added/modified status, and supply checked logical source bytes. Missing evidence holds without remote proof-source fallback.
- `tools/credit_retries.py`: publisher-only opt-in for logical proof metadata; ordinary retry parsing remains unchanged.
- `tools/merger_loop.sh`: export the enabled switch and include its reader modules in rollover only when enabled.
- `tests/test_writer_layout.py`, `tests/test_writer_shard_admission.py`, `tests/test_writer_shard_publish.py`, `tests/test_writer_shard_credit.py`: mapping, admission/ownership, publication, credit, and switch-off parity regressions.
- `tests/test_writer_finalize.py`, `tests/test_merger_loop.sh`: finalization/index and switch/rollover regressions.
- `NOTES.md`: this summary.

No existing switches/defaults changed. Existing mirror final-credit prerequisites remain `OMA_PUBLISHER_MIRROR=1`, `OMA_MIRROR_FINAL_CREDIT=1`, and publisher-scoped `OMA_MAIN_WRITER=sole-publisher`. `OMA_PUBLISHER_CREDIT_REPO` is an internal checkout pointer passed to the credit child only with sharding enabled, not an enable switch; other invocations use `root/base` and hold if evidence is missing.

Offline validation used Python `-B -I`, file-only Git transport, worktree-local temporary fixtures, disabled database flags, and already-installed GNU `date`. External network commands were blocked in the broad runs. Test fixtures created their own disposable local commits/remotes; this worktree was not committed or pushed.

| Writer / publisher suite | Passed | Skipped | Failed |
| --- | ---: | ---: | ---: |
| `test_writer_mirror.py` | 23 | 0 | 0 |
| `test_writer_mirror_r2.py` | 78 | 0 | 0 |
| `test_writer_handoff.py` | 39 | 0 | 0 |
| `test_writer_finalize.py` | 41 | 0 | 0 |
| `test_writer_publish_on.py` | 8 | 0 | 0 |
| `test_writer_reserve.py` | 3 | 0 | 0 |
| `test_writer_credit.py` offline subset | 26 | 13 | 1 |
| `run_publisher_offline.py` (publish, widen, admission, guard, recheck, receipts) | 169 | 74 | 0 |
| `test_writer_layout.py` | 12 | 0 | 0 |
| `test_writer_shard_admission.py` | 19 | 0 | 0 |
| `test_writer_shard_publish.py` | 16 | 0 | 0 |
| `test_writer_shard_credit.py` | 12 | 0 | 0 |
| **Total** | **446** | **87** | **1** |

The failure is unchanged `test_run_capped_also_stops_what_gnu_timeout_started`: about 6 seconds against a <4-second assertion on this Mac. Running that exact test with `writer_credit.py` loaded from `5cb9ea8` reproduces it (6.010 seconds); its implementation is unchanged.

Additional checks:

- `test_credit_retries.py`: 22 passed. Thus 468 Python tests passed including this dependency suite, without double-counting repeat runs.
- All four requested merger shell suites passed: `test_merger_loop.sh` (20 startup/export + 8 shard rollover + 3 checkpoint cases), `test_merger_spacing.sh` (spacing checks + 6 handoff cases), `test_merger_warm_restore.sh`, and `test_pending_publish.sh`. The last two do not emit numerical case counts.
- `test_main_sync_facts.sh`: all ten numbered scenarios passed with the shard switch OFF and ON, including Node parsing checks.
- Finalization also passed all 41 tests with sharding globally ON. Targeted regressions exercise both switch states; disabled admission/publication compares Git commands and generated trees/commit bytes directly with `5cb9ea8`, including `OMA_SHARD_READ=1` while the new switch is off.
- Changed Python files compile in memory; changed shell files pass `bash -n`; `git diff --check` passes.

Unavailable/excluded checks: 87 PostgreSQL cases skipped; five publisher local-HTTPS tests excluded by `run_publisher_offline.py`. Four credit transport/socket cases excluded: `test_bulk_prepares_with_the_real_credit_sh`, `test_bulk_reads_the_merged_files_in_one_graphql_query_and_credit_sh_reads_no_github`, `test_ledger_raw_read_ends_by_its_end_and_writes_no_line`, and `test_bulk_slow_raw_read_falls_through_before_the_cap_and_the_row_is_not_sent`. Both extra writer shell suites were attempted: `test_writer_trial.sh` passed trial-control checks then stopped at missing `flock`; `test_writer_admission_shadow.sh` stopped at missing `flock`. Full `test_main_sync.sh` requires a local HTTP server and was not run. Live PostgreSQL/GitHub/R2 and external accept-mirror integration were not run. No dependency installation was attempted.

Mirror audit:

| Component | Result / required change |
| --- | --- |
| `writer_mirror.py` bundles and manifest | Full Git objects, checksums, tips and connectivity are path-independent. Existing sparse exclusion `!/proofs/` covers shards. No format change needed. |
| `HeadIndex` | PR/head/base/count/author metadata, no proof path keys. No index change needed. |
| Unresolved heads and worker leases | Changed publisher presence/ownership comparisons to retain logical keys while reading both storage candidates. |
| Publisher diffs | Changed both commit builders/readback, credit evidence and main-index delta normalization. Journal identities stay logical. |
| Accept-mirror watched-path diff | No implementation is present in this worktree. Older/direct retip consumers must normalize physical diff paths or expand logical watched paths to both candidates. They were not imported or edited. |
| External final-credit adapter | `tools/accept_mirror.py` is absent here. The sibling `mirror-final-credit-r2` adapter's `tree_blob()` is flat-only and still needs this resolver. With that unmodified adapter, sharded finalization holds. Tests inject the finalization interface; they do not establish end-to-end external readiness. |
| Other readers/writers | Client/checker workflows, direct site/batch writers, sweeper/history and audit/backfill discovery still need their coordinated proofs-reader rollout. Statements/reductions remain out of scope. |

Review-count discrepancy: the supplied R1 Neon review has ten P1s; R2 verifies those and lists **five** remaining P1s, not four. The four remaining findings named P1-1 through P1-4, plus the fifth, are assessed below. These assessments do not claim external code was fixed by this publisher-only branch.

| R2 Neon finding | Applies to new design? / handling |
| --- | --- |
| P1-1: Worker source trust/payload fallback disabled, causing credit storms/stalls | That code was not ported. Publisher credit retains logical payloads and supplies verified local source bytes; no Worker trust/fallback setting changes. External verifier readiness still requires coordination. |
| P1-2: retip compares physical diffs to logical watched paths | Still a required external reader fix. Its reported sharded-statement scenario cannot arise from this proofs-only switch. Publisher checks pinned prerequisites and proof candidates directly, then verifies the landed tree. |
| P1-3: one cross-layout receipt aborts an entire remote-wave claim | Logical receipts over a single sharded incumbent are supported replacements here. Actual dual layouts hold the affected row/receipt; lane construction and journal finalization isolate failures. External remote-wave producer code is unchanged. |
| P1-4: unpinned backlog merge API can create both layouts | Existing sole-publisher ownership guards in `backlog_pass.sh` and `merger_spacing.sh` block that API while the publisher owns main. New publisher writes use pinned trees and leased atomic pushes. Ordinary/direct writers are not made shard-ready by this branch. |
| P1-5: Leanfast sparse checkout omits helper | External workflow issue, not ported. Publisher helper availability/rollover is covered; no generic adapter was inserted into that workflow. |

For completeness, the original R1 Neon P1s:

| R1 finding | Applicability / handling |
| --- | --- |
| 1: batch shorter replacement gets first-solve credit | Still relevant to classification. Publisher writes/verifies physical `M`, and its PR credit derives logical `modified` from the incumbent; external batch/backfill credit remains a rollout dependency. |
| 2: `lane_commit` crashes replacing a sharded incumbent | Fixed here by resolving write/readback paths; flat and sharded incumbents and pre-move flat PRs are tested. |
| 3: single-PR client/verdict cross-layout replacement | Publisher admission/recheck/group building supports logical offers and old flat heads; actual duplicate source layouts hold. Client/verdict rollout remains external. |
| 4: `show-ref` rejected by generic Git adapter | Does not apply: no generic Git adapter was ported. |
| 5: generic probe exception/lazy-fetch behavior | Does not apply to that adapter: it was not ported. New bounded lookup failures propagate to holds. |
| 6: sharded library change mistaken for independent addition | Not enabled: statements/reductions and their existing library checks are unchanged. |
| 7: batch checker reads raw dependency path | Reported statement/reduction paths do not move in this branch; external checker rollout is separate. |
| 8: prerequisite history only checks flat path | Prerequisite statements/reductions do not move here. Their future migration still needs this fix. |
| 9: OEIS statement-manifest keys change | Not applicable now: statements remain flat and no build/manifest files change. |
| 10: sweeper history ignores sharded proof paths | Still applies to the external sweeper; it must gain dual-path history reads before rollout. No sweeper changes here. |

Open rollout questions: coordinate the absent accept-mirror adapter, watched-path consumers and other proof readers/writers before enabling in production; keep sole-publisher ownership during the rollout. This is a local publisher implementation, not a bulk move or deployment. The eventual `[infra]` PR requires a maintainer/manual merge.
