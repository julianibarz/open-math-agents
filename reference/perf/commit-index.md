# Perf-relevant upstream commits, Nov 25 - Dec 18, 2026

This index was built from commit messages and repo docs. PR bodies weren't read, because GitHub throttled the PR
list. Each entry gives: date, sha, change, then the measured effect or reason. "(notes)" means the sha comes from an
operator change log and was not re-checked. Use it to find the commit behind a behaviour, or to see whether
something was already tried.

## Checking
- 11-27 e6c1fc13549: the Lean/Mathlib cache is filled once on main and only restored in PRs. Stopped the per-PR
  re-download.
- 11-27 96e63db8f18: prebuild the formal-conjectures shared libs (266 modules). They had been ~2-3 min of a
  ~5 min check.
- 11-27 889229ce1e8: check-proof restores a prebuilt tree and uses a sparse depth-2 checkout. Over 909 runs, PRs
  waited ~54 min in the queue for ~140 s of work. 37% of runner time was the 3.1 GB cache restore.
- 11-27 ca2971b623e: refuse a proof that is already on main before compiling it.
- 11-28 a3bf7907ff8: the batch checker restores the tree once, then checks many PRs, each in a bubblewrap sandbox.
  check-proof had spent ~80 of ~110 s per PR restoring.
- 11-28 39d8fb04fba: shards 4 -> 8; compiler log capped at 6,000 chars (argv over 128 KB emptied verdicts).
- 11-28 several commits: shards 16 -> 32 -> 64 -> 96 -> back to 64. At 3 Lean processes per 16 GB, runners were
  killed; 96 shards starved check-proof (315 queued).
- 11-30 e11d6802b4d: pinned refs on all shards. Unpinned shards had spent 66-85 of 90 min fetching ~35k merge
  refs.
- 11-30 25246988aaf: apply the shortest-proof rule before compiling.
- 12-01 7b9e73bf482: re-list refs/pull/* every 600 s instead of 60 s (~220k refs, ~14 MB per listing).
- 12-02 0ee74e86b56: fetch commit objects only; use the PR head instead of the merge commit when equivalent.
- 12-05..07 cad83dc155e, acaf56f3b96, 4a60bae85ee: fast-checker client plus a live shadow run every 30 min.
- 12-07 df67a5ede02: an OOM (exit 137) ends the check; a solo check gets 13 GB.
- 12-08 68152492bc8, 9d37c417fdc, 077842cc335: batch-check asks the checking server first and trusts only its
  accepts.
- 12-09 3d44b2d8276: cap merge-ref describes per pass (BATCH_DESCRIBE_MAX).
- 12-16 e5c1103990a: land audit, a stock re-check of fast-checker landings with auto-stop on mismatch (shadow).
- 12-16 56ee09ec952: close a batch that OOMs alone 3 times at the same head.

## Merger
- 11-27 d1eff349e68: one long-running merger job instead of one verdict.yml job per proof. This freed about half
  the runner queue.
- 11-27 e14ef9e6ffe: poll only in-progress runs. Before, ~1,500 calls/h drained the budget in 23 min.
- 11-27 2f6b301d76b: standby hand-over. A successor had waited 1-2 h in the runner queue.
- 11-28 10ce4dcca4d: merge by git (main tree + checked blob, PR head as 2nd parent). Before: 508 merges/h, capped
  by ~5,000 calls/h. After: 1 call per accepted PR.
- 11-28 2ed0bece7b9: global main lock, 8 slots. Removed push races.
- 11-28 fd727ac86da, 45a5d7e65f8: group commit (one fetch, chained merges, one push); push.negotiate.
- 11-28 e9846eae5ee: re-sync the 400 MB slot copy only on a tools/ change or every 15 min.
- 11-28 slots 24 -> 32 -> 40 -> back to 32. At 40: ~34 verdicts/min, against ~64 at 32.
- 11-29 eb57becdb49: at most one group push every 90 s, 16 slots, `.github/merger-push-gap`. ~3,200 merge commits
  in 2 h broke GitHub's event pipeline.
- 11-29 ce9f36335e7: prune base/.git every 20 min. Two mergers had died of a full disk.
- 12-01 acbc019d779: push gap 300 -> 120 s. At 300 s it did ~150 merges/h.
- 12-01 df4c117b765: bound the pushes and fetches that GitHub leaves hanging.
- 12-01 b10a63a7500: find the landed group with a commits-only graph. The depth-1000 fetch took over 300 s.
- 12-01 9ca7c27c512: narrow head reads. Each head check had pulled a ~14 MB ref advertisement.
- 12-01 88983b8ebfa: back off admissions while GitHub fails reads. 91 of 96 attempts had died in 4 min.
- 12-04 cadf10eb157: count the push gap from push start. Workers had waited 200-380 s.
- 12-04 34799062dd1: take PR heads from slots when a fetch fails. Most exit-124s were GitHub waits.
- 12-08 7bc279ef756, bd05d505e39: size review slots from shared git packs (48-slot trial).
- 12-11 0fb42989171, 9721ad36081: non-blocking slot refresh; sparse copies priced at sparse size.
- 12-12 32b1192e702: push kill 90 -> 150 s, plus a landed check on cut pushes.
- 12-13 c6ec43075a3: review pass hourly, stop on the first 429; `timeout -k 30 1200`.
- 12-16 06c8b1d33a0: pause admissions on gitmon fail-fast.
- 12-16 3b9b762e3b8: confirm refs with one GraphQL query; pause PR git reads while refused. 15:11-15:48Z: 82 of 94
  runs failed while 97% of the API budget sat unused.
- 12-16 c4eb056758f: keep recent mains in the runner base (lint-keep).
- 12-17 a547d3b9738: per-worker merge-step timings (measurement only).
- 12-17 0f59b0c, 65e7440, 7500660 (notes): one pack thread for groups of 4 or more; FASTPACK; slot-batch timeout
  15 -> 60 s.
- 12-18 12222eab910, 43bdb127d28: intake reads batch-checker rows; new-job hand-over.

## Batch PRs and landing
- 12-01 4012ad90c4e: open-batch map time-boxed to 240 s. About 880 batches had taken over 10 min.
- 12-07 e1c126bee9e: one shared open-batch list published as a tag. 8 jobs searching ~8,000 batches each had hit
  the secondary rate limit.
- 12-09 de5ba4a0d57: `--land-group` plans first, then waits for the merger's turn.
- 12-09 5ba8183f74f: BATCH_STARVED_GAP 480 s while the merger is starved.
- 12-12 c8cf29ed2e8, 5a50ecc474d: cap the batch wait for the merger; a one-file batch goes as a single PR.
- 12-13 e7820d5f617: `ls-remote --heads`, `fetch --no-tags`, one refs/pull/*/head listing (~1 KB instead of
  ~20 MB).
- 12-13 25819cc3c45: the restart check ignores runs queued for more than 30 min (a ghost run had blocked the loop
  overnight).
- 12-17..18 cd9f0aa5a82, 505ae071e46, dcc52052053: shared PR-heads tag (BATCH_HEADS_SHARE, off).

## Site lanes
- 12-04 adbcb316593: two site lanes while the queue is 500 or more. ~55 files/h landed against 600-800/h arriving.
- 12-05 a21a9d3c381: site lanes get their own concurrency groups. The previous median wait was 53.8 min.
- 12-09 0d67615fb94: tree-less clones. 3 clones had taken 19 min of a 26.8 min run.
- 12-09 b850637624b: fewer, bigger [site] pushes. Site had taken 19-21 of the 24 push slots per hour.
- 12-09 bd4cb117992: SITE_CLAIMS_PER_PASS=0 in loop shards.
- 12-12 6dfad005f25, e027560bfc1: SITE_LAND_YIELD_CAP 600 s; claims on shards 0 and 1.
- 12-17 3fbb5c5bf3d: an unlandable batch no longer holds site files.
- 12-18 c43cbc09c5e, 0af43bcca28: site gate (off by default); plan budget 5 -> 20 min.

## Publisher, intake, credit
- 12-12 75872d4ed6d: fence delayed publishers.
- 12-17 e7f7026 (notes): Phase B/C stack merged, switches off.
- 12-18 cc38e73ee28: step 5A (publisher lanes, merged-source trust, bulk credit).
- 12-18 8f79ac5fe1f: the sole publisher fetches in chunks.
- 11-26 f0ff922dd6c: credit via GitHub OIDC. The anonymous API from Cloudflare is 60/h, shared.
- 11-30 418a28943d0: credit retries batched (60), parents first.
- 12-17 0a582ce (notes): OMA_CREDIT_BATCH=1.
- 12-18 82633db7276, 6bff1d74049: wait for the merge to be confirmed before credit; late-merge recovery.

## GitHub load
- 12-01 f70148c36ac, 56f5ea1d99f: sweep dead PRs every 3 h; stop at the first 403/429.
- 12-02 218225f8093: close-rejected at most 350/h, 2 s between writes.
- 12-12 945d40d1f42: proposal votes at most 80/h (the content-creation limit is ~500/h).
- 12-18 65244e08263: HF bucket uses jittered 429/503 retries and 8 parallel PUTs.

## Site runtime (Workers)
- 11-27 79ee12c2721: DB circuit breaker with a 4 s timeout and a 24 h last-good copy.
- 12-01 165e52d0bcd: ledger cache 30 s -> 5 min. CPU went from ~65,000 CPU-min/day back to ~50.
- 12-09 ff721a84c3a: ledger shared network-wide through KV.
- 12-11 2757eaa8b3b: compact solved list (14.7 -> 7.5 MB; stopped error 1102).
- 12-16 a38f65d461c, 4c198cdbc63: catalogue as a Text module (~40% less CPU); step subtree without sort.

## CI
- 12-07 32edec77e28, d6c43bc3fec: test.yml runs as 3 parallel jobs; site-remote in 6 shards (31 -> ~5 min).

## Reverted or dialled back (don't retry without a new hypothesis)

| Date | Change | Why it was undone |
|---|---|---|
| 11-28 | merger 40 slots -> 32 | 34 vs ~64 verdicts/min |
| 11-29 | unpaced 32 slots -> 16 + push gap | the event pipeline broke |
| 11-28 | batch 96 shards -> 64 | — |
| 12-01 | depth-1000 fetch -> commits-only graph | — |
| 12-11 | per-runner main mirror 96571b71d90, reverted 9160447d661 | refs p50 ~45 s -> 83-125 s |
| 12-16 | 60 s PR head-fetch bound df2c0894734 | reverted |
| 12-07 | search-API batch list -> shared tag list | — |
| 12-18 | sole publisher "use" | landings 0-19/h, rolled back |
