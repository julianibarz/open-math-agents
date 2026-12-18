# The single-PR merger (Dec 8-18, 2026)

Summary. The merger (backlog.yml job `merge`, `tools/merger_loop.sh` + `verdict_one.sh` + `git_merge.sh`) lands one
commit per single-proof PR, in paced group pushes to main. Between Dec 8 and Dec 18 it carried 70-90% of all proofs.
Its best hours were ~620 singles/h (Dec 12 10Z) and ~690-710 proofs/h with lanes. Most hours ran 100-400.
About 30 merger patches went in. Each won tens of proofs/h or fixed a stall, and five of them made things worse.
The design caps out (see "Why it caps out"). On Dec 17 the project owner stopped per-PR merger work unless it is
nearly free. Before touching the merger again, read "Lessons" and the regressions table.

Related: [lanes.md](lanes.md) ([batch]/[site] lanes, merger-yield), [history-dec08-18.md](history-dec08-18.md) (hourly numbers).

## How it works (as of main mid-Dec; check the code, it moves)
- **Dispatcher** `tools/merger_loop.sh`: one long Actions job (`MERGER_SECONDS` 19500, was 20100) on a hosted runner.
  It refreshes `$GITHUB_WORKSPACE/base` (main) every ~120 s and admits queued verdict rows into review **slots**. A
  standby run takes over near END (`tools/merger_takeover`, `merger_loop.sh` ~:145-183/:1833). If `merger_loop.sh`
  changes on main, the loop reloads itself in place (drains for up to 20 min). Any change to `git_merge.sh` or
  `merger_spacing.sh` forces every slot to re-copy (one dip).
- **Slots** (`tools/merger_workers.sh`): sparse copies of base, `.github/merger-pack-slots` `use 48|54 <expiry> budget`.
  They are refreshed every `.github/merger-slot-refresh` `use 1800|3600 <expiry>` seconds. The disk gate needs
  `free >= 3072 MiB + in-flight + need`.
- **Review** `tools/verdict_one.sh` (worker, `timeout 1200`): refs/head_files (PR head fetch), lint against main,
  filing-order check (same path in PR-number order, `MERGER_ORDER_WAIT` 300 s), then **premerge**. The worker then
  waits while `git_merge.sh` queues a request in the spool `$Q/req`.
- **Group writer** `tools/git_merge.sh`: a leader takes the waiting requests and fetches the PR heads (`fetch_group`, or
  slot objects via `fetch_slot_batch`). It builds one merge commit per PR (`commit-tree TREE -p TIP -p HEAD_SHA`, so
  it needs complete head objects), then pushes once. Pacing comes from `tools/merger_spacing.sh`: push gap
  `.github/merger-push-gap` = 180 s (floor 91 s), push kill `MERGER_PUSH_KILL` 150 s (90 s before Dec 12). After a
  failed push the shared clock is stamped about now+100.
- **Observability**: branch `merger-state` (`status.txt`: busy/slots/queue/disk lines; `vlog.txt`: last ~400 review lines
  with `Tphases`, ~20-40 min of history only). `merger_out.txt` is uploaded as a backlog.yml artifact only at run end.
  Ticks since Dec 17: `gmheadfetch/gmheadgot`, `gmslotfetch/gmslotgot/gmslotfail`, `gmleadalone`, `gmmainlocal`,
  `lintmiss_<reason>`, `gitreadskip`.

## Throughput model
merges/h = group rate x group size x share of the group that publishes.
- Group rate is at most 3600/(push gap + push time + leader fetch/build). With a 180 s gap that is <=20 pushes/h. In
  practice it was 18.5/h on Dec 12 and a group every ~4.6-15 min later on.
- Group size is capped by how many reviews reach premerge in one cycle. Each merged PR holds its slot until its group
  lands, so a group can't exceed the busy slots (48). Groups averaged 14-35.
- Measured slot time per merged review: 285 s on Dec 12, of which **209 s (67%) was waiting for the paced push**.
  The Dec 11 R1 and Dec 12 round-6/7 numbers say the same: 62-73%. Little's law check: ~300 merges/h at ~384 s held
  = ~32 busy slots, which matched the busy count.
- From Dec 13 on, the binding term was mostly **GitHub refusing the merger's own git reads** (gitmon
  `fail-fast:network`, haproxy 429/503, `HTTP 500 heavy server load`). Reviews failed before a verdict: 60-80% of
  runs on bad hours.

## Failure signatures (vlog/status line -> meaning -> what fixed it)
| Line | Meaning | Fix / switch |
|---|---|---|
| `durable group publication not confirmed` | ANY group DEFER (~20 paths); the whole group goes back to full review | depends on cause: push kill, lockref race, pooled additions (`merger-group-fetch`) |
| `writer cooldown` (exit 3) | a request built ALONE after a group push; writer pacing says no -> full re-review | alone-requeue (Dec 12), slot-batch fix (Dec 17) |
| `filing order: still waiting after 300s` | an earlier same-path review is itself waiting for a group; symptom, not cause | order deadline (Dec 9), post-order on-main read (Dec 12) |
| `gh: gitmon refuses to schedule us: fail-fast:network` | GitHub git backend throttling | cut git reads (waves 1/2a, lint-keep, api-refs, slot-batch) |
| `deferring checkout copy (X MiB free, Y needed with reserve)` | disk gate keeps slots cold, or deadlocks | warm-refresh, slot-clean |
| `cannot fetch the head` | worker or merge-step PR head fetch failed (heads are 15-62 MB) | never bound it at 60 s (Dec 16 regression) |
| `the pull request's head moved (refs/pull/N/head: unread)` | final ls-remote unanswered; a finished review is thrown away | API head check (api-refs, Dec 16) |
| `writer race:` / `cannot lock ref` | another writer moved main during the push | push-retry (Dec 9), merger-lockref (Dec 12) |
| `slot clean: skipped (lock or temporary pack)` | slot cleanup refused; disk refills | slot-clean-stale (Dec 12) |
| `github backoff: N of M worker reads failed ...; cap C, admissions paused` | admission back-off | `.github/merger-git-backoff` (rolled back Dec 16) |

## Fixes that went in (carry commit on upstream main; rollback)
| UTC carried | Fix (fork branch head) | What | Measured effect |
|---|---|---|---|
| Dec 9 ~13:11 | merger-order-deadline 5881947ac (+ batch-describe-window) as 083ea70f | filing-order wait gives up at 300 s and keeps order; hung GitHub read bounded at 60 s | verdicts/10 min 15-31 -> 110-124; stall gaps gone; merger itself ~155-175/h (not 4x as first claimed) |
| Dec 9 19:12 | merger-push-retry 2a7d459d0 = 39e20006 | after a clean `[rejected] (fetch first|non-fast-forward)`, restore the clock and rebuild at once (`MERGER_RACE_RETRIES` 3, 0=off) | with fix 3 and a fresh runner: 154-174 -> 340 merges/h (20Z), 0 DEFER |
| Dec 9 19:12 | merger-retry-backoff bbb22f908 = d317ffcd | per-PR failure back-off (3 free at 120 s, doubling to `MERGER_RETRY_MAX` 3600); `MERGER_EARLY_ON_MAIN` rejects already-on-main before a slot | early-on-main fired 10x in the first hour |
| Dec 11 12:25 | merger-prepath-deadline a48ac4ace = d3214a6a | no lazy fetch in the main graph reads; watchdog `MERGER_PREPATH_DEADLINE` 240 s -> exit 75 | ends 20-min whole-merger hangs from one stuck read |
| Dec 11 14:23 | merger-refresh-nonblock 87b552a7d = 0fb429891 | dispatcher skips a busy base.lock (was frozen 28-202 s, 45% of a window) | queue drained; then exposed the disk deadlock |
| Dec 11 16:16 | merger-warm-refresh 1a46d2198 = 9721ad360 | slot refresh priced at the delta (512 MiB + new packs), sparse copies ~1.3 GB | ended deadlock (busy 0/53 from 15:03Z) |
| Dec 11 17:25 | heads-on-main d54f77697 = 4331eb064 | batch_heads.py reports a file already on main instead of exit 1 (slow refs fallback ~50 s) | small |
| Dec 12 02:19 | disk-diag 1222661042 (+ slot refresh `use 1800`) = 0fd15c1 | `disk-diag.txt` every 10 min (`MERGER_DISK_DIAG_SECONDS`) | found per-review packs: 7.4 GB private + 3.4 GB loose |
| Dec 12 05:03 | alone-requeue ef0c582031 + slot-clean 42fa46d5f9 = c6bdcee7b2 | ALONE request that can wait stays (`.rq`) for the next group (`MERGER_ALONE_REQUEUE`); each review restores its slot to the copy state (`MERGER_SLOT_CLEAN`) | writer cooldowns 23 -> 0; slots .git 17.7 -> 12 GB |
| Dec 12 07:19 | early-min-group 80bff5fc1d45 = 75203bfb10 | early push turn only with >= `MERGER_EARLY_MIN_GROUP` 36 requests (1 = old) | 07:30-08:30Z singles 396, proofs 501 vs 06Z 403/483: kept, marginal |
| Dec 12 08:24 | slot-clean-stale 8a931cdb5eac = 951896cede | stale locks/tmp packs no longer block cleanup | 46/47 cleanups had been skipped |
| Dec 12 10:34 | merger-lockref 6dc11aa08faf = c8e9a7d708 | `cannot lock ref` from a lane push is a race retry, not DEFER | 0 races/DEFER in the next hour |
| Dec 12 21:13 | (config) delete `.github/merger-filtered-groups` (`use-small 20`) = 8751e68 | small filtered groups off (2/6 pushes ok vs 5/5) | **no effect**: wrong target (see regressions) |
| Dec 12 21:32 | merger-push150 d27ebfd90e89 + post-order-onmain d898e7d5ec7e = 32b1192 | `MERGER_PUSH_KILL` 150 (stamp kill+10); landed = TIP in main's last 200 first-parent (`MERGER_LANDED_ANCESTOR`); after an order `same` wait, read the file at live main (`.github/merger-post-order-on-main`) | no recovery: GitHub throttling took over Dec 13 |
| Dec 13 21:27 | wave 1 merger-quiet-r9 63a3dc5d25e5 = c6ec43075a (+ maintainer read-load diff e7820d5f61) | review-vote pass `.github/merger-review-vote` `every 3600 600`; worker `timeout -k 30`; bounded final drain; back-off counts gitmon | no handover gaps; throughput flat (~130 singles/h) |
| Dec 15 17:42 | (config) `.github/merger-group-fetch` off = 3a192b16 | stop "pooled checked additions" (maintainer's 6a53bb7381, Dec 14) | trial 16:09-16:50Z: ~245 vs ~120 singles/h, 0 vs 50 publication failures |
| Dec 15 18:47 | wave 2a 728323b5a238 = 81e86ee (+31a67eb) | lint reads the runner's recent main (`.github/merger-local-main` off switch) | not measurable (GitHub reads failing that hour) |
| Dec 16 14:01 | w2b-lintkeep 685b0c67feb3 = c4eb0567 | base keeps `refs/oma/recent-main/*` 45 min, so slot copies negotiate (0.35 s vs 16 s, 1 GB) | singles 59 -> 96/h (+63%) |
| Dec 16 17:58 | w2c-apirefs ed9c555c253a = 3b9b762e | GraphQL head/main check (`.github/merger-api-refs`), skip git reads while refused (`.github/merger-git-reads auto`) | API check worked (57 confirms) but see the 60 s bound regression |
| Dec 17 08:20 | w2d-mergeticks c68472931831 = a547d3b9 | gm ticks in vlog `Tphases` | found the slot-batch 15 s cut |
| Dec 17 11:20 | w2e-slotbatch 929acff53d44 = 7500660 | leader slot copy limit 15 -> 60 s (`OMA_SLOT_BATCH_TIMEOUT`) | singles 33 -> 98/h; groups 47/57 merged vs 7/60 |
| Dec 17 12:55 | maintainer push patch part (b) = 0f59b0c0 | 1 pack thread for chains >= 4 (`OMA_GROUP_PACK_MIN`); push.negotiate kept | - |
| Dec 17 13:31 | w2f-fastpack 47a91eb3 = 65e7440c | `OMA_SLOT_BATCH_FASTPACK` default 1 (window 0, depth 0), disk guard 4096 MB | slot copy p50 27 -> 3 s; hour hidden by GitHub refusals |
| Dec 17 14:19 | w2g-localmain 410e5153 = 35edbf4 | leader copies main from base/slots (`OMA_LOCAL_MAIN_COPY`) | 0.3-0.7 s vs 23-105 s GitHub fetch; low priority |

## Regressions and rollbacks (what went wrong, and why)
| When | Change | What happened | Root cause of the mistake |
|---|---|---|---|
| Dec 9 07:39-18:17 | BATCH_REMOTE=1 (batch-check sends to lts-check-1) | merger queue 0 -> 1,784; 93.5% of server time spent on jobs the client had given up on; [site] 47 -> 0-33/h | 128 lanes against 8 server workers with a 420 s client wait; not load-tested |
| Dec 11 17:00-17:13 | push gap 180 -> 120 trial | 614 vs 576/h, then a gitmon fail-fast burst -> rolled back | fetch herd after every push (~50 slots fetch main at once) |
| Dec 11 18:42-20:27 | main-mirror 96571b71d (shared main fetch per runner) | review disk -300 MB/min, merges stalled 19:55-20:15Z, reverted 9160447d | a shallow `--depth 2` refetch of main re-sends the whole tree set (~4 MB of trees each time); with `gc.auto=0` the packs piled up |
| Dec 11 22:18-22:48 | slots 48 -> 56 (fed25fef9d) | 15 gitmon fail-fasts at 52 slots -> rollback 658c0fed6c | more concurrent fetchers trip GitHub; >48 slots never worked |
| Dec 12 21:13 | use-small filtered groups off | no change | use-small had been on during the good hours too; the round-8 analysis picked the wrong cause |
| Dec 14 11:46 -> Dec 15 17:42 | maintainer's pooled checked additions (`merger-group-fetch use 16`) | whole groups DEFERred (`verify_pooled_additions`), ~120 vs ~245 singles/h | worked around failed head fetches by pooling blobs, but the group fetch didn't bring them |
| Dec 16 08:03-09:20 | w2b-cooldown 06c8b1d (`.github/merger-git-backoff`) | proofs 189 -> 87/h; pauses covered ~92% of the time | refusals near-continuous; trigger base rate never measured on real logs |
| Dec 16 17:58-20:41 | 60 s bound on git_merge's PR head fetch (in 3b9b762e) | 50/66 failures at exactly ~61 s; back-off -> busy 0/46; singles 54 -> 10/h; reverted df2c0894 | heads are 15-62 MB; no one measured the fetch-time distribution before bounding it |

## Investigations that mattered
- **Head size (Dec 16):** a full PR-head fetch is 15-62 MB, almost all old blobs from the PR's old parent. 16 heads
  were ~105 MB, against 0.8 MB with `--filter=blob:none`. A full head is needed because the pushed merge commit has
  the head as its 2nd parent and receive-pack doesn't advertise `refs/pull/*`. Push negotiation recognises single heads,
  but in an 11-commit chain only 2-4 were recognised, so big groups can't be pushed from small heads. Never use
  blob:none in a slot repo.
- **Disk (Dec 11-12):** per-review fetches (head_files, merge-ref fallback, lint main fetch, `refs/oma/*`) piled up in
  slot repos as private packs (~40 MB each) and loose objects, with no gc. slot-clean fixed it.
- **GitHub load (Dec 13, 17):** in one merger run, 537 gitmon 429 + 66 haproxy 503 in 5.9 h. The review-vote pass made
  1,011 + 261 calls. On Dec 17 the refusal waves lined up with the batch-pr loop start: 8 full clones at once, then
  ~13.9k-PR listings and a ~600k-ref ls-remote per job per pass. That is not merger load (see lanes.md).
- **Push negotiate (Dec 17):** without negotiation, a 29-head chain from a shallow leader packs 80.6 MiB, against
  19 KB with it. Keep push.negotiate on.

## Why the per-PR merger caps out (~400-600/h peak, ~100-300 typical)
1. One commit per proof, in paced pushes: <=20 pushes/h at a 180 s gap, and a shorter gap tripped GitHub (Dec 11).
2. Group size <= busy slots, and slots can't go above 48 without gitmon refusals. So the hard ceiling is ~20 x 48 ≈ 960
   merges/h, and real cycles (fetch, build, push of 33-157 s) give ~400-600.
3. Every merge needs its full PR head (15-62 MB) over Git from GitHub. That transfer is what GitHub throttles, and it
   gets worse as the repo and the open-PR count grow (~50k open PRs).
4. The [batch]/[site] lanes push to the same main: yield and gap waits on both sides, races, `cannot lock ref`.
5. Each fix moved the limit to the next stage (disk -> push pacing -> group fetch -> git reads -> slot copy -> head
   fetch). All three blind reviews (Claude, Neon, Codex) put the design ceiling at ~1-2k proofs/h. The 10x path is
   server-side batching: one publisher, many proofs per landing commit, checked on leanfast. See the 10k plan docs.

## Lessons
1. Count proofs/h on main (singles + files in [batch]/[site] subjects), not PR merges or verdicts. Exclude `[batch]`,
   `[site]` and `Merge pull request #N from <branch>` from singles: a `(#N)` regex double-counts batch PRs.
2. One merger change at a time, with a 1 h before/after window (proofs/h, publication failures, 429s, worker-failed
   share). On Dec 12-14 about 20 merger/lane/switch changes landed with no windows, and two drops were never attributed.
3. Before bounding any fetch, measure its success-time distribution (Dec 16: 60 s on 15-62 MB heads killed merges).
4. Before any admission throttle or back-off, measure the trigger's base rate on real logs (Dec 16: pauses ran 92% of the time).
5. Never refetch shallow main repeatedly into a repo, and measure repo growth over N fetches in tests (Dec 11 mirror).
6. Don't raise slots above 48 or shorten the 180 s push gap: both tripped GitHub on Dec 11.
7. Do a blind analysis (Claude and Neon separately), then reconcile, before building. When they disagree, check the raw
   vlog. Neon's dedicated-writer and group-fetch ideas lost real trials (Dec 7: 169 -> 74 merges/30 min; Dec 15).
8. Don't ask for a revert on timing alone. Get the log lines first (Dec 11 19:16Z: the dip was GitHub latency, not the
   mirror; a 35-min lag after a carry was the hint).
9. Read the leader's lines, not just workers'. Most Dec 16-17 losses were in the group step: unbuilt requests ->
   alone -> cooldown -> redo.
10. After a squash carry of a base branch, check stacked follow-ups against main with the old base (`merge-tree` both
    ways); verify carried blobs equal the reviewed head.
11. Remember the hidden coupling: push kill/stamp (`merger_spacing.sh`) <-> the lanes' opening math (`batch_lib.sh`
    OPEN 45/DONE 70). Change them together.
12. Merger patches are now "only if nearly free". Ask first whether a change moves toward batching/one publisher.

## Measuring
- Main first-parent: `git clone --bare --filter=tree:0 --single-branch --branch main --depth N` (`--shallow-since` returns 1
  commit on GitHub), or the REST `commits?sha=<head>&since=&per_page=100` pages, walking `parents[0]`.
  Under throttling, extend an existing tree:0 repo (`fetch --depth 350 main:refs/heads/new`).
- `merger-state`: `git fetch --depth 1 origin merger-state`, or contents API -> blob sha -> `git/blobs`. The vlog holds
  only ~400 lines, so snapshot it during the window you care about.
- Merger job logs are readable only after the run ends. Ask the maintainer for `merger_out.txt` excerpts.

## Sources
Landing thread "Get site lanes landing on leanfast" (Dec 8-18); `/mnt/project-files/bottleneck-4..12/`
(CLAUDE-ANALYSIS, RECONCILE*, GO-*, MEASURE-*, URGENT-headfetch); `lts-merger-dec14/` (postmortem DM, REPLY-1830Z);
project memory notes lts-merger-yield-dec9 ... lts-dec18-0745 (working notes, numbers cross-checked where possible);
code at /tmp/c1e (main as of Dec 15). Unverified: exact carry times are from maintainer posts relayed in threads.
