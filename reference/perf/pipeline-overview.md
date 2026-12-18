# Left to Solve pipeline: how a proof reaches main, and where to measure it

**Summary.** A proof reaches `main` by one of three roads. Single-file PRs are checked by CI and merged by the merger.
`[batch]` PRs are checked and landed by the batch-pr loop shards. Site submissions are claimed by the site lanes and
landed as `[site]` commits. All three share one writer (`main`), one GitHub org's runners and API/git budgets, and one
filing-order rule. **The metric is proofs merged on main per hour, all lanes, counted from main's first-parent chain**
(section 5). Through Dec 5-10 the binding stage was never Lean checking. It was GitHub (search limits, git throttling,
Actions behaviour) and push contention on main. See `github-limits.md` and `history-dec05-10.md`.

All times UTC. File/line references are to upstream `main` around Dec 9-13 and may have moved.

## 1. The three roads

```
  solver
   |-- single-file PR (fork) --> check-proof.yml (pull_request) --+--> verdict --> merger (backlog.yml) --> main
   |                              batch-check.yml (64 shards,      |                 one group commit
   |                              census of PRs with no run) ------+                 per push gap (180 s)
   |
   |-- [batch] PR (many files, one author) --> batch-pr.yml loop, 6 shards (tools/batch_pr.sh)
   |                                            check in sandbox --> "[batch] N files from @x" --> main
   |
   +-- lefttosolve.com submit --> Cloudflare Worker + D1 sub_queue (receipts)
                                   --> site lanes site-0/site-1 (batch-pr.yml, tools/site_lane.sh, site_batch.sh)
                                       claim <=100 files (GitHub OIDC) --> rules --> check (local, or checking server)
                                       --> "[site] N files (claim ...)" --> main --> report back to the site --> credit
```

| Road | Intake | Checked by | Lands as | Pacing knob |
|---|---|---|---|---|
| Single PRs | fork PRs touching `proofs/`, `statements/`, `reductions/` | `check-proof.yml` (one job per PR); `batch-check.yml` for PRs GitHub never gave a run | 2-parent merge `(#N)` inside a merger group push | `.github/merger-push-gap` (180 s), `.github/merger-workers` (`use 54 <expiry>`) |
| `[batch]` PRs | one PR, many files, one author | 6 loop shards of `batch-pr.yml` (`BATCH_SHARDS=6`, `BATCH_LOOP_MINUTES=200`) | `[batch] N files from @x (#N)` | `BATCH_PUSH_GAP` 150 s (shared with lanes), group push `BATCH_GROUP_MAX` 8 / wait 300 s |
| Site | signed files on lefttosolve.com | site lanes (and one site claim per loop-shard pass) | `[site] N files (claim c...)` | waves (`SITE_WAVE_SECONDS` 600 / `SITE_WAVE_MIN_SECONDS` 300 after Dec 9), same push gap |

Site volume limits (maintainer, Dec 5): 60 submissions/h, 5,000 files/day and 100 MB/day per handle; 2 GB/day site-wide.

## 2. Stages in detail

### 2.1 Site intake (Worker + D1)
- `lib/submitstore.ts` holds the queue (`sub_queue`: state, reason, attempts, retry_at, landed_at). Only the LtS
  maintainer can read D1. Ask him for read-only counts by reason, never for raw rows (receipts hold unpublished proofs
  and signatures).
- The door refuses exact same-author resends. Submit-time dedupe (Dec 6, applied as three `[site] dedupe N/3` commits)
  adds a main-path index posted by the batch job. Dead queued receipts are purged only after a fresh main check.
  The site never rejects on its mirror alone, because a lagging mirror can't justify a terminal decision.
- Claims are oldest first, up to 100 files. They use an author share (25% per author within the 200 oldest before
  Dec 6; round-robin fair share + waste-rate penalty from #202397). Deferrals: filing order
  (`SITE_ORDER_RETRY_SECONDS` 21600), prerequisite holds, "second try" stragglers (#202396: 2 tries in 2 claims,
  30-min cap each).
- The claim hold (Dec 9-10, `claim-hold-open` and Guillaume's own variant) stops claims from re-taking blocked
  receipts. It was not effective at first (claims still 80-99% deferred on Dec 10). Measure it with the claim job's
  "decided here, by reason" lines.

### 2.2 Site lanes
- Two lanes (`SITE_LANES: "site-0 site-1"`, `batch-pr.yml` :78/:519), each in its own concurrency group since #200340.
  Each loop shard also takes `SITE_CLAIMS_PER_PASS` claims (default 1; 0 = none after fix a6c23b7c; shards capped at
  10 files by `SHARD_SITE_BATCH_MAX` from Dec 11).
- Per claim: fetch main with history ("Main with history": 6-15 min), list open batches (filing order), map open batch
  heads to files, apply rules, check, land, report.
- **Local check:** `tools/batch_check.sh` runs `tools/check.sh` in `sudo systemd-run --scope -p MemoryMax=6G ...
  timeout -k 30 3400 bwrap ... /usr/bin/time`. Lean is capped at 1800 s inside `check.sh`. Phases go statements, then
  reductions, then proofs, 3 at a time, and each phase waits for its slowest file (`site_batch.sh` ~:566-579).
- **Land mode (Dec 7, #209588):** `SITE_REMOTE_WAVES=1` and `SITE_REMOTE_ACCEPT=land` send files to the checking
  server in waves and land the server's accepts (parity build: shortest-proof rule, guard, axiom audit). `check` mode
  uses the server only for fast rejects. `OMA_NO_LOCAL_CHECKS=1` forbids local Lean on a runner.
- **Split mode (Dec 8, #227210):** `SITE_LANE_SPLIT=1` + `RENTED_RUNNER_LABEL` gives claim (hosted), work (rented box,
  no write token, own submit-only key, workflow on protected branch `rented-lane`) and land (hosted, rebuilds the
  commit itself and lands a file only if the server's `content_sha256` matches the receipt). Rollback: unset the
  label, then the flag. **Any edit to `rented-lane.yml` must also be copied to the `rented-lane` branch; that copy is
  the one that runs.**
- Per-claim fixed overhead measured Dec 9: 22-44 min (history 9-10 min, list/map 12-19 min, box/land ~10 min). The
  work job's tree-less clone (Dec 9) cut 6m47 to 5.7 s.

### 2.3 Loop shards (`[batch]` road)
- `batch-pr.yml` loop: 6 shards, about 200 min plus a 4200 s landing tail. It restarts itself, or a push to
  `.github/batch-restart` starts it. Shard 0 runs the credit sweep (only shard 0 sweeps since Dec 11,
  `BATCH_SWEEP_ALONE`). Each shard takes its share of open `[batch]` PRs, oldest first.
- **Open-batch list** (filing order needs every open `[batch]` PR's file list). It used to take ~80 `search/issues`
  calls per job. Since Dec 8 (#226512) one job per 10-min slot lists and publishes the tag
  `refs/tags/oma-open-batches/list/<at>`, and the others `git fetch` it (`shared_open_batches`, kill switch
  `BATCH_LIST_SHARE=0`).
- **Open-batch map**: head SHA -> files, kept in the Actions cache (`oma-open-map-v3-...-n<covered>`). Coverage grew
  only ~100 heads per pass (1,358 of 7,021 heads on Dec 7).
- Group landing (`--land-group`, plan-first since Dec 9) waits on the shared push gap and on merger-yield (section 2.5).

### 2.4 Single-PR checks
- `check-proof.yml` runs on `pull_request` (paths filter), one runner per PR, p50 ~2-3 min (Dec 10: ~300-350 runs/h,
  70-78% success). Off switch: repo variable `OMA_CHECK_PROOF=off`.
- `batch-check.yml`: 64 shards that check PRs lacking a check-proof run (census + describe). Since Dec 9 it describes
  the oldest `BATCH_DESCRIBE_MAX` 1200 refs per pass. Before that it spent ~47 min describing 22.6k merge refs.
  `BATCH_REMOTE=1` sends files to the checking server; it was turned off again Dec 9 18:17Z (section 4 of
  `history-dec05-10.md`).

### 2.5 Merger (single PRs)
- `backlog.yml` runs `tools/merger_loop.sh`. Per slot it runs `tools/verdict_one.sh` (refs, lint, filing-order wait,
  premerge). A leader (`tools/git_merge.sh`) builds one group commit and pushes it, paced by `merger-push-gap` and the
  writer clock (`tools/merger_spacing.sh`). Config lives in `.github/merger-*` files, most of them `use <value>
  <expiry-epoch>`. **They expire**: on Dec 8 13 of them were about to drop slots 54 -> 16 until the dates were bumped.
- Filing order in the merger: #224748 (`.github/merger-filing-order`, `tools/filing_order.py`).
- Observability: `merger-state` branch (`status.txt` busy/allowed/budget, `vlog.txt` last ~400 worker lines,
  `queue.tsv`). The full `merger_out.txt` has been uploaded as a 7-day artifact since Dec 11.
- Shape on Dec 10-11: ~20 groups/h, median group 18-19 PRs (max 48), so merges/h = groups/h x group size. A merged
  review holds its slot ~210 s, ~165 s of it waiting for the paced group.

### 2.6 Checking server (leanfast gateway)
- An HTTPS gateway in front of a leanfast daemon: `POST /v1/batches`, `GET /v1/capacity`, events long-poll,
  per-file results. Verdict "rejected" only for a real Lean/lint/rule failure; everything else is a fault.
- Ordered dispatch (Dec 6): a server-side FIFO with a shallow window (max 120 queued across keys, 1800 s try timeout),
  per-key open-job and files/min caps (HTTP 429 past them). Backlog and fairness stay in D1/GitHub.
- Measured: warm and unloaded ~1,200 files/h, saturated ~2,700 files/h on 8-9 workers, check p50 ~5 s; cold
  (imports unbuilt) 294 files/h. Before Dec 5 22:13Z a global build lock held it to 60-150 files/h.
- It was never the binding stage Dec 5-10 (idle 64% on Dec 10). Don't add capacity unless measurement shows it
  binding.
- State after Dec 10 (not my window, unverified here): the first VM was stopped Dec 15; a replacement box went live
  Dec 18. Repo variable `LEANFAST_URL` points the lanes at it.

### 2.7 Credit
Landed files are credited to submitters (writer credit, shard-0 credit sweeps, the merger's credit for singles). Bulk
credit (`OMA_CREDIT_BATCH`) came later (Dec 17). A landing whose credit fails is "owed" and re-sent by sweeps.

## 3. Where to measure (cheapest source first)

| Question | Source | How |
|---|---|---|
| Proofs landed per hour, per road | main first-parent chain | section 5 |
| Merger slots, queue, why reviews fail | `merger-state` branch (`status.txt`, `vlog.txt`, `queue.tsv`); `merger_out.txt` artifact | `git fetch --depth 1` of the public branch; count vlog ticks (`gitmon`, `headfetchfail`, `publication not confirmed`, `exit 124`) |
| Lane/shard timing | batch-pr job logs. Site claim lines print **at claim end** (use the inner HH:MM:SS stamps). Per-file `times` lines (#202381), `cpu=/maxrss_mb=` fixed in #215018 | Actions job logs; for in-progress jobs, completed step logs at `/commit/<sha>/checks/<job>/logs/<step>` |
| Why claims land nothing | site report "decided here, by reason"; D1 counts by reason (maintainer only) | ask for read-only aggregate queries |
| Site queue size | `/api/queue` (queued / landed / rejected) | two readings an hour apart give arrivals and rejections per hour |
| Open-PR list freshness | `/api/pending?view=earliest` (`asOf`, `listedFrom`) | |
| Actions throughput | runs/jobs API; run counts from `/actions/workflows/<wf>?query=created:A..B` | anonymous API is 60/h: page sparingly |
| Checking server | gateway DB per hour (submitted/accepted/rejected/fault, wait p50/p95, queue peak) | server-side; never GitHub quota |
| GitHub-side throttling | vlog ticks; `github backoff:` lines in `merger_out.txt`; runner step durations ("Main with history") | |

**Rule (project lead, Dec 8):** no benchmark that spends production GitHub quota. Prefer one-line-per-stage prod
timing from code that already runs. A design for that (job-side `tools/oma_timing.sh`, a tiny collector with capped
disk and hourly rollups) was reviewed Dec 8. *Unverified whether it was ever merged or deployed.*

## 4. Rules for deciding what to fix
1. Name the binding stage with measured numbers over at least 1-2 full hours, from main and logs, before building.
   Short windows gave wrong answers twice (Dec 9: "430-500/h, 4x" was really 216-380/h).
2. Since Dec 9, the lead's analysis and an independent model's blind analysis are written separately, then
   reconciled, before any build.
3. Every fix gets an off switch (repo variable or `.github/<switch>` file) and a before/after measurement window that
   starts at the **first run that actually uses the change**. Running lanes keep old env/scripts until their next run;
   a loop fetches main into `refs/batch/main` but never updates its own checkout.
4. Count landed proofs, not merged PRs, and never PR "merged" search counts while GitHub is throttling.

## 5. Counting proofs/h from main's first-parent chain
1. Get history cheaply: `git clone --bare --filter=tree:0 --single-branch --branch main --depth 6000 <upstream> h.git`
   (~4 s on Dec 10), or deepen an existing tree:0 bare repo (`fetch --depth N main:refs/heads/new`). **Never** run
   deep `blob:none` fetches (they hammered GitHub). `--shallow-since` returns one commit on this repo, and a
   shallow-since fetch breaks the first-parent chain.
2. Walk `git log --first-parent --format='%H %P %ct %s' main` over the window (commit time of the main commit).
3. Classify each first-parent commit:
   - `[batch] N files ...`: add N to `[batch]` (these subjects also end in `(#N)`, so test them first).
   - `[site] N files (claim ...)`: add N to `[site]`.
   - Code merges `Merge pull request #N from <branch>` and `[infra] ...`: not proofs.
   - Otherwise a 2-parent PR merge, or a 1-parent `(#N)` proof squash: 1 single.
4. Report per hour: Singles / `[batch]` / `[site]` / Total, the current hour partial with its pace.
5. Pitfalls:
   - `search/commits` returns second parents with their authors' committer times. PR heads look like direct pushes
     (a wrong "direct pushes" claim on Dec 9).
   - Search counts lag and undercount under throttling.
   - The container's `gh` could not read upstream (a same-named fork was attached). Use git over HTTPS, or a
     browser tab on `api.github.com` (60/h anonymous).

Baselines (measured, files/h): Nov 29-Dec 6 avg 373 (merger ~270). Dec 7 02-13Z 474 (merger 304 / site 142 /
batch 27). Dec 9 12-17Z 216-380. Dec 10 00-14Z ~385 (310 / 29 / 46). Dec 10-12 ~400-450 proofs/h.
Dec 13 ~200 (regression; see the later-history files).

## Sources
Threads: "Profile lefttosolve.com infrastructure", "Build Left to Solve infra explainer site", "Design ordered dispatch
to the checking server", "Host a checking API for lefttosolve.com", "Show where the landing bottleneck is". Project
files: `infra-profile/`, `bottleneck-2/`, `bottleneck-3/`, `shared-open-list/PR-BODY.md`, `dedupe/DEDUPE-NUMBERS.md`.
Code: `.github/workflows/{batch-pr,check-proof,batch-check,backlog}.yml`, `tools/{batch_pr,batch_lib,site_batch,
site_lane,batch_check,check,merger_loop,verdict_one,git_merge,merger_spacing}.sh`, `lib/submitstore.ts`.
