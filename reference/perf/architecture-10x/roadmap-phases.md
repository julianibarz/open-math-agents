# Roadmap to 10,000 proofs/h: Phases A, B and C (Dec 13-17)

Summary:
- Dec 13: three blind roadmaps (Claude, Neon, Astra) on the same data agreed on three phases. A = hours of quick
  unblocks (~0.6-1.4k/h), B = decouple and batch (days, ~1.5-3k/h; Neon estimated 3.5-5k/h), C = warm
  stock checking + 1,000-file commits (1-2 weeks, 10k+/h). All numbers are estimates.
- The owner skipped Phase A on our side (other owners kept the ghost-run and 429 fixes) and went straight to B.
- Phase B + C step 1 were merged as main e7f7026 on Dec 17 12:16Z, all switches off. Then the plan was re-cut as
  server-side batching (see `batching.md`).

## Phase A (quick unblocks; mostly left to other owners)
- A1 review_vote.py: uncached GET /contents per open issue inside backlog.yml; Neon counted 537 gitmon 429s and 66
  haproxy 503s in one 5.9 h merger run. Cache/back off/move out of the merger job.
- A2 lane supervision: a batch-pr run stuck "queued" since Dec 11 23:01Z made all 6 shards refuse to restart the loop
  ([batch]/[site] off 11 h). GitHub refused to cancel it (409). Fix on main 25819cc: the restart check ignores runs
  still "queued" >30 min after creation; "pending" (concurrency wait) still counts.
- A3 `verify_writer_head.py` 3 s timeout failed on 92.6% of PRs; sparse checkouts.
- A4 bigger site landings: [site] median 3 files/commit, [batch] median 2 (Dec 6-13), lanes built for hundreds.

## Phase B: decouple review from publication, one writer (Dec 13-17)

### Why the Dec 7 dedicated-writer trial was worse (169 -> 74 merges per 30 min)
From the code (CLAUDE-PHASEB.md §1). Every one of these was designed out:
1. It added no capacity: it shared the ordinary merger's push clock and main lock, so two builders split ~20 pushes/h
   and the dedicated one was capped at width 32 vs ordinary waves of 41-46.
2. Its control files switched the ordinary clock to "push end + gap" (~270 s instead of 180 s).
3. A second clock in the DB: 90 s stage cool-down plus 90 s `cooled_down()`.
4. While its block file existed, the ordinary leader DEFERred every waiting review; accepted reviews were redone from
   scratch (mean 798 s of waiting thrown away). The most damaging coupling.
5. It rebuilt its plan whenever main moved (~25 times/h), with serial per-row lint inside the push window.
6. A 70-75 s heartbeat closed admission mid-turn; slots that saw the mode change exited 1 and redid reviews.
7. Hard caps 128/256/64/32.

Rules adopted: R1 one writer, cut over by switch + drain; R2 admission never depends on publisher liveness; R3 a
finished review is never discarded; R4 no serial per-member work in the push window; R5 budget git ops per review
BEFORE raising slots or speed.

### What Phase B built (all reviewed by Codex + Neon, merged off in e7f7026)
| piece | what | switch |
|---|---|---|
| I/O-free intake (PB2) | one batched GraphQL read per 32 queue rows replaces 4-7 git/API calls per review; the blob is written with `hash-object` and must equal the GraphQL blob oid | `.github/merger-intake` `use <expiry>` (shadow first) |
| Decision store (PB1) | Postgres `merger_handoff`: 028 + 035 (lane, ref_key, filing_at, files, receipts; unique (lane, ref_key, head); `review_file`; `publisher_limits` singleton). Slots `offer` and exit on `acknowledged`; full/closed/DB error -> retry row, exit 75 | `.github/merger-publisher` `shadow <expiry>` |
| Sole publisher (PB3) | `writer_publish.py` generalised: own clock, no block files, prepare between turns, admission in its own thread, 2-parent chains G<=60 + ONE aggregated [site] commit per turn; commits carry `Published-by: oma-sole-publisher`; ownership from PG, not a GitHub journal | `.github/merger-publisher` `use <expiry> [width]` |
| Lanes through the publisher (PB4) | [batch]/[site] lanes offer + wait instead of pushing; D1 <-> PG outbox so a lost reply never double-lands or drops a receipt | `.github/publisher-lanes` `use <expiry>` |
| Site bodies out of D1 (PB6) | R2 by sha256 with dual read; caps from env | `SUBMIT_BLOB_MODE` d1/dual/r2 (posted Dec 14; whether carried is unverified. The site later moved bodies to an HF bucket with an R2 mirror: `SUBMIT_BLOB_STORE` d1/shadow/hf, live Dec 17 23:18Z) |
| Bulk credit (PB6b) | `POST /api/verdict/batch` (up to 500 items, same OIDC checks, idempotent per item); clients group credits; migration 034 | `OMA_CREDIT_BATCH=1` |

Publication format decision (reconcile): Astra's order won. Ship 2-parent chains + one aggregated [site] commit first
(receipt/credit code assumes 1-2 parents), octopus later behind a canary. Later superseded by content commit + seals.

Simplification that unblocked review: the publisher kept growing split/hold machinery for [site] claims whose files had
different filing times. Making each site file its own store row (single filing time) removed ~900 lines and the
deadlock class (round 11). Reviews converged after that.

Per-proof budget set for Phase B (target): git transport <=0.05 ops/proof, GraphQL <=0.1, REST <=0.5, content writes
<=180/h; a token bucket holds new reviews when git ops exceed 300/h or any 429 is seen in 5 min. Not fully enforced in
code as of Dec 18 (unverified).

## Phase C (reconciled Dec 15; PHASEC-PLAN.md)
- C0 measure, no code: publisher cycle time and rows/turn, queue depth per stage, stock check p50/p90/p99 (wall, CPU,
  maxrss), accept yield per lane, real hosted concurrency, site bytes/day, credit calls/h, gitmon 429s/h.
  Measured: 83 check-proof runs in flight on Dec 15 (median 108 s). An earlier "20 slots / 62-min wait" claim was
  wrong: the wait was a concurrency group, not a runner cap.
- C1 zero spend, each behind a switch:
  - C1a correctness: land-mode [site] and `BATCH_REMOTE=1` [batch] landed on a leanfast accept without stock check.sh.
    Owner chose "audit now, auto-stop on first mismatch": `land-audit.yml` + `tools/land_audit.py`, switch
    `.github/land-audit` on|shadow|off, stop file `.github/land-audit-stop` read by the lanes and the publisher.
    Merged in shadow (e5c1103, Dec 16). "on" needs a green shadow run plus a live stop test.
  - C1b bulk writer credit: `writer_credit.py` onto the bulk path, claim 32 -> 300-500, persistent connection;
    `OMA_MERGED_SOURCE_TRUST` (site reads the merged blob instead of a GitHub source fetch); migration 037 credit queue.
  - C1c site door 2 -> 20 GB/day only once off-D1 storage is live (D1 7 GB fills in ~8 h at 20 GB/day).
  - C1d publisher hot spots: tree map cached per main SHA, O(N^2) `same_claim_order` fixed.
  - C1e widen 60 -> 200 as ONE change (both control parsers, frontier/scan limits, migration 036, prepare chain,
    recovery depth, timeouts, per-turn byte cap `OMA_PUBLISHER_TURN_BYTES`, ~7 guard GraphQL calls out of the main
    lock). A partial widen splits the brain: old readers parse width >60 as "off" and push to main as a second writer.
    Hence the rollout order in `docs/durable-publisher.md`: deploy, roll EVERY process over, then widen.
  - C1f drop the per-review head fetch (`.github/merger-intake-head skip`); publisher keeps ONE batched head fetch
    per turn (a 2-parent merge needs the head commit).
  - C1g capacity: intake 32 records/60 s (~1,920/h) is a drain ceiling, not sustained.
- C2 staging gate on hosted runners: 150-300 files/5 min, per-file stock verdicts, a failure ejects itself and its
  in-batch dependents, batch rebuilt on unchanged main, leased fast-forward. Became the "site gate" in batching.
- C3 warm stock pool: the first spend. Only once C0-C2 show stock checking is the limit (owner rule).
- C4 1,000 files per 5 min. Width 200 alone gives ~2,400 single-file PRs/h, so 10k/h must come mostly via [site]/[batch]
  rows or a wider PR path.
- Rollback = drain and reconcile with compatible readers kept. Deleting a switch alone is not a rollback.

## Migrations (writer store = separate "merger-handoff" Postgres project; site DB = D1/Supabase)
| # | file | what | applied |
|---|---|---|---|
| 028 | supabase/pending-review/028_merger_handoff.sql | original durable-writer store | before Dec 13 |
| 034 | supabase/migrations/034_verdict_batch.sql (site DB) | bulk verdict receipts table + function | Dec 17 14:38Z |
| 035 | pending-review/035_publisher.sql (rev 12) | lanes, review_file, publisher_limits, schema_version | Dec 17 14:38Z |
| 036 | pending-review/036_publisher_widen.sql | stage_members 1,500, credit_stop 25k | Dec 17 14:38Z |
| 037 | pending-review/037_credit_queue.sql | claim/release/defer credit queue | Dec 17 14:38Z |
| 038 | pending-review/038_landing_batch.sql | relax stage() for content commit + seals | not needed until landing-batch |
| 039 | 039_pr_ingest.sql | PR ingest ledger, own tables only | shadow-only branch |

Two numbering clashes happened (028 vs "035" in early notes; 038 claimed by two branches -> second became 039).
Rule: the branch that merges second renumbers. Every migration ships with a rollback file and a README row.

## Sources
- `/mnt/project-files/roadmap-10k/` CLAUDE-ROADMAP.md, NEON-SUMMARY.md, CLAUDE-PHASEB.md, PHASEB-RECONCILE.md,
  PHASEC-PLAN.md, C1-POST.md; `docs/durable-publisher.md`; memory note lts-roadmap-10k.
