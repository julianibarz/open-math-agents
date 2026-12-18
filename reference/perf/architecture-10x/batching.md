# Server-side batching: 100-1,000 proofs per landing (Dec 17-18)

Summary:
- Owner ask, Dec 17 13:50Z: users must not decide batching; the server lands 100-1,000 proofs per landing whatever the
  submission shape, preserving submission order. 13:51Z: land 10x changes before 1-2x merger speed-ups.
- Design (Claude, Neon, Astra blind, then reconciled; BATCHING-PLAN.md): every file is a DB row ranked by filing time;
  persistent stock-check workers give one verdict per file; the sole publisher lands one content commit per turn; PRs
  show merged through seal commits. Seal canary passed (64 PRs merged ~2 s after one push).
- Re-ranked site-first the same afternoon: 42.7k site receipts were queued and ~40 landed in 24 h.
- Built as three independent fork branches (site-gate, landing-batch, pr-ingest), posted together Dec 18 06:10Z.
  site-gate is on main and landed 34 files in one commit at 14:42Z Dec 18. landing-batch and pr-ingest: off/shadow.

## Why the merged publisher alone is not 10x
- Intake ceiling ~1,920 PRs/h (32 records per 60 s, `merger_intake.sh`) is a drain burst: the 5.8k checked PRs last
  ~35 min. After that the rate is supply-bound.
- [batch] lane measured Dec 17 08:00-12:28Z: 17 commits, 55 files (~12/h). Not supply: 13,921 open batch PRs. Most
  files in user batches were "already proved" (#181186: 32 files, 3 merged; shards 1-2 accepted 17, rejected 52).
  ~40 min setup per shard (clone 17.5, list 10.7, map 8 min); Lean 25-216 s/file; one OOM file cost ~1,100 s of a
  2,700 s pass. => check-bound on duplicates: dedupe before checking, check each new file once, per-file memory cap,
  persistent workers.
- "10x" = 1,700/h SUSTAINED (from ~170/h on Dec 16-17), not a drain burst (Astra's correction).

## Design rules settled in the reconcile
- Order: per path, rank (filing_at, seq, id); prerequisite before proof; filed-early judged on DB landing time (the
  300 s grace unchanged). No order across different paths, so one slow file holds only its own path.
- Cut policy: 1,000 ready at once; >=100 after 10 min; anything green after 30 min, timed from the oldest ready row
  (arrivals don't reset it); also a byte cut (`TURN_BYTES` 40 -> 80 MB). Sub-100 landings reported separately.
- Commit shape: one single-parent content commit S (one `File:` line per file). Seals reuse S's tree; 64 PR heads +
  previous = 65 parents; 1,000 PRs = S + 16 seals.
- Seal a PR only when ALL its files are decided and at least one landed (else a split [batch] PR shows merged while
  files still wait).
- Seal fallback if GitHub throttles seals: async closer without comments, ~300-800 PRs/h; then site path goes first.
- Dedupe in the check step, against main only, never against an undecided earlier row; re-check replacements against
  real main before landing.
- Credit and journal follow the new shape: credit reads S + the stored blob (merged-source trust); credit.sh,
  credit_retries.py and group_receipt.py assumed 1-2 parent merges; migration 038 relaxes `stage()`.
- Each step behind a `.github/<name>` switch, shadow then use; rollback = switch off + drain with a fence so ordinary
  writers don't resume mid-landing.

## Ranked steps (10x class first)
| # | step | buys |
|---|---|---|
| C0 | measure: per-file check time and memory, hosted concurrency, scratch-repo canaries, eligible()/stage() at 55k rows, accept yield after dedupe | replaces guesses |
| 1 | switch on what is merged (034-037, intake, publisher, lanes, bulk credit, trust) | drain burst up to ~1.9k PRs/h |
| 2 | gate workers + dedupe + minimal PR feeder | checking stops being per PR |
| 3 | one content commit + seals (038), credit/journal on the new shape | landing 12-20k/h (E) |
| 4 | full PR ingester (GraphQL by createdAt, per-file rows, watermark) | 55k open PRs become rows |
| 5 | site path default, per-handle limits, D1 receipt burst fix, `/api/queue` 200 files/8 MB | sustained supply >1.5k/h |
| later | more shards, merger slots, 429 tuning | 1-2.5x each |

Site-first re-rank (SITE-FIRST.md, Dec 17 16:10Z): (1) make site lanes check with stock Lean again (they exited 9
from Dec 15, see `process.md`); (2) finish switch-on; (3) site check workers; (4) storage + limits; (5) seals + PR
ingest after the site path works.

## Supply-side limits (site policy, the team's call)
- 60 submissions/h and 100 MB/day per handle; 2 GB/day global (`submitcore.ts`); filesPerDay already 5,000.
- 10k/h ~ 13.4 GB/day of proof bytes and ~170 contributors at the per-handle cap.
- D1 `oma-submissions` 3.67 GB (sub_blobs 3.38 GB, +214 MB/day) vs a 7 GB cap (~Jan 1) -> bodies moved to an HF
  bucket with R2 mirror (`SUBMIT_BLOB_STORE=hf` + backfill, Dec 17 23:18Z).
- `oma.sh` still sends PRs by default (site ~17% of submissions on Dec 17). Recommendation: site default only after the
  site path out-lands PRs AND oma.sh retry is idempotent (ambiguous retry double-submits otherwise).

## The three branches (owner's fork; each off by default; 4-6 Codex+Neon rounds)
### site-gate (r6 6a500cf8de13; on main as c43cbc0, switched on 25ac815 Dec 18 10:44Z)
- Persistent site check workers: `site-gate.yml` called by a `gate` job in batch-pr.yml (so the OIDC caller is
  batch-pr.yml, which `/api/queue` accepts). Each worker sets up once, loops stock `site_batch.sh` claims (stock Lean)
  until ~5 h 20 m, lands ONLY through the publisher.
- Switches: repo var `SITE_GATE_WORKERS` (default 0) AND `.github/site-gate use <expiry>` AND publisher-lanes use.
  Count = min(`SITE_GATE_WORKERS`, `SITE_GATE_MAX`=20, `SITE_GATE_RUNNER_LIMIT` - 21 reserved). Unset runner limit = 0
  workers. Set Dec 18: workers 20, runner limit 60.
- Safety: each claim builds its own open-PR map (an earlier reused map could break filing order; removed in r3); a
  receipt already offered under another claim is skipped, fail-closed (`writer_admission.py site-offered`); backoff
  after 3 empty claims; short publisher polls (r1 had 2 s PG polls and per-claim ls-remote: removed).
- Estimate: 45-80 proofs/h per worker at 35-60 s/file; 20 workers ~0.9-1.6k/h; 50 workers ~2.2-4k/h (needs runners).
- Rollback: `SITE_GATE_WORKERS=0` or the switch off.
- First result: 34-file [site] commit f7992a60c at 14:42Z Dec 18 (claiming from 14:14Z, ~1,300 rows claimed).

### landing-batch (r4 ba49ef8; not switched on as of Dec 18)
- `.github/landing-batch off|shadow|use` (absent = identical to main); migration 038 (+ rollback).
- Under use: content commit S + seals for exactly the PR heads the old chain would make second parents.
- Any build error, tree mismatch or store silence under use = no push (never falls back to the chain).
- Credit/audit per landing: paid markers `paid/<PR>@<S>`, credit scored at the landing's time, one land-audit item per
  file, unreadable [land] = retry, never credit.
- Rollout: apply 038, shadow >= 50 turns, then use. Rollback: off/shadow, keep new readers deployed.

### pr-ingest (r5 64be9452d733; shadow-only ledger)
- `tools/pr_ingest.py` + 039: lists open PRs by createdAt (~1 GraphQL point per 100-PR page), one ledger row per file,
  dedupe vs main, watermark. Heads fetched into its own repo (never base), own throttle files, capped 25 GraphQL / 10
  fetches per run. `use` refused until a consumer exists (scope cut in r2). Git auto-maintenance off for its fetches.

## Seal canary and C0 numbers (measured Dec 17, private scratch repo)
- 65-parent seal via `git push`: 64 PRs show MERGED ~2 s after the push; the seal is each PR's `mergeCommit` (so credit
  must read S for content).
- REST path (POST /git/commits + PATCH ref): merged in <11 s, 2 calls total.
- Fetch of 64 pull heads: 0.7 s on a quiet repo. GraphQL 100 PRs + files: cost 1 point.
- check-proof runs 12:43-14:40Z: p50 196 s, p90 549 s, <=29 concurrent.
- Caveat: the canary repo was quiet; LtS under gitmon throttling will be slower. Untested at LtS scale.

## What the next agent should do
1. Before turning on landing-batch: shadow >= 50 turns, compare against the chain, and run a head-to-head hour.
2. Size site-gate from measured per-file check time and the runner queue (watch check-proof waits) before raising
   `SITE_GATE_MAX`.
3. Keep pr-ingest shadow until the batch former consumes it; then retire per-PR check-proof only once coverage is proven.

## Sources
- `/mnt/project-files/roadmap-10k/batching/`: BRIEF.md, CLAUDE-BATCHING.md, RECONCILE-DRAFT.md, BATCHING-PLAN.md,
  SITE-FIRST.md, BATCH-LANE-MEASURED.md, THREE-BRANCHES-POST.md, GOLIVE-0845-discord.txt.
- Thread "Plan the path to 10k proofs an hour" (Dec 17-18); memory note lts-roadmap-10k.
