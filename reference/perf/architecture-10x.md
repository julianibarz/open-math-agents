# The 10x architecture: from one merge per proof to server-formed batches

Summary (Dec 13-18, 2026):
- One GitHub PR, check job or merge commit per proof tops out at about 1,000-2,000 proofs/h, whatever is tuned. The
  best measured hour was 712; the best day averaged 449/h (Dec 11-12). The target is 10,000 proofs/h, all lanes.
- 10k/h needs (1) a database queue as the system of record, filled by every transport (site, PR, [batch] PR); (2) one
  stock-Lean verdict per file from persistent workers; (3) ONE publisher that lands 100-1,000 files per commit, with
  PRs marked merged by "seal" commits instead of per-PR API calls.
- Phase B (sole publisher, I/O-free intake, bulk credit) and Phase C step 1 (widen, bulk writer credit, land audit)
  were merged switched off on Dec 17 (main e7f7026). The batching pieces (site-gate, landing-batch, pr-ingest) followed.
- Switch-on on Dec 18 went badly for the PR lane: shadow latency, a secret swap, a cancelled merger and a publisher that
  fetched every head from GitHub stalled singles for hours. The site gate did land 34 files in one commit at 14:42Z.
  Read `switch-on-dec18.md` before you flip any switch.

Detail files (read the one you need):
- `architecture-10x/roadmap-phases.md`: the Dec 13 roadmap, Phases A/B/C, what was built, migrations 034-039, all switches.
- `architecture-10x/batching.md`: the server-side batching design (Dec 17): rows, order, cut policy, content commit + seals,
  site-first, site gate, landing batches, PR ingest, seal canary results.
- `architecture-10x/switch-on-dec18.md`: switch-on steps 1-5 and what happened on Dec 18, hour by hour, with the
  rollout lessons.
- Process rules (measure first, blind analyses, reviews, rollback): `process.md`.

## Why one PR (or one merge) per proof caps at ~1-2k proofs/h

Measured Dec 6-13 (main first-parent, 168 h): 55,533 proofs, 331/h mean, p90 537, max 712. Single-PR merger
254/h, [batch] 38/h, [site] 39/h. Input (new PR+issue numbers) was already ~400-530/h, above output.

Each per-proof GitHub object binds on its own (numbers from the Dec 13 blind roadmaps; E = estimate):

| per-proof object | ceiling | evidence |
|---|---|---|
| merge commit on one `main` | merger: 1 group push per 180 s (`.github/merger-push-gap`) x ~50 per group = ~1,000/h | measured cadence ~15 pushes/h, median group 16-18 |
| merge commits as events | ~3,200 merges in 2 h "swamped GitHub's event pipeline" on Nov 29 (no push-triggered workflows, dispatch 502s) | comment in `tools/git_merge.sh` near :1023; that incident is why the push gap exists |
| git transport per review (fetch head/main, ls-remote) | gitmon 429 "refuses to schedule us" and haproxy 503s already at ~200-370 reviews/h | merger vlog Dec 11-16; Dec 11 slots 48 -> 56 tripped gitmon and was rolled back |
| REST calls (6-10 per proof) | 15,000/h app budget -> 1,500-2,500 proofs/h (E) | merger status budget drift |
| content-creating writes (comments, closes) | ~500/h secondary limit; at ~50% rejects, 10k/h cannot comment per reject | `verdict_one.sh` comment gate |
| one check-proof Actions job per PR | ~5 min each; 5k/h needs ~420 concurrent runners (E) | check-proof p50 196 s / p90 549 s (Dec 17) |
| flat `proofs/` tree (>150k entries) | every merge commit writes a new ~10 MB tree; at 10k commits/h, >100 GB/h of trees (E) | `check-proof.yml` layout |
| refs | 2 refs per PR, never deleted: 10k PRs/h = 480k refs/day | E |

Where each binds: 500/h = today's faults (stalled lanes, slot waste, gitmon). 1k/h = push cadence x slots, runner
contention, REST. 2k/h = event pipeline, gitmon, comment limit. 5k/h = REST per proof impossible, ~400 runners.
10k/h = only landings of >=500 files per commit at <=20 pushes/h, a dedicated stock-Lean pool, sharded tree.

Lean CPU is NOT the binding cost: 10k/h x 15-30 CPU-s = 42-83 core-hours per hour (64-128 cores).

All three blind analyses (Claude, Neon, Astra) agreed: the per-PR design cannot reach 10k/h. Astra added that valid
input supply at 10k/h is unproven: 10k/h needs ~20x today's submissions and ~13.4 GB/day of proof bytes.

## The target architecture (one paragraph)

Every file of every submission becomes a row in the Postgres decision store (`merger_handoff`, migrations 028 +
035), ranked by (filing_at, seq). Persistent stock-check workers drop duplicates against main, then run unmodified
`tools/check.sh` once per file in its own sandbox, so a bad file is rejected alone (no bisection). The sole
publisher (`tools/writer_publish.py`, already on main) cuts a landing from green, in-order rows and pushes ONE
single-parent content commit S; seal commits (tree = tree(S), up to 64 PR heads + previous = 65 parents) make the PR
heads ancestors of main so GitHub marks them merged with zero API calls. Credit goes in bulk (`/api/verdict/batch`).
Landing capacity: ~12-20k/h (1,000 files per turn every 3-5 min, E). Stock checking is what binds:
~56 workers at 35 s/file or ~96 at 60 s/file for 10k/h (E), more with rejects (Astra: 130-223 slots).

## Timeline

| when (UTC) | event |
|---|---|
| Dec 13 14:56 | owner: "target is 10k proofs an hour", proofs not PRs. Regression found: ghost "queued" batch-pr run blocked loop restarts 11 h; merger throttled by gitmon 429s |
| Dec 13 15:46 | three blind roadmaps (Claude, Neon, Astra) reconciled: per-PR caps ~1-2k/h; Phases A/B/C |
| Dec 13 15:52 | owner decision: skip Phase A on our side, build Phase B now, then C; swarm across tools |
| Dec 13-15 | Phase B built on the fork in parallel tracks; 12-14 Codex+Neon review rounds; posted to the maintainer by Dec 15 00:14 |
| Dec 15 00:36 | Phase C plan reconciled (C0 measure .. C4 1,000 files/5 min); at 05:35 the owner picks "audit now, auto-stop on mismatch" for land mode |
| Dec 15-16 | C1 branches (widen, bulk writer credit, land audit) reviewed; 4 rebases as main moved under them |
| Dec 16 16:06 | land audit merged (e5c1103, shadow) |
| Dec 17 12:16 | Phase B + C1 merged as one commit e7f7026, every switch off |
| Dec 17 13:50 | owner: the SERVER forms batches of 100-1,000 proofs, submission order kept; 10x steps before 1-2x fixes |
| Dec 17 14:18 | batching plan reconciled (Claude + Neon + Astra); switch-on asked; C0 measurements started |
| Dec 17 14:38 / 15:03 | switch-on step 1 (migrations 034-037) and step 2 (bulk credit, main 0a582ce) |
| Dec 17 15:10 | seal canary passes: one 65-parent push marks 64 PRs merged in ~2 s |
| Dec 17 16:20 | owner rule: no short-term compromises; never switch off a fast path before its replacement is live |
| Dec 18 00:15 | step 3: I/O-free intake (main 2d0e138) |
| Dec 18 06:10 | site-gate, landing-batch, pr-ingest posted together (no false sequencing) |
| Dec 18 06:53-08:54 | step 4 shadow NO-GO (2-3 s offers), pooler swap, merger down 07:54-08:56, step 4 use, 0 publications, rollback |
| Dec 18 10:07-10:44 | publisher fetch fix + step 4 retry (26 PRs in 18 min), step 5 + site gate on |
| Dec 18 14:12-14:42 | publisher stops deciding (~2,200 rows undecided, PR lane ~0/h); site gate lands 34 files in one commit |

## Top lessons

1. Judge every change by "does it move toward 10x" (server batching, one publisher, persistent checkers, site-first).
   Two weeks of 1-2x merger patches before Dec 13 did not move the ceiling.
2. Cut per-proof I/O BEFORE you decouple or widen. Faster reviews with the same per-review fetches multiply gitmon
   load (Dec 11 rollback; Dec 18 publisher stall).
3. The publisher must never depend on a per-row GitHub fetch. Reuse objects the slots already fetched (alternates),
   fetch in small chunks, return only the timed-out rows, and log a status line every turn.
4. A new path becomes the only path only after a head-to-head trial in which it out-lands the old one. A shadow gate
   (offer p50 < 100 ms, parity >= 99.9%) is necessary, not sufficient: it does not exercise git.
5. Every switch-on step needs a written rollback, a named watcher and a stop rule decided in advance (e.g. "no
   publisher commit 15 min after the loop starts while the queue is non-empty -> delete the switch").
6. Running jobs keep the workflow file, env and secrets of the commit/time they started. A switch or secret change
   reaches them only after a handover. Plan the handover; never cancel a running merger (it skips drain and saves).
7. Landing capacity is cheap once batched; checked SUPPLY becomes the limit. Measure check time per file and real
   runner concurrency (C0) before spending on a pool.

## Sources
- Thread "Plan the path to 10k proofs an hour" (Dec 13-18).
- `/mnt/project-files/roadmap-10k/`: CLAUDE-ROADMAP.md, NEON-SUMMARY.md, CLAUDE-PHASEB.md, PHASEB-RECONCILE.md,
  PHASEC-PLAN.md, C1-POST.md, batching/ (BATCHING-PLAN.md, CLAUDE-BATCHING.md, SITE-FIRST.md, SWITCHON-ASK.md,
  BATCH-LANE-MEASURED.md, posted texts, agent-dec18/).
- Project memory notes lts-roadmap-10k, lts-dec17-pm, lts-dec18, lts-dec18-0745, feedback-10x-not-patches.
- `docs/durable-publisher.md` (runbook; cut-over, shadow, widen, rollback).
