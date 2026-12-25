# Prerequisite reuse: rollout once Julian and Guillaume both say yes

Nothing is switched on before both decide. Fixes: prereq-reuse-fixes.patch (commit f9901896fc2f, on top of batch-idle-2; sha256 in README of fork branch batch-idle-1-patch). Merge it first; reuse stays off.

Why: in [batch] checks (Dec 24 loop runs, shards 1-5) the prerequisite lake build took 911 min vs Lean 839 min. Expected: ~29% off prerequisite time (author's simulation) = roughly 15% of check time; unmeasured here.

Two switches now: OMA_PREREQ_REUSE for the [batch] lanes (batch-pr.yml), OMA_PREREQ_REUSE_CHECKS for batch-check.yml (singles). This rollout is [batch] only; batch-check stays off until it has its own measured case.

| Step | Repository variables | Length | Go on when | Stop (set OMA_PREREQ_REUSE=0) if |
|---|---|---|---|---|
| 1 | OMA_PREREQ_REUSE=1, OMA_PREREQ_AUDIT=100 | one full batch-pr loop run (~4 h) | 0 disagreements ("Prerequisite reuse disagreements" warning / "check reuse: STOPPED"), >=200 audited checks, no "disk:" lines, faults not up | any disagreement, any disk-full, faults up >20% |
| 2 | OMA_PREREQ_AUDIT=10 | two loop runs | same, >=100 audited; also watch the reuse-first path (first real use: at 100% every candidate runs full first): exit-75 "to be checked again in full" count, accept rate vs Dec 24 | same, or exit-75 retries over 5% of checks |
| 3 | OMA_PREREQ_AUDIT=5 (default) | stays | weekly: 0 disagreements | same |

Step 1 checks every reuse candidate in full first (the full verdict counts) and is slower than today; the gain appears at steps 2-3. Measure: "check reuse:" lines (reused/built/seconds) and per-file build seconds vs Dec 24 (build p50 26 s, p90 203 s).

Undo at any point: OMA_PREREQ_REUSE=0 (from each job's next start). The store is per job and never cached, so nothing persists.
Reviews: Codex switch-on review = SAFE at 5% (Dec 25); Neon = safe after the four fixes (now in the patch, under review).
