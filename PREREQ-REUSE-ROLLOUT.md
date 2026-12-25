# Prerequisite reuse: rollout once Julian and Guillaume both say yes

Nothing is switched on before both decide. Fixes: prereq-reuse-fixes.patch (commit f0c8195c5e21, on top of batch-idle-2; sha256 in README of fork branch batch-idle-1-patch). Merge it first; reuse stays off.

Why: in [batch] checks (Dec 24 loop runs, shards 1-5) the prerequisite lake build took 911 min vs Lean 839 min. Expected: ~29% off prerequisite time (author's simulation) = roughly 15% of check time; unmeasured here.

| Step | Repository variables | Length | Go on when | Stop (set OMA_PREREQ_REUSE=0) if |
|---|---|---|---|---|
| 1 | OMA_PREREQ_REUSE=1, OMA_PREREQ_AUDIT=100 | one full batch-pr loop run (~4 h) + one batch-check day | 0 disagreements ("Prerequisite reuse disagreements" warning / "check reuse: STOPPED"), >=200 audited checks, no "disk:" lines, no rise in faults | any disagreement, any disk-full, faults up >20% |
| 2 | OMA_PREREQ_AUDIT=10 | one loop run | same, >=100 audited | same |
| 3 | OMA_PREREQ_AUDIT=5 (default) | stays | weekly: 0 disagreements | same |

At step 1 every reuse candidate is also checked in full first (the full verdict counts), so step 1 is slower than today; the time gain only appears at steps 2-3. Measure each step: "check reuse:" lines (reused/built/seconds) and per-file build seconds vs the Dec 24 baseline (build p50 26 s, p90 203 s).

Undo at any point: OMA_PREREQ_REUSE=0 (from each job's next start). The store is per job and never cached, so nothing persists.
Reviews: Codex switch-on review = SAFE at 5% (Dec 25); Neon = safe after the four fixes (now in the patch, under review).
