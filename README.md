batch-idle-1.patch (round 2): format-patch of commit 58d0e981ab01 on lefttosolve2 main 28d9648 (git am). sha256 cb71ee98e18bc9294f7bdfa3bbe0bb41657fa30a9898bb85d40bfcbd49f29dab
Both switches off by default: BATCH_GIT_LOW_SPEED_LIMIT/TIME empty, BATCH_SKIP_DEAD 0.

batch-idle-2.patch (v2, Guillaume 07:56Z: the map's refs/batch/open/<n> must equal the head): on top of batch-idle-1 (commit 86ce39f96a1a, parent 58d0e981ab01). sha256 b84b3e784b5ea398c292fffc110a1015f3e0e266cd13a713d2f9e9a8605a6e49. Switch BATCH_READ_LOCAL, 0 by default.

prereq-reuse-fixes.patch (round 2): on top of batch-idle-2 (commit f9901896fc2f, parent 3d908c13193c). sha256 0740c588ddaad9ed6a08e6f367ea2715edf1d70d18788d0ec2ffe9bb6f99980e. Reuse stays off (OMA_PREREQ_REUSE=0, OMA_PREREQ_REUSE_CHECKS=0). Rollout: PREREQ-REUSE-ROLLOUT.md.
prereq-reuse-fixes-on-main.patch: the same fixes on main 28d9648 alone (commit 23b1e2e60aea), for testing without parts 1 and 2. sha256 ddba8df4e8ad60157e456b83dc513121c3ad0de17df49c2984601fd1d2a24d8e. prereq-reuse-fixes.patch still applies on top of parts 1 + 2 (v2).

batch-check-first-1103Z.tsv: refresh for .github/batch-check-first.tsv from the 25 Dec 11:03Z recount, format <number>TAB<head sha>; 1,633 rows (open singles, oldest first, one per file, file not on main 937e138bd6c8, statement or parent step on main; 67 more skipped: no readable head). sha256 3a3d34dec032f588431919d7fad92300ce27c1f138ff18c8f3138f167e951641

single-batch-yield.patch (git apply on main 9f99f6f60523): single PRs hold for an older open [batch] of another author with the same file (#220974), switch .github/merger-batch-yield ("on"), off by default. sha256 ede2047a942ac9e968575a144618f120cbd62c489483068be45fda6fbdc1a3f8
