batch-idle-1.patch (round 2): format-patch of commit 58d0e981ab01 on lefttosolve2 main 28d9648 (git am). sha256 cb71ee98e18bc9294f7bdfa3bbe0bb41657fa30a9898bb85d40bfcbd49f29dab
Both switches off by default: BATCH_GIT_LOW_SPEED_LIMIT/TIME empty, BATCH_SKIP_DEAD 0.

batch-idle-2.patch (v2, Guillaume 07:56Z: the map's refs/batch/open/<n> must equal the head): on top of batch-idle-1 (commit 86ce39f96a1a, parent 58d0e981ab01). sha256 b84b3e784b5ea398c292fffc110a1015f3e0e266cd13a713d2f9e9a8605a6e49. Switch BATCH_READ_LOCAL, 0 by default.

prereq-reuse-fixes.patch (round 2): on top of batch-idle-2 (commit f9901896fc2f, parent 3d908c13193c). sha256 0740c588ddaad9ed6a08e6f367ea2715edf1d70d18788d0ec2ffe9bb6f99980e. Reuse stays off (OMA_PREREQ_REUSE=0, OMA_PREREQ_REUSE_CHECKS=0). Rollout: PREREQ-REUSE-ROLLOUT.md.
prereq-reuse-fixes-on-main.patch: the same fixes on main 28d9648 alone (commit 23b1e2e60aea), for testing without parts 1 and 2. sha256 ddba8df4e8ad60157e456b83dc513121c3ad0de17df49c2984601fd1d2a24d8e. prereq-reuse-fixes.patch still applies on top of parts 1 + 2 (v2).

batch-check-first-1103Z.tsv: refresh for .github/batch-check-first.tsv from the 25 Dec 11:03Z recount, format <number>TAB<head sha>; 1,633 rows (open singles, oldest first, one per file, file not on main 937e138bd6c8, statement or parent step on main; 67 more skipped: no readable head). sha256 3a3d34dec032f588431919d7fad92300ce27c1f138ff18c8f3138f167e951641


single-batch-yield.patch v2 (git apply on main 9f99f6f60523; Neon r1 fixes): single PRs hold behind an older open [batch] of another author that the shared list/map shows with the file (#220974), switch .github/merger-batch-yield ("on"), off by default. sha256 3d64ce4654a89a61fed6e437b9b99746a8f05675b5a48fc51cdcdb33c5127d1b
prereq-wait-hold.patch v3 (git apply on main 9eed3953e343; v2 + tests/prereqwait.test.mjs on test.yml's store-test list, F1): site claims leave out files deferred for a reduction not on main while the index does not show it; job var SITE_PREREQ_WAIT_HOLD=1, off by default; switch-on parked (F2/F3 open). sha256 934bc6dca55aa766cdda7778401515fdc33c7c8d6838a77bf4d50d1c6f909d97

site-main-stale.patch (git apply on main 4f004ea5b175): a [site] claim whose fetch of main failed three times (GitHub 429) goes on with the checkout main at most SITE_MAIN_STALE_SECONDS old (own claim ref, else origin/main from the main-clone artifact); landing still fetches main. Var unset/0 = off. sha256 cc261a0c2dbfca62c913ff33a0294e6d85abfac76bf8a5a1cd59f619bb3ee0e2

check-source-chain.patch v3 (git apply on main 761b5cc4b64d; Neon r1+r2 fixes: newer run dispatches, listing failure tolerated): a separate next job (after save, not if cancelled) sleeps to run start+15 min, skips if another check-source run is queued/running, dispatches with ~5 min backoff then fails red; save keeps the concurrency group and gets step timeouts; var CHECK_SOURCE_CHAIN=1, off; retention 1 day. sha256 e578d0d76163d1e49363f1371a18c67185b7aa6d137daf79c99ced1c5214e4be

claim-file-wait.patch v3 (git apply on main a2ef5b34e88f; + r2 fix: proofs-only test uncorrelated, built once a statement; Neon r1 fixes: only submissions of proofs alone are split, holdBlocked counts a waiting proof as no free sibling, lapses counted per sweep under fileWait): a proof behind an earlier receipt of its path waits on its own; var SITE_CLAIM_FILE_WAIT=1, off. sha256 9f127cba49563b9f6c493f19e39ed3f9bb1a164ec4116df25c5e7f0ec0a320e8
standby-copies.patch v1 (git apply on main b5186e905151; merger slot copies made on standby, switch .github/merger-standby-copies, off by default; sha256 eb21f0dc5aa0ad67423e54612953d76475e3b22476981de1fe3828f2a08d5e8f)
