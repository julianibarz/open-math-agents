batch-idle-1.patch (round 2): format-patch of commit 58d0e981ab01 on lefttosolve2 main 28d9648 (git am). sha256 cb71ee98e18bc9294f7bdfa3bbe0bb41657fa30a9898bb85d40bfcbd49f29dab
Both switches off by default: BATCH_GIT_LOW_SPEED_LIMIT/TIME empty, BATCH_SKIP_DEAD 0.

batch-idle-2.patch (v2, Guillaume 07:56Z: the map's refs/batch/open/<n> must equal the head): on top of batch-idle-1 (commit 86ce39f96a1a, parent 58d0e981ab01). sha256 b84b3e784b5ea398c292fffc110a1015f3e0e266cd13a713d2f9e9a8605a6e49. Switch BATCH_READ_LOCAL, 0 by default.

prereq-reuse-fixes.patch (round 2): on top of batch-idle-2 (commit f9901896fc2f, parent 3d908c13193c). sha256 0740c588ddaad9ed6a08e6f367ea2715edf1d70d18788d0ec2ffe9bb6f99980e. Reuse stays off (OMA_PREREQ_REUSE=0, OMA_PREREQ_REUSE_CHECKS=0). Rollout: PREREQ-REUSE-ROLLOUT.md.
prereq-reuse-fixes-on-main.patch: the same fixes on main 28d9648 alone (commit 23b1e2e60aea), for testing without parts 1 and 2. sha256 ddba8df4e8ad60157e456b83dc513121c3ad0de17df49c2984601fd1d2a24d8e. prereq-reuse-fixes.patch still applies on top of parts 1 + 2 (v2).

batch-check-first-1103Z.tsv: refresh for .github/batch-check-first.tsv from the 25 Dec 11:03Z recount, format <number>TAB<head sha>; 1,633 rows (open singles, oldest first, one per file, file not on main 937e138bd6c8, statement or parent step on main; 67 more skipped: no readable head). sha256 3a3d34dec032f588431919d7fad92300ce27c1f138ff18c8f3138f167e951641


single-batch-yield.patch v2 (git apply on main 9f99f6f60523; Neon r1 fixes): single PRs hold behind an older open [batch] of another author that the shared list/map shows with the file (#220974), switch .github/merger-batch-yield ("on"), off by default. sha256 3d64ce4654a89a61fed6e437b9b99746a8f05675b5a48fc51cdcdb33c5127d1b
prereq-wait-hold.patch v3 (git apply on main 9eed3953e343; v2 + tests/prereqwait.test.mjs on test.yml's store-test list, F1): site claims leave out files deferred for a reduction not on main while the index does not show it; job var SITE_PREREQ_WAIT_HOLD=1, off by default; switch-on parked (F2/F3 open). sha256 934bc6dca55aa766cdda7778401515fdc33c7c8d6838a77bf4d50d1c6f909d97

site-main-stale.patch (git apply on main 4f004ea5b175): a [site] claim whose fetch of main failed three times (GitHub 429) goes on with the checkout main at most SITE_MAIN_STALE_SECONDS old (own claim ref, else origin/main from the main-clone artifact); landing still fetches main. Var unset/0 = off. sha256 cc261a0c2dbfca62c913ff33a0294e6d85abfac76bf8a5a1cd59f619bb3ee0e2

check-source-chain.patch v4 (git apply on main 0cff3e636523; wait moved into the new run before saving, next beside save, continue-on-error; sha256 cfe58cf6ddf8a67f71a66306227d95b87c6dfa60ebf6e017372f307098152c6c)

claim-file-wait.patch v4 (git apply on main 0c0187174eea; + Guillaume review A/B/C; + r2 fix: proofs-only test uncorrelated, built once a statement; Neon r1 fixes: only submissions of proofs alone are split, holdBlocked counts a waiting proof as no free sibling, lapses counted per sweep under fileWait): a proof behind an earlier receipt of its path waits on its own; var SITE_CLAIM_FILE_WAIT=1, off. sha256 381d6c6e1e29c476d94fb866910d0bde6cb1a9fe567ac181864c8ca1b4e08f34
standby-copies.patch v3 (git apply on main 72f7122d00f0; + Neon U27 and U28 fixes; merger slot copies made on standby, switch .github/merger-standby-copies, off by default; sha256 67cde70d00cae8e6aecfe41405d860dbceda9af34bd85fb58f05fdae317a609e)
