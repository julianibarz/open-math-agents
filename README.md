batch-idle-1.patch (round 2): format-patch of commit 58d0e981ab01 on lefttosolve2 main 28d9648 (git am). sha256 cb71ee98e18bc9294f7bdfa3bbe0bb41657fa30a9898bb85d40bfcbd49f29dab
Both switches off by default: BATCH_GIT_LOW_SPEED_LIMIT/TIME empty, BATCH_SKIP_DEAD 0.

batch-idle-2.patch: on top of batch-idle-1 (commit 661e5812ed06, parent 58d0e981ab01). sha256 5121d382f78c018eeef6cb3c8b44f70723eb512046a1d13160e5667bbe1f5d73. Switch BATCH_READ_LOCAL, 0 by default.
