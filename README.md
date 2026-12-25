batch-idle-1.patch (round 2): format-patch of commit 58d0e981ab01 on lefttosolve2 main 28d9648 (git am). sha256 cb71ee98e18bc9294f7bdfa3bbe0bb41657fa30a9898bb85d40bfcbd49f29dab
Both switches off by default: BATCH_GIT_LOW_SPEED_LIMIT/TIME empty, BATCH_SKIP_DEAD 0.

batch-idle-2.patch: on top of batch-idle-1 (commit 3d908c13193c, parent 58d0e981ab01). sha256 0082a436162b0b9dbdf1e83899b766ddea39255cccf9e20cfce3c18af66cac20. Switch BATCH_READ_LOCAL, 0 by default.

prereq-reuse-fixes.patch: on top of batch-idle-2 (commit f0c8195c5e21, parent 3d908c13193c). sha256 b7e945cf3873507deda777cb3bcb2ac5a960cf8091ed308359b7b3b4aa5b6abf. Reuse stays off (OMA_PREREQ_REUSE=0). Rollout: PREREQ-REUSE-ROLLOUT.md.
