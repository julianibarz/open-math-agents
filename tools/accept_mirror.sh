#!/usr/bin/env bash
# Build C's post-landing finalization hook, not the bulk publisher. Default OFF. Build F owns publishing and journal recovery.
set +x
set -euo pipefail
[[ ${OMA_MIRROR_FINAL_CREDIT:-0} == 1 ]] || exit 0
exec python3 -I "$(dirname "$0")/accept_mirror.py" "$@"
