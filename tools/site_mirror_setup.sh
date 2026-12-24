#!/usr/bin/env bash
# Split jobs already checked out trusted tools. Reuse the same bootstrap in a disposable workspace;
# the caller keeps its existing clone command on failure. No mirror-only main is installed.
set +xv
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
[[ -f $ROOT/.github/site-mirror-history && -n ${OMA_MIRROR_URL:-} ]] || exit 1
: "${WS:?}" "${RUNNER_TEMP:?}"
lane=${1:?claim or land}
[[ $lane == claim || $lane == land ]] || exit 1
stage_root=${OMA_MIRROR_STAGE_ROOT:-/mnt/oma}
if ! mkdir -p "$stage_root" || [[ ! -w $stage_root ]]; then
  sudo mkdir -p "$stage_root" && sudo chown "$(id -u):$(id -g)" "$stage_root"
fi
scratch=$(mktemp -d "$stage_root/site-mirror.XXXXXXXX")
keep=0
finish() {
  if (( keep )); then
    rm -rf "$scratch/checkout" "$scratch/output" "$scratch/log"
  else
    rm -rf "$scratch"
    echo 'oma-source=site-mirror-setup result=skip; using normal clone' >&2
  fi
}
trap finish EXIT
trap 'exit 143' TERM HUP
trap 'exit 130' INT
mkdir -p "$scratch/checkout"
target=$WS
python3 -I "$ROOT/tools/mirror_disk.py" setup "$scratch" 0
full_objects=
[[ $lane != claim ]] || full_objects=1
if WS="$scratch/ws" OMA_MIRROR_SITE_LANE="$full_objects" OMA_MIRROR_DISK_GUARD=1 \
    GITHUB_WORKSPACE="$scratch/checkout" GITHUB_OUTPUT="$scratch/output" \
    timeout -k 10 1500 bash "$ROOT/tools/ws_mirror_fetch.sh" mirror > "$scratch/log" 2>&1 &&
    grep -qx ok=1 "$scratch/output" && [[ ! -e $target ]] &&
    python3 -I "$ROOT/tools/mirror_disk.py" setup "$scratch" 0 &&
    mkdir -p "$(dirname "$target")" && ln -s "$scratch/ws" "$target"; then
  keep=1
  cat "$scratch/log"
  exit 0
fi
exit 1
