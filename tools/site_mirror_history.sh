#!/usr/bin/env bash
# Optional claim prefetch. stdout is a negotiation tip only; main/HEAD/origin/main are NEVER written.
# All failures fall through to the existing Git path with one diagnostic. No code from the mirror is run.
set +xv
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
[[ -f $ROOT/.github/site-mirror-history && -n ${OMA_MIRROR_URL:-} ]] || exit 0

if [[ ${1:-} != --worker ]]; then
  budget=${SITE_MIRROR_SECONDS:-60}
  [[ $budget =~ ^[1-9][0-9]{0,3}$ ]] || budget=60
  deadline=${SITE_DEADLINE:-0}
  [[ $deadline =~ ^[0-9]{1,12}$ ]] || deadline=0
  deadline=$(( 10#$deadline ))
  if (( deadline > 0 )); then
    left=$(( deadline - $(date +%s) - 2 ))
    (( budget <= left )) || budget=$left
  fi
  if (( budget > 0 )) && tip=$(timeout -k 1 "$budget" bash "$0" --worker 2>/dev/null) && [[ $tip =~ ^[0-9a-f]{40}$ ]]; then
    printf '%s\n' "$tip"
    echo "oma-source=site-mirror result=ok tip=$tip" >&2
  else
    echo 'oma-source=site-mirror result=skip; using normal main fetch' >&2
  fi
  exit 0
fi

exec 3>&1
exec > /dev/null
: "${WS:?}" "${REPO:?}"
[[ $REPO =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 1
export GIT_NO_LAZY_FETCH=1
repo=$WS
g() { git -C "$repo" -c gc.auto=0 -c maintenance.auto=false "$@"; }
gd=$(g rev-parse --absolute-git-dir)
[[ $(g rev-parse --is-shallow-repository) == false ]] || exit 1
# Serialize imports across all mirror URLs, without waiting behind an overlapping claim.
key=$(printf '%s' "${OMA_MIRROR_URL%/}" | sha256sum | cut -d ' ' -f1)
state="$gd/oma-site-mirror/$key"
mkdir -p "$state"
exec 9> "$gd/oma-site-mirror/lock"
flock -n 9 || exit 1
ws_dir=$(cd "$WS" && pwd -P)  # split WS may be a symlink from RUNNER_TEMP to /mnt/oma
scratch=$(mktemp -d "$(dirname "$ws_dir")/site-mirror-claim.XXXXXXXX")
# Downloads and any read credentials stay outside .git, even if the process is killed before cleanup.
stage="refs/oma-site-mirror/${scratch##*/}"
finish() { rm -rf "$scratch"; }
trap finish EXIT
trap 'exit 143' TERM HUP
trap 'exit 130' INT
# Quarantine all objects until the entire chain and GitHub ancestry have passed. A rejection,
# timeout or thin-pack overflow removes only these new objects, never a live pack/ref's objects.
objects=$(g rev-parse --path-format=absolute --git-path objects)
main_tips=()
for ref in refs/remotes/origin/main "${BATCH_MAIN_REF:-refs/batch/main}"; do
  if main_tip=$(g rev-parse -q --verify "$ref^{commit}"); then main_tips+=("$main_tip"); fi
done
# Refs are quarantined too: a concurrent live reader must never see a ref whose
# objects exist only in staging. Only immutable main OIDs are copied for ancestry checks.
git init -q --bare "$scratch"
printf '%s\n' "$objects" > "$scratch/objects/info/alternates"
repo=$scratch
disk() { python3 -I "$ROOT/tools/mirror_disk.py" claim "$objects" "$scratch" "$1" "$2"; }
bytes=0
source "$ROOT/tools/mirror_read.sh"
mirror_read_init
download "$base/manifest.json" "$scratch/manifest.json" 16777216 1
python3 -I "$ROOT/tools/mirror_manifest.py" "$scratch/manifest.json" --fresh --remember "$state/known.json" > "$scratch/fields"
max_links=${OMA_MIRROR_MAX_LINKS:-4}
max_bytes=${SITE_MIRROR_MAX_BYTES:-536870912}
[[ $max_links =~ ^[0-9]{1,6}$ && $max_bytes =~ ^[1-9][0-9]{0,11}$ ]] || exit 1
(( $(wc -l < "$scratch/fields") - 1 <= 10#$max_links )) || exit 1
tip=$(tail -1 "$scratch/fields" | cut -d ' ' -f2)
if ! g cat-file -e "$tip^{commit}"; then
  # A claim never downloads the multi-GB base. A new base not present here uses today's Git path.
  read -r from local_base sha size path < "$scratch/fields"
  g cat-file -e "$local_base^{commit}"
  g update-ref refs/heads/base "$local_base"
  total=0
  # Preflight the entire needed chain before any bundle GET; cumulative links start at the local base.
  while read -r from to sha size path; do
    [[ $from != - ]] || continue
    if ! g cat-file -e "$to^{commit}"; then total=$(( total + size )); fi
  done < "$scratch/fields"
  (( total <= 10#$max_bytes )) || exit 1
  while read -r from to sha size path; do
    [[ $from != - ]] || continue
    g cat-file -e "$from^{commit}"
    if ! g cat-file -e "$to^{commit}"; then
      bundle="$scratch/$sha.bundle"
      disk "$size" 1
      download "$base/$path" "$bundle" "$size"
      mirror_verify_bundle "$bundle" "$sha" "$size"
      g bundle verify "$bundle"
      disk 0 1
      python3 -I "$ROOT/tools/mirror_disk.py" run git -C "$scratch" -c gc.auto=0 -c maintenance.auto=false \
        -c fetch.unpackLimit=1 -c pack.writeReverseIndex=false -c fetch.writeCommitGraph=false -c fetch.fsckObjects=true \
        fetch -q --no-tags --no-write-fetch-head --refmap= "$bundle" "+refs/heads/main:$stage"
      [[ $(g rev-parse "$stage") == "$to" ]] || exit 1
      rm -f "$bundle"
      disk 0 0
    fi
    g merge-base --is-ancestor "$from" "$to"
  done < "$scratch/fields"
fi
# Local, previously fetched main can prove ancestry without a GitHub read. Otherwise exactly one REST compare,
# using the same gh endpoint as .github/main_clone.sh. No retries, pagination or separate tip lookup.
verified=0
for main_tip in "${main_tips[@]}"; do
  if g merge-base --is-ancestor "$tip" "$main_tip"; then verified=1; break; fi
done
if (( ! verified )); then
  answer=$(gh api "repos/$REPO/compare/$tip...refs/heads/main?per_page=1" \
    --jq '[.status, .base_commit.sha, .merge_base_commit.sha] | @tsv')
  IFS=$'\t' read -r status base_commit merge_base <<< "$answer"
  [[ ( $status == ahead || $status == identical ) && $base_commit == "$tip" && $merge_base == "$tip" ]] || exit 1
fi
# A hard admission cap is deliberate: once full, subsequent refreshes use normal Git. No
# repack of the multi-GB seed and no deletion of packs that concurrent readers might need.
disk 0 0
shopt -s nullglob
for pack in "$scratch/objects/pack/"*.pack; do
  name=${pack##*/}; name=${name%.pack}
  # Install pack before index. Identical packs already present need no replacement.
  [[ -f $objects/pack/$name.pack ]] || mv "$pack" "$objects/pack/$name.pack"
  [[ -f $objects/pack/$name.idx ]] || mv "$scratch/objects/pack/$name.idx" "$objects/pack/$name.idx"
done
printf '%s\n' "$tip" >&3
