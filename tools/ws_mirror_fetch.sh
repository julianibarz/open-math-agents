#!/usr/bin/env bash
# Embedded before actions/checkout by mirror_workflow.py; no code is downloaded from the store.
# mirror: base + ordered incrementals -> verified seed -> sparse bootstrap + partial-clone, index-free WS.
# cache: existing ws_cache_fetch.sh policy, then a shallow sparse bootstrap from its local objects.
set +xv
set -euo pipefail
mode=${1:?mirror or cache}
: "${WS:?}" "${URL:?}" "${GITHUB_WORKSPACE:?}" "${RUNNER_TEMP:?}"
[[ $URL =~ ^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 1
[[ $mode == mirror || $mode == cache ]] || exit 1
start=$SECONDS; bytes=0; result=failed
mkdir -p "$(dirname "$WS")"
scratch=$(mktemp -d "$(dirname "$WS")/oma-mirror.XXXXXX")
finish() {
  echo "oma-source=$mode result=$result bytes=$bytes seconds=$(( SECONDS - start ))"
  rm -rf "$scratch"
}
trap finish EXIT
trap 'exit 143' TERM HUP
trap 'exit 130' INT
# Never hydrate objects while inspecting data supplied by the mirror/cache.
g() { GIT_NO_LAZY_FETCH=1 timeout -k 10 180 git "$@"; }
# Multi-GB local operations share the workflow's overall 25-minute limit.
g_bulk() { GIT_NO_LAZY_FETCH=1 timeout -k 10 900 git "$@"; }
checkout_sparse() {
  local dir=$1
  git -C "$dir" sparse-checkout set tools data .github
  timeout -k 10 180 git -C "$dir" checkout -q main
  git -C "$dir" remote set-url origin "$URL"
  # GITHUB_WORKSPACE is empty before actions/checkout on these GitHub-hosted runners.
  [[ -z $(ls -A "$GITHUB_WORKSPACE") ]] || { echo 'bootstrap workspace is not empty'; return 1; }
  shopt -s dotglob
  mv "$dir"/* "$GITHUB_WORKSPACE/"
  shopt -u dotglob
}
if [[ $mode == cache ]]; then
  before=$(du -sk "$WS/.git" | awk '{print $1 * 1024}')
  bytes=$before  # restored disk size, including a cache later rejected as damaged
  GITHUB_OUTPUT="$scratch/cache.out" bash "$(dirname "$0")/ws_cache_fetch.sh"
  [[ -f $scratch/cache.out ]] && grep -qx ok=1 "$scratch/cache.out" || exit 1
  # A failure hydrating the sparse bootstrap must not discard a usable (possibly stale) WS.
  sed 's/^ok=1$/ws_ok=1/' "$scratch/cache.out" >> "$GITHUB_OUTPUT"
  # Keep stale WS for downstream refreshes, but obtain executable tools with actions/checkout.
  if grep -qx stale=1 "$scratch/cache.out"; then result=stale; exit 0; fi
  g clone -q --single-branch --branch main --no-tags --depth=1 --filter=blob:none --no-checkout \
    --upload-pack='git -c uploadpack.allowFilter=true upload-pack' "file://$WS" "$scratch/checkout"
  git -C "$scratch/checkout" remote set-url origin "$URL"
  # The cache has no blobs; only the bootstrap's sparse files are hydrated from GitHub.
  checkout_sparse "$scratch/checkout"
  echo ok=1 >> "$GITHUB_OUTPUT"
else
  source "$(dirname "$0")/mirror_read.sh"
  mirror_read_init
  for attempt in 0 1; do
    retry_chain=0
    download "$base/manifest.json" "$scratch/manifest.json" 16777216
    # Validate the entire chain before downloading objects or contacting GitHub.
    python3 -I "$(dirname "$0")/mirror_manifest.py" "$scratch/manifest.json" --fresh > "$scratch/fields"
    if (( attempt == 1 )); then
      # A refreshed manifest may change the chain/base, but cannot change bytes at a write-once key.
      python3 -I "$(dirname "$0")/mirror_manifest.py" "$scratch/manifest.json" --previous "$scratch/previous.json" > /dev/null
    fi
    : "${OMA_MIRROR_MAX_LINKS:=4}"
    [[ $OMA_MIRROR_MAX_LINKS =~ ^[0-9]{1,6}$ ]] || exit 1
    if (( $(wc -l < "$scratch/fields") - 1 > 10#$OMA_MIRROR_MAX_LINKS )); then
      echo 'oma-mirror: long chain; using base plus GitHub delta'
      head -1 "$scratch/fields" > "$scratch/base-fields"
      mv "$scratch/base-fields" "$scratch/fields"
    fi
    seed="$scratch/seed"
    if [[ ${OMA_MIRROR_DISK_GUARD:-} == 1 ]]; then
      size=$(awk '{s += $4} END {printf "%.0f", s}' "$scratch/fields")
      python3 -I "$(dirname "$0")/mirror_disk.py" setup "$scratch" "$size"
    fi
    base_tip=$(head -1 "$scratch/fields" | cut -d ' ' -f2)
    if [[ -d $seed ]]; then
      if [[ ${seed_base:-} == "$base_tip" ]]; then
        # A 404 retry reuses imported objects, not multi-GB bundle files. Reset the
        # seed's branch so a replacement cumulative can start from the same base.
        g -C "$seed" update-ref refs/heads/main "$base_tip"
      else
        rm -rf "$seed"
      fi
    fi
    while read -r from tip sha size path; do
      if [[ -d $seed ]] && g -C "$seed" cat-file -e "$tip^{commit}" 2>/dev/null; then
        [[ $from == - ]] || g -C "$seed" merge-base --is-ancestor "$from" "$tip"
        g -C "$seed" update-ref refs/heads/main "$tip"
        continue
      fi
      bundle="$scratch/$sha.bundle"
      if [[ ! -f $bundle ]]; then
        download_rc=0
        download "$base/$path" "$bundle" "$size" || download_rc=$?
        if (( download_rc != 0 )); then
          rm -f "$bundle"
          if (( download_rc == 44 && attempt == 0 )) && [[ $from != - ]]; then
            retry_chain=1; break
          fi
          exit 1
        fi
      fi
      mirror_verify_bundle "$bundle" "$sha" "$size"
      if [[ $from == - ]]; then
        g_bulk clone -q --single-branch --branch main --no-tags --no-checkout "$bundle" "$seed"
        seed_base=$tip
      else
        [[ $(g -C "$seed" rev-parse refs/heads/main) == "$from" ]] || { echo 'broken incremental chain'; exit 1; }
        g -C "$seed" bundle verify "$bundle"
        g -C "$seed" -c fetch.fsckObjects=true fetch -q --no-tags "$bundle" refs/heads/main:refs/remotes/bundle/main
        [[ $(g -C "$seed" rev-parse refs/remotes/bundle/main) == "$tip" ]] || { echo 'bundle tip mismatch'; exit 1; }
        g -C "$seed" update-ref refs/heads/main "$tip"
        g -C "$seed" merge-base --is-ancestor "$from" "$tip" || exit 1
      fi
      [[ $(g -C "$seed" rev-parse refs/heads/main) == "$tip" ]] || { echo 'bundle tip mismatch'; exit 1; }
      rm -f "$bundle"
    done < "$scratch/fields"
    (( retry_chain == 1 )) || break
    echo 'oma-mirror: chain link returned 404; re-reading manifest once'
    cp "$scratch/manifest.json" "$scratch/previous.json"
    # Keep the verified seed (especially the large base) for reuse by the new chain.
  done
  rm -f "$scratch"/*.bundle
  tip=$(tail -1 "$scratch/fields" | cut -d ' ' -f2)
  g_bulk -C "$seed" fsck --full --no-dangling
  git -C "$seed" remote set-url origin "$URL"
  # MANDATORY, with no bypass setting: main is what a negotiated delta fetch from GitHub brings. The bundle's own
  # remote ref goes first, so that only that fetch can set it. Two more tries after a refusal.
  g -C "$seed" update-ref -d refs/remotes/origin/main
  before=$(du -sk "$seed/.git/objects" | awk '{print $1 * 1024}')
  delta_start=$SECONDS; delta_rc=0
  for n in 1 2 3; do
    delta_rc=0
    timeout -k 10 180 git -C "$seed" -c protocol.version=2 -c gc.auto=0 -c maintenance.auto=false \
      fetch -q --no-tags --negotiation-tip="$tip" origin '+refs/heads/main:refs/remotes/origin/main' || delta_rc=$?
    (( delta_rc != 0 && n < 3 )) || break
    sleep "$(( 60 * n + RANDOM % (30 * n + 1) ))"
  done
  after=$(du -sk "$seed/.git/objects" | awk '{print $1 * 1024}')
  echo "oma-source=github-delta result=$delta_rc bytes=$(( after > before ? after - before : 0 )) seconds=$(( SECONDS - delta_start )) byte_kind=object-disk-growth"
  (( delta_rc == 0 )) || exit "$delta_rc"
  expected=$(g -C "$seed" rev-parse --verify -q refs/remotes/origin/main) && [[ $expected =~ ^[0-9a-f]{40}$ ]] || { echo 'GitHub main was not fetched'; exit 1; }
  g -C "$seed" merge-base --is-ancestor "$tip" "$expected" || { echo 'bundle tip is not on GitHub main'; exit 1; }
  g -C "$seed" update-ref refs/heads/main "$expected"
  # Keep the seed full so the initial sparse checkout needs no GitHub blob requests. Transfer only commits/trees
  # into WS via a local, filtered upload-pack: same no-index, no-tags, main-only partial clone as the old path.
  git -C "$seed" config uploadpack.allowFilter true
  g_bulk clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$seed" "$scratch/ws"
  git -C "$scratch/ws" remote set-url origin "$URL"
  g clone -q --single-branch --branch main --no-tags --depth=1 --filter=blob:none --no-checkout "file://$seed" "$scratch/checkout"
  checkout_sparse "$scratch/checkout"
  # A switched-on site needs old blobs too: thin incremental bundles may delta against them. Keep the verified
  # seed's objects instead of throwing them away after the filtered clone. The switch is from verified GitHub main,
  # never inspected on unverified mirror history. Preserve partial-clone config for later ordinary Git fetches.
  if [[ ${OMA_MIRROR_SITE_LANE:-} == 1 && -f $GITHUB_WORKSPACE/.github/site-mirror-history ]]; then
    rm -rf "$scratch/ws/.git/objects"
    mv "$seed/.git/objects" "$scratch/ws/.git/objects"
    echo full_objects=1 >> "$GITHUB_OUTPUT"
  fi
  mkdir -p "$WS"
  [[ ! -e $WS/.git ]] || { echo 'WS already exists'; exit 1; }
  mv "$scratch/ws/.git" "$WS/.git"
  echo ok=1 >> "$GITHUB_OUTPUT"
fi
result=ok
