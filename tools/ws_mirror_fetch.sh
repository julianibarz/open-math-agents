#!/usr/bin/env bash
# Embedded before actions/checkout by mirror_workflow.py; no code is downloaded from the store.
# mirror: full bundle -> verified full seed -> sparse bootstrap + blobless, index-free WS.
# cache: existing ws_cache_fetch.sh policy, then a shallow sparse bootstrap from its local objects.
set -euo pipefail
mode=${1:?mirror or cache}
: "${WS:?}" "${URL:?}" "${GITHUB_WORKSPACE:?}" "${RUNNER_TEMP:?}"
[[ $URL =~ ^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 1
[[ $mode == mirror || $mode == cache ]] || exit 1
start=$SECONDS; bytes=0; result=failed
scratch=$(mktemp -d "$RUNNER_TEMP/oma-mirror.XXXXXX")
finish() {
  echo "oma-source=$mode result=$result bytes=$bytes seconds=$(( SECONDS - start ))"
  rm -rf "$scratch"
}
trap finish EXIT
# Never hydrate objects while inspecting data supplied by the mirror/cache.
g() { GIT_NO_LAZY_FETCH=1 timeout -k 10 180 git "$@"; }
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
  g clone -q --single-branch --branch main --no-tags --depth=1 --filter=blob:none --no-checkout \
    --upload-pack='git -c uploadpack.allowFilter=true upload-pack' "file://$WS" "$scratch/checkout"
  git -C "$scratch/checkout" remote set-url origin "$URL"
  # The cache has no blobs; only the bootstrap's sparse files are hydrated from GitHub.
  checkout_sparse "$scratch/checkout"
  echo ok=1 >> "$GITHUB_OUTPUT"
else
  [[ ${OMA_MIRROR_URL:-} == https://* ]] || { echo 'mirror requires HTTPS'; exit 1; }
  base=${OMA_MIRROR_URL%/}
  download() {
    local url=$1 dest=$2 limit=$3 pause n
    for n in 1 2 3; do
      : > "$dest"
      if curl --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
          --connect-timeout 20 --max-time 300 --max-filesize "$limit" \
          --output "$dest" "$url"; then
        bytes=$(( bytes + $(wc -c < "$dest") )); return 0
      fi
      [[ ! -f $dest ]] || bytes=$(( bytes + $(wc -c < "$dest") ))
      (( n == 3 )) && return 1
      pause=$(( 5 * n + RANDOM % (5 * n + 1) )); sleep "$pause"
    done
  }
  download "$base/manifest.json" "$scratch/manifest.json" 65536
  # Parse as data; immutable content-addressed names prevent mixed publications. No URLs from the manifest.
  python3 -I - "$scratch/manifest.json" > "$scratch/fields" <<'PY'
import datetime, json, re, sys
m = json.load(open(sys.argv[1]))
assert re.fullmatch(r'[0-9a-f]{40}', m['tip_sha']), 'bad tip_sha'
assert re.fullmatch(r'[0-9a-f]{64}', m['sha256']), 'bad sha256'
assert type(m['size']) is int and 0 < m['size'] <= 100 * 1024**3, 'bad size'
assert re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ', m['created_at']), 'bad created_at'
created = datetime.datetime.strptime(m['created_at'], '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=datetime.timezone.utc)
age = (datetime.datetime.now(datetime.timezone.utc) - created).total_seconds()
assert -300 <= age <= 6 * 3600, 'stale or future manifest'
print(m['tip_sha'], m['sha256'], m['size'])
PY
  read -r tip sha size < "$scratch/fields"
  bundle="$scratch/main.bundle"
  download "$base/$sha.bundle" "$bundle" "$size"
  [[ $(wc -c < "$bundle") -eq $size ]] || { echo 'bundle size mismatch'; exit 1; }
  [[ $(sha256sum "$bundle" | cut -d ' ' -f1) == "$sha" ]] || { echo 'bundle sha256 mismatch'; exit 1; }
  # Clone/verify locally before any GitHub request. A prerequisite (incremental) bundle fails here.
  g clone -q --single-branch --branch main --no-tags --no-checkout "$bundle" "$scratch/seed"
  seed="$scratch/seed"
  g -C "$seed" bundle verify "$bundle"
  [[ $(g -C "$seed" rev-parse refs/heads/main) == "$tip" ]] || { echo 'bundle tip mismatch'; exit 1; }
  g -C "$seed" fsck --full --no-dangling
  rm "$bundle"  # free the downloaded full pack before making the two filtered clones
  git -C "$seed" remote set-url origin "$URL"
  # Exactly one advertisement and one negotiated delta fetch. A moving tip fails closed; no second fetch.
  advertised=$(timeout -k 10 60 git ls-remote --exit-code "$URL" refs/heads/main)
  read -r expected ref extra <<< "$advertised"
  [[ $expected =~ ^[0-9a-f]{40}$ && $ref == refs/heads/main && -z ${extra:-} && $advertised != *$'\n'* ]] || exit 1
  before=$(du -sk "$seed/.git/objects" | awk '{print $1 * 1024}')
  delta_start=$SECONDS; delta_rc=0
  timeout -k 10 180 git -C "$seed" -c protocol.version=2 -c gc.auto=0 -c maintenance.auto=false \
    fetch -q --no-tags --negotiation-tip="$tip" origin '+refs/heads/main:refs/remotes/origin/main' || delta_rc=$?
  after=$(du -sk "$seed/.git/objects" | awk '{print $1 * 1024}')
  echo "oma-source=github-delta result=$delta_rc bytes=$(( after > before ? after - before : 0 )) seconds=$(( SECONDS - delta_start )) byte_kind=object-disk-growth"
  (( delta_rc == 0 )) || exit "$delta_rc"
  [[ $(g -C "$seed" rev-parse refs/remotes/origin/main) == "$expected" ]] || { echo 'GitHub tip mismatch'; exit 1; }
  g -C "$seed" merge-base --is-ancestor "$tip" "$expected" || { echo 'bundle tip is not on GitHub main'; exit 1; }
  g -C "$seed" update-ref refs/heads/main "$expected"
  # Keep the seed full so the initial sparse checkout needs no GitHub blob requests. Transfer only commits/trees
  # into WS via a local, filtered upload-pack: same no-index, no-tags, main-only partial clone as the old path.
  git -C "$seed" config uploadpack.allowFilter true
  g clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$seed" "$scratch/ws"
  git -C "$scratch/ws" remote set-url origin "$URL"
  g clone -q --single-branch --branch main --no-tags --depth=1 --filter=blob:none --no-checkout "file://$seed" "$scratch/checkout"
  checkout_sparse "$scratch/checkout"
  mkdir -p "$WS"
  [[ ! -e $WS/.git ]] || { echo 'WS already exists'; exit 1; }
  mv "$scratch/ws/.git" "$WS/.git"
  echo ok=1 >> "$GITHUB_OUTPUT"
fi
result=ok
