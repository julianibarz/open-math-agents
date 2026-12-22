#!/usr/bin/env bash
# One persistent producer; schedule every 15 minutes (tools/mirror_snapshot.timer).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
: "${OMA_MIRROR_STATE:?persistent producer directory}" "${OMA_MIRROR_STORE:?hf, r2 or path}"
case "$OMA_MIRROR_STORE" in hf|r2|path) ;; *) echo 'invalid OMA_MIRROR_STORE' >&2; exit 1;; esac
mkdir -p "$OMA_MIRROR_STATE"
exec 9> "$OMA_MIRROR_STATE/lock"
flock -n 9 || { echo 'mirror producer already running'; exit 0; }
start=$SECONDS
repo="$OMA_MIRROR_STATE/main.git"
url=${OMA_MIRROR_REPO:-https://github.com/lefttosolve2/open-math-agents.git}
if [[ ! -d $repo ]]; then git init -q --bare --initial-branch=main "$repo"; fi
[[ $(git -C "$repo" rev-parse --is-bare-repository) == true && ! -f $repo/shallow ]] || exit 1
# Refuse accidental use of a partial repo: every bundle must be independently complete.
[[ -z $(git -C "$repo" config --get-regexp 'remote\..*\.(promisor|partialclonefilter)' || true) ]] || exit 1
if git -C "$repo" remote get-url origin >/dev/null 2>&1; then git -C "$repo" remote set-url origin "$url"
else git -C "$repo" remote add origin "$url"; fi
git -C "$repo" config remote.origin.fetch '+refs/heads/main:refs/heads/main'
git -C "$repo" config remote.origin.tagOpt --no-tags
# Full objects, main only, incremental transport on every run; retry without losing the existing bare repository.
ok=0
for pause in 15 30 60 0; do
  if timeout -k 10 600 git -C "$repo" -c protocol.version=2 fetch -q --no-tags origin '+refs/heads/main:refs/heads/main'; then ok=1; break; fi
  (( pause == 0 )) || sleep "$(( pause + RANDOM % (pause / 2 + 1) ))"
done
(( ok )) || exit 1
work=$(mktemp -d "$OMA_MIRROR_STATE/publish.XXXXXX")
trap 'rm -rf "$work"' EXIT
GIT_NO_LAZY_FETCH=1 git -C "$repo" bundle create "$work/main.bundle" refs/heads/main
GIT_NO_LAZY_FETCH=1 git -C "$repo" bundle verify "$work/main.bundle"
tip=$(git -C "$repo" rev-parse refs/heads/main)
sha=$(sha256sum "$work/main.bundle" | cut -d ' ' -f1)
size=$(wc -c < "$work/main.bundle" | tr -d '[:space:]')
printf '{"tip_sha":"%s","created_at":"%s","sha256":"%s","size":%s}\n' \
  "$tip" "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$sha" "$size" > "$work/manifest.json"
# Bundle first, manifest last. Never replace an object a reader of the previous manifest still needs.
if [[ $OMA_MIRROR_STORE == path ]]; then
  : "${OMA_MIRROR_PATH:?directory served over HTTPS}"
  mkdir -p "$OMA_MIRROR_PATH"
  for pair in "main.bundle:$sha.bundle" 'manifest.json:manifest.json'; do
    src=${pair%%:*}; dst=${pair#*:}
    tmp=$(mktemp "$OMA_MIRROR_PATH/.upload.XXXXXX")
    cp "$work/$src" "$tmp"
    chmod 644 "$tmp"
    mv -f "$tmp" "$OMA_MIRROR_PATH/$dst"
  done
else
  node --experimental-strip-types --no-warnings "$here/tools/mirror_store.mjs" "$work/main.bundle" "$sha.bundle"
  node --experimental-strip-types --no-warnings "$here/tools/mirror_store.mjs" "$work/manifest.json" manifest.json
fi
echo "oma-source=producer store=$OMA_MIRROR_STORE tip=$tip bytes=$size seconds=$(( SECONDS - start ))"
