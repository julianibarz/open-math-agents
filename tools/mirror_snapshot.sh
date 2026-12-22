#!/usr/bin/env bash
# One hz1 producer, scheduled by deploy/oma-mirror.timer. Secrets never enter argv.
set +xv
set -euo pipefail
umask 077
# Bound direct invocations too, including bundle creation and uploads; allow cleanup before 15 min.
if [[ ${1:-} != --within-slot ]]; then
  exec timeout -k 5 890 bash "$0" --within-slot
fi
start=$SECONDS
slot=880
config=${OMA_MIRROR_ENV_FILE:-/etc/oma-mirror/r2.env}
if [[ -e $config ]]; then
  owner=0
  # A different owner is allowed only for an explicit offline/development config path.
  [[ $config == /etc/oma-mirror/r2.env ]] || owner=$EUID
  [[ $(stat -c '%u:%a' "$config") == "$owner:600" || $(stat -c '%u:%a' "$config") == "$owner:400" ]] || {
    echo 'mirror env file must be owner-only (400/600), root-owned at /etc/oma-mirror/r2.env' >&2; exit 1;
  }
  source "$config"
elif [[ ${OMA_MIRROR_STORE:-r2} == r2 ]]; then
  echo 'mirror R2 env file is missing' >&2; exit 1
fi
: "${OMA_MIRROR_STATE:=/var/lib/oma-mirror}" "${OMA_MIRROR_STORE:=r2}"
case "$OMA_MIRROR_STORE" in r2|path) ;; *) echo 'invalid OMA_MIRROR_STORE (r2|path)' >&2; exit 1;; esac
: "${OMA_MIRROR_WARN_AFTER:=3}"
[[ $OMA_MIRROR_WARN_AFTER =~ ^[1-9][0-9]{0,5}$ ]] || exit 1
mkdir -p "$OMA_MIRROR_STATE"
exec 9> "$OMA_MIRROR_STATE/lock"
flock -n 9 || { echo 'mirror producer already running; skipped'; exit 0; }
work=$(mktemp -d "$OMA_MIRROR_STATE/publish.XXXXXX")
path_tmp=
trap 'rm -rf "$work"; [[ -z $path_tmp ]] || rm -f "$path_tmp"' EXIT
trap 'exit 124' TERM INT HUP
remaining() { echo "$(( slot - (SECONDS - start) ))"; }

# Ignore ambient Git credentials/tracing. A token is optional; the normal fetch is anonymous.
for name in ${!GIT_TRACE@}; do unset "$name"; done
unset GIT_CURL_VERBOSE GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS GIT_ASKPASS SSH_ASKPASS
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL="$work/gitconfig" GIT_TERMINAL_PROMPT=0
printf '[credential]\n\thelper =\n[core]\n\taskPass =\n' > "$GIT_CONFIG_GLOBAL"
chmod 600 "$GIT_CONFIG_GLOBAL"
if [[ -n ${OMA_MIRROR_GITHUB_TOKEN:-} ]]; then
  auth=$(printf 'x-access-token:%s' "$OMA_MIRROR_GITHUB_TOKEN" | base64 | tr -d '\n')
  printf '[http "https://github.com/lefttosolve2/open-math-agents"]\n\textraHeader = Authorization: Basic %s\n' "$auth" >> "$GIT_CONFIG_GLOBAL"
  unset auth
fi
unset OMA_MIRROR_GITHUB_TOKEN

if [[ $OMA_MIRROR_STORE == r2 ]]; then
  : "${OMA_MIRROR_R2_ACCOUNT_ID:?}" "${OMA_MIRROR_R2_BUCKET:?}" \
    "${OMA_MIRROR_R2_ACCESS_KEY_ID:?}" "${OMA_MIRROR_R2_SECRET_ACCESS_KEY:?}"
  [[ $OMA_MIRROR_R2_ACCOUNT_ID =~ ^[a-fA-F0-9]{32}$ && $OMA_MIRROR_R2_BUCKET =~ ^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$ ]] || exit 1
  credentials="$OMA_MIRROR_R2_ACCESS_KEY_ID:$OMA_MIRROR_R2_SECRET_ACCESS_KEY"
  [[ $credentials != *$'\n'* && $credentials != *$'\r'* ]] || exit 1
  credentials=${credentials//\\/\\\\}; credentials=${credentials//\"/\\\"}
  printf 'user = "%s"\n' "$credentials" > "$work/curlconfig"
  chmod 600 "$work/curlconfig"
  unset credentials OMA_MIRROR_R2_ACCESS_KEY_ID OMA_MIRROR_R2_SECRET_ACCESS_KEY
  endpoint="https://$OMA_MIRROR_R2_ACCOUNT_ID.r2.cloudflarestorage.com/$OMA_MIRROR_R2_BUCKET"
else
  : "${OMA_MIRROR_PATH:?directory served over HTTPS}"
  mkdir -p "$OMA_MIRROR_PATH"
fi

put() {
  local src=$1 key=$2 digest=$3 budget cache content status
  budget=$(remaining)
  (( budget > 5 )) || return 1
  if [[ $OMA_MIRROR_STORE == path ]]; then
    path_tmp=$(mktemp "$OMA_MIRROR_PATH/.upload.XXXXXX") || return 1
    if ! cp "$src" "$path_tmp" || ! chmod 644 "$path_tmp" || ! mv -f "$path_tmp" "$OMA_MIRROR_PATH/$key"; then
      rm -f "$path_tmp"
      path_tmp=
      return 1
    fi
    path_tmp=
  else
    cache='public, max-age=31536000, immutable'; content=application/octet-stream
    if [[ $key == manifest.json ]]; then cache='no-cache, max-age=0'; content=application/json; fi
    # -q disables ~/.curlrc. Do not redirect signed requests or expose credentials via --user.
    status=$(timeout -k 2 "$budget" curl -q --config "$work/curlconfig" --aws-sigv4 'aws:amz:auto:s3' \
      --fail --silent --show-error --proto '=https' --connect-timeout 20 --max-time "$budget" \
      --retry 2 --retry-delay 5 --retry-max-time "$budget" --output /dev/null --write-out '%{http_code}' \
      --header "x-amz-content-sha256: $digest" --header "Content-Type: $content" \
      --header "Cache-Control: $cache" --upload-file "$src" "$endpoint/$key") || return 1
    [[ $status =~ ^2[0-9][0-9]$ ]] || { echo 'oma-mirror: R2 PUT did not return success' >&2; return 1; }
  fi
}
load_good() {
  [[ -f $OMA_MIRROR_STATE/last-good ]] || return 1
  read -r tip sha size created fetched extra < "$OMA_MIRROR_STATE/last-good" || return 1
  [[ $tip =~ ^[0-9a-f]{40}$ && $sha =~ ^[0-9a-f]{64}$ && $size =~ ^[1-9][0-9]*$ && -z $extra &&
     $created =~ ^[0-9TZ:-]{20}$ && $fetched =~ ^[0-9TZ:-]{20}$ && -f $OMA_MIRROR_STATE/$sha.bundle ]]
}
publish_good() {
  local count=$1 digest
  load_good || return 1
  # Recheck cached bytes as well: a damaged/interrupted local file must never reach the store.
  [[ $(wc -c < "$OMA_MIRROR_STATE/$sha.bundle") -eq $size &&
     $(sha256sum "$OMA_MIRROR_STATE/$sha.bundle" | cut -d ' ' -f1) == "$sha" ]] || return 1
  printf '{"tip_sha":"%s","created_at":"%s","fetched_at":"%s","consecutive_failures":%s,"sha256":"%s","size":%s}\n' \
    "$tip" "$created" "$fetched" "$count" "$sha" "$size" > "$work/manifest.json" || return 1
  put "$OMA_MIRROR_STATE/$sha.bundle" "$sha.bundle" "$sha" || return 1
  digest=$(sha256sum "$work/manifest.json" | cut -d ' ' -f1) || return 1
  # A failed or partial bundle PUT cannot expose a manifest pointing to it.
  put "$work/manifest.json" manifest.json "$digest"
}
failures=0
if [[ -f $OMA_MIRROR_STATE/failures ]]; then read -r failures < "$OMA_MIRROR_STATE/failures"; fi
[[ $failures =~ ^[0-9]{1,9}$ ]] || { echo 'invalid mirror failure state' >&2; exit 1; }
failures=$(( 10#$failures + 1 ))
# Write ahead: even a killed run is counted. Reset only after a successful fresh publication.
printf '%s\n' "$failures" > "$work/failures"
mv -f "$work/failures" "$OMA_MIRROR_STATE/failures"
finish() {
  local rc=$?
  trap - EXIT
  set +e
  if (( rc != 0 )); then
    echo "oma-source=producer result=failed consecutive_failures=$failures; retaining last good snapshot" >&2
    if (( failures >= OMA_MIRROR_WARN_AFTER )); then
      echo "ALERT: oma-mirror has failed $failures consecutive runs on hz1" >&2
    fi
    # Preserve both timestamps on failure: repeated publication cannot defeat the 6h stale check.
    if load_good; then
      publish_good "$failures" || echo 'oma-mirror: last-good publication failed; existing remote objects retained' >&2
    fi
  fi
  rm -rf "$work"
  [[ -z $path_tmp ]] || rm -f "$path_tmp"
  exit "$rc"
}
trap finish EXIT
repo="$OMA_MIRROR_STATE/main.git"
url=https://github.com/lefttosolve2/open-math-agents
if [[ ! -d $repo ]]; then git init -q --bare --initial-branch=main "$repo"; fi
[[ $(git -C "$repo" rev-parse --is-bare-repository) == true && ! -f $repo/shallow ]]
[[ -z $(git -C "$repo" config --get-regexp 'remote\..*\.(promisor|partialclonefilter)' || true) ]]
if git -C "$repo" remote get-url origin >/dev/null 2>&1; then git -C "$repo" remote set-url origin "$url"
else git -C "$repo" remote add origin "$url"; fi
git -C "$repo" config remote.origin.fetch '+refs/heads/main:refs/heads/main'
git -C "$repo" config remote.origin.tagOpt --no-tags
# Spend at most 10 min fetching/backing off; reserve the rest for local packaging and publication.
fetch_start=$SECONDS; waited=0; delay=30; ok=0; attempt=0
while :; do
  elapsed=$(( SECONDS - fetch_start ))
  (( elapsed >= waited )) || elapsed=$waited
  budget=$(( 600 - elapsed ))
  (( budget > 5 )) || break
  attempt=$(( attempt + 1 ))
  if timeout -k 2 "$budget" git -C "$repo" -c protocol.version=2 -c gc.auto=0 -c maintenance.auto=false \
      fetch -q --no-tags origin '+refs/heads/main:refs/heads/main'; then
    ok=1; break
  fi
  pause=$(( delay + RANDOM % (delay / 4 + 1) ))
  (( pause <= 600 )) || pause=600
  elapsed=$(( SECONDS - fetch_start ))
  (( elapsed >= waited )) || elapsed=$waited
  (( elapsed + pause + 5 < 600 )) || break
  echo "oma-mirror: GitHub fetch attempt=$attempt failed; retry in ${pause}s" >&2
  sleep "$pause"
  waited=$(( elapsed + pause ))
  delay=$(( delay * 2 )); (( delay <= 600 )) || delay=600
done
(( ok )) || exit 1
fetched_now=$(date -u +%Y-%m-%dT%H:%M:%SZ)
new_tip=$(git -C "$repo" rev-parse refs/heads/main)
if [[ -f $OMA_MIRROR_STATE/last-good ]]; then
  load_good || { echo 'invalid last-good mirror state' >&2; exit 1; }
  git -C "$repo" merge-base --is-ancestor "$tip" "$new_tip" || {
    echo 'oma-mirror: refusing an older or divergent GitHub tip' >&2; exit 1;
  }
fi
# bundle create must finish successfully; verify in an empty repo to reject prerequisites.
GIT_NO_LAZY_FETCH=1 git -C "$repo" bundle create "$work/main.bundle" refs/heads/main
git init -q --bare "$work/verify.git"
GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" bundle verify "$work/main.bundle"
# Verify the pack and reachable objects too: bundle verify alone checks only the header/prerequisites.
GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" bundle unbundle "$work/main.bundle" > "$work/heads"
[[ $(cat "$work/heads") == "$new_tip refs/heads/main" ]]
git -C "$work/verify.git" update-ref refs/heads/main "$new_tip"
GIT_NO_LAZY_FETCH=1 git -C "$work/verify.git" fsck --full --no-dangling
sha=$(sha256sum "$work/main.bundle" | cut -d ' ' -f1)
size=$(wc -c < "$work/main.bundle" | tr -d '[:space:]')
created=$(date -u +%Y-%m-%dT%H:%M:%SZ)
mv -f "$work/main.bundle" "$OMA_MIRROR_STATE/$sha.bundle"
printf '%s %s %s %s %s\n' "$new_tip" "$sha" "$size" "$created" "$fetched_now" > "$work/last-good"
# Advance the local watermark BEFORE remote publication. A crash after a successful PUT cannot roll it back.
mv -f "$work/last-good" "$OMA_MIRROR_STATE/last-good"
publish_good 0
printf '0\n' > "$work/failures"
mv -f "$work/failures" "$OMA_MIRROR_STATE/failures"
echo "oma-source=producer result=ok store=$OMA_MIRROR_STORE tip=$tip bytes=$size consecutive_failures=0 seconds=$(( SECONDS - start ))"
