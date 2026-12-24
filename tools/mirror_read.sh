#!/usr/bin/env bash
# Shared mirror transport. Sourced only by trusted consumers (also embedded before checkout).
# Caller owns scratch, bytes and the overall timeout. HTTPS only; no redirects.
mirror_verify_bundle() {
  local bundle=$1 sha=$2 size=$3
  [[ $(wc -c < "$bundle") -eq $size ]] || { echo 'bundle size mismatch'; return 1; }
  [[ $(sha256sum "$bundle" | cut -d ' ' -f1) == "$sha" ]] || { echo 'bundle sha256 mismatch'; return 1; }
}
mirror_read_init() {
  [[ ${OMA_MIRROR_URL:-} == https://* ]] || { echo 'mirror requires HTTPS'; exit 1; }
  base=${OMA_MIRROR_URL%/}
  # A base URL can be any custom HTTPS domain/path; never derive an R2 hostname from it.
  python3 -I - "$base" <<'PY'
import sys, urllib.parse
u = urllib.parse.urlsplit(sys.argv[1])
assert u.scheme == 'https' and u.hostname and not (u.username or u.password or u.query or u.fragment), 'bad mirror base URL'
assert not any(c.isspace() or ord(c) < 32 for c in sys.argv[1]), 'bad mirror base URL'
PY
  # Never follow redirects: every mirror GET must stay on the configured endpoint.
  auth_args=()
  if [[ -n ${OMA_MIRROR_R2_READ_KEY_ID:-}${OMA_MIRROR_R2_READ_SECRET:-} ]]; then
    [[ -n ${OMA_MIRROR_R2_READ_KEY_ID:-} && -n ${OMA_MIRROR_R2_READ_SECRET:-} ]] || {
      echo 'both mirror read credentials are required' >&2; exit 1;
    }
    credentials="$OMA_MIRROR_R2_READ_KEY_ID:$OMA_MIRROR_R2_READ_SECRET"
    [[ $credentials != *$'\n'* && $credentials != *$'\r'* ]] || exit 1
    credentials=${credentials//\\/\\\\}; credentials=${credentials//\"/\\\"}
    (umask 077; printf 'user = "%s"\n' "$credentials" > "$scratch/curlconfig")
    chmod 600 "$scratch/curlconfig"
    unset credentials OMA_MIRROR_R2_READ_KEY_ID OMA_MIRROR_R2_READ_SECRET
    auth_args=(--config "$scratch/curlconfig" --aws-sigv4 'aws:amz:auto:s3')
  fi
}
download() {
  local url=$1 dest=$2 limit=$3 tries=${4:-3} times=(--max-time 300) pause n status rc
  # A bundle can be several GB: one long try, given up when it is slow, never three from zero.
  if [[ $url == *.bundle ]]; then tries=1; times=(--max-time 900 --speed-limit 5242880 --speed-time 30); fi
  for (( n = 1; n <= tries; n++ )); do
    : > "$dest"
    rc=0
    status=$(curl -q "${auth_args[@]}" --fail --silent --show-error --proto '=https' \
        --connect-timeout 20 "${times[@]}" --max-filesize "$limit" \
        --output "$dest" --write-out '%{http_code}' "$url") || rc=$?
    [[ ! -f $dest ]] || bytes=$(( bytes + $(wc -c < "$dest") ))
    if (( rc == 0 )) && [[ $status == 200 ]]; then return 0; fi
    [[ $status != 404 ]] || return 44
    (( n < tries )) || return 1
    pause=$(( 5 * n + RANDOM % (5 * n + 1) )); sleep "$pause"
  done
}
