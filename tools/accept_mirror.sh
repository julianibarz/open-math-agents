#!/usr/bin/env bash
# Bulk mirror of files the checking server (hz1) accepted with a signed receipt: the site keeps each checked file
# waiting in state 'accepted', mirror_state 'pending', without credit. This job puts
# up to ACCEPT_MIRROR_MAX (2000) of them on main in ONE commit, instead of one push per claim, and tells the site which
# receipts are on main ('mirrored'). That report latches final credit eligibility. The append-only receipt chain
# stays unchanged; definitively skipped rows return to the normal queue without credit ('mirror_requeue').
# Inconclusive holds stay pending until a later pass resolves them; holds never expire into skips.
#
# OFF unless SITE_ACCEPT_MIRROR=1 (the repository variable; anything else: exit 0 before any call, to the site or GitHub).
# On, it refuses to run (exit 1, before any call) without ACCEPT_MIRROR_KEYS, hz1's pinned production keys: every
# receipt's Ed25519 signature is checked here again; a test key id (hz1-test*, or any id with "test" in it) is never taken.
#
# The queue (app/api/queue, the batch job's OIDC token from batch-pr.yml on main, as tools/site_batch.sh):
#   mirror_pending {limit, after?} -> {ok, more, files: [{seq, path, sha256, gitBlob, content, acceptedAt, envCommit,
#           acceptance: {seq, claim, hzKeyId, hzSeq, acceptedAt}, receipt: {record, sig, key_id}}]}: accepted receipts with mirror_state 'pending', seq ascending, seq > after,
#           at most limit (the site caps it at 2000, and at its byte cap; a row whose body cannot be served yet ends the
#           page: an empty page with more: true ends this round, the cursor kept); read only. (git_blob is taken as a
#           synonym of gitBlob.)
#   mirrored {seqs (1-2000), acceptances, mirror_sha, already?, lagSeconds?} -> {ok, updated}: those receipts' bytes are on main in
#           mirror_sha (already: recovered from that exact first-parent mirror commit); the site sets mirror_state
#           'done' and makes credit owed, once. ACCEPT_MIRROR_MAX is capped at 2000: more would land and never be done.
#   mirror_requeue {seqs (1-2000), acceptances, reason} -> {ok, updated}: definitively skipped rows return to the queue without credit.
# (docs/accept-mirror.md)
#
# Per round: the pending rows read after a cursor (pages of ACCEPT_MIRROR_PAGE, 200, up to ACCEPT_MIRROR_MAX rows and
# ACCEPT_MIRROR_MB (64) MB of content; the cursor, $BC/mirror.cursor, moves past every row read, stuck ones too, so
# rows left pending never starve the later ones, saved once the round is done (not when the deadline stopped it before
# its push); back to 0 once the end of the queue is reached, at most once a run). Each file checked
# against its receipt (the record's seq, path, verdict "accepted", sha256 and git_blob, and the row's own sha256 and
# gitBlob, all against the bytes served; its Ed25519 signature over the record's exact bytes; the record's
# snapshot_commit // env_commit // the row's envCommit, 40 hex, for the Land-audit line): any mismatch is logged and the file is never mirrored
# (requeued). Then main fetched; first-parent mirror commits recover previously landed receipts before basis checks.
# A path already on main without this receipt's verified mirror landing is a conflict, even with identical bytes
# ($BC/mirror.skip); when main's bytes there came from a merged pull request, said so (the site's path barrier should
# have refused that accept: claude/shadow-accept-r2, live P1-2); two pending receipts of one path, identical bytes too:
# the lower one only. The rest pass lint's already-proved gate on the exact main parent (targeted rule/data and incumbent proof reads),
# then ONE commit on main as fetched, built without a checkout (a temporary index: read-tree, update-index, write-tree --missing-ok, all with GIT_NO_LAZY_FETCH=1, as
# tools/batch_lib.sh), "[site] <n> files (claim m...)" by the job's identity, one "Mirrored: <seq> <path> <sha256>" line
# and one "Land-audit: leanfast <path> <commit>" line per file (tools/land_audit.py audits them: no stock check ran).
# No "Receipt:" line: ordinary credit recovery never treats a mirror commit as an ordinary site landing.
# site_batch.sh may verify a Mirrored: prerequisite for the same-submission filing-order exemption only.
# The push keeps the landings' etiquette (tools/batch_lib.sh): the merger's turn (merger_yield_for, then merger_push_ok
# checked again AFTER the site's kill-switch check, right before the push, which also sets the push's timeout), every
# wait for the merger (both checks) capped at SITE_LAND_YIELD_CAP (600) s from the first, then pushed as outside any
# turn; the push gap (gap_wait_for, BATCH_PUSH_GAP / BATCH_PUSH_STAMP), main as fetched as the lease
# (--force-with-lease). A refused push: main moved (a race) or a server error: main fetched again, the commit made again
# on it, tried again with a growing pause, ACCEPT_MIRROR_TRIES (6) times; a push whose answer was lost is found on main
# (ls-remote, or the next fetch) and counts as pushed. Nothing pushed while .github/publisher-lanes on main is "use"
# (the sole publisher lands everything then) or cannot be read (its blob fetched once when not in the clone; failing
# that: nothing pushed), nor while .github/land-audit-stop is on main (the checking server's accepts may not land
# without the stock check), nor past ACCEPT_MIRROR_DEADLINE. Those switches are read right after each fetch of main,
# the first one at a round's start: while one is on, no row is read, checked or planned (exit 3).
#
# Needs: WS (a blob-less clone of main, shallow is fine (--depth 500; every fetch of main is --depth=500 too; this
# bounds parent generations, NOT total commits), `origin` = GitHub; its refs move, never a
# checkout), BC (work dir, kept across the job's calls), GH_TOKEN (the push), a GitHub OIDC token (GitHub Actions'
# id-token, or SITE_OIDC), ACCEPT_MIRROR_KEYS (JSON {key_id: base64 raw Ed25519 public key}; key_id the first 16 hex of
# the key's sha256). Optional: OMA_SITE (https://lefttosolve.com), ACCEPT_MIRROR_MAX (2000, at most 2000),
# ACCEPT_MIRROR_PAGE (200), ACCEPT_MIRROR_MB (64), ACCEPT_MIRROR_ROUNDS (1), ACCEPT_MIRROR_TRIES (6),
# ACCEPT_MIRROR_DEADLINE (epoch seconds; a round it stops before the push ends the run and keeps the cursor),
# ACCEPT_MIRROR_ORIGIN_S (120: the run's seconds, all conflicts together, for looking up where main's conflicting bytes
# came from), ACCEPT_MIRROR_HISTORY_COMMITS (32000), ACCEPT_MIRROR_ENV_S (60),
# BATCH_PUSH_GAP, BATCH_PUSH_STAMP, SITE_LAND_YIELD_CAP.
# Kill switch: the site's mirror actions refusing (OMA_ACCEPT_KILL or the D1 kill row: HTTP 409 accept_killed;
# OMA_ACCEPT_CREDIT off: HTTP 409 accept_credit_off; also taken: 403/423 with such an error, and any 404) stop the run at
# once, nothing pushed; checked again right before every push.
# Mirror lag: accepted_at (the row's acceptedAt) -> on main, logged per report (min, median, max) and sent with it.
# Exit: 0 done (or off, or nothing pending, or stopped by the kill switch); 1 an error (or no pinned keys); 3 stopped by
# a switch on main (publisher lanes on or unreadable, land audit stop); 5 a site report failed (retried next pass).
# A failed final report is persisted with its exact landed commit, so later edits cannot strand that landing.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
log() { echo "$(date -u +%H:%M:%S) accept-mirror: $*" >&2; }
die() { log "$1"; exit "${2:-1}"; }
if [[ ${SITE_ACCEPT_MIRROR:-0} != 1 ]]; then log "off (SITE_ACCEPT_MIRROR is not 1): nothing read, nothing pushed"; exit 0; fi
if [[ -z ${ACCEPT_MIRROR_KEYS:-} ]]; then
  echo "::error title=Accept mirror::ACCEPT_MIRROR_KEYS (hz1's pinned production keys) is not set: the mirror refuses to run"
  die "ACCEPT_MIRROR_KEYS (hz1's pinned production keys) is not set: refusing to run, nothing read, nothing pushed"
fi
source "$ROOT/tools/batch_lib.sh" || die "cannot load tools/batch_lib.sh"
WS="${WS:?}"; BC="${BC:?}"; mkdir -p "$BC" || exit 1
SITE="${OMA_SITE:-https://lefttosolve.com}"
G=(git -C "$WS")
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
BOT_NAME="github-actions[bot]"; BOT_EMAIL="41898282+github-actions[bot]@users.noreply.github.com"
num() { local v=${1:-}; [[ $v =~ ^[0-9]{1,7}$ ]] && (( 10#$v >= $3 && 10#$v <= $4 )) && echo $(( 10#$v )) || echo "$2"; }   # value, default, min, max
# (MAX at most 2000: the site's 'mirrored' refuses more seqs than that, so more would land and never be marked done)
MAX=$(num "${ACCEPT_MIRROR_MAX:-}" 2000 1 2000); PAGE=$(num "${ACCEPT_MIRROR_PAGE:-}" 200 1 2000)
BYTES=$(( $(num "${ACCEPT_MIRROR_MB:-}" 64 1 512) * 1048576 ))
ROUNDS=$(num "${ACCEPT_MIRROR_ROUNDS:-}" 1 1 1000); TRIES=$(num "${ACCEPT_MIRROR_TRIES:-}" 6 1 50)
YCAP=$(num "${SITE_LAND_YIELD_CAP:-}" 600 1 3600)
deadline=${ACCEPT_MIRROR_DEADLINE:-0}; [[ $deadline =~ ^[0-9]{1,12}$ ]] || deadline=0; deadline=$(( 10#$deadline ))
time_left() { (( deadline == 0 || $(date +%s) + ${1:-0} <= deadline )); }
# Use Git's URL matcher for scope comparisons, in config order: extraheaders from a less specific
# earlier scope remain active until an empty reset. Credentials travel in the environment, never argv.
origin_url=$("${G[@]}" remote get-url origin) || die "cannot read origin URL"
headers=$("${G[@]}" config --get-regexp '^http\.(.*\.)?extraheader$' 2>/dev/null); rc=$?
(( rc <= 1 )) || die "cannot read workspace HTTP headers"
declare -a auth_matches=()
declare -A auth_seen=()
auth_marker="acceptmirrorscope${BASHPID}"
auth_scope=""; header=""
if [[ $origin_url == http://* || $origin_url == https://* ]]; then
  while IFS= read -r h; do
    [[ -n $h ]] || continue
    k=${h%% *}; v=${h#"$k"}; v=${v# }
    [[ $k == http.*extraheader ]] || die "cannot parse workspace HTTP headers"
    if [[ -z ${auth_seen[$k]:-} ]]; then
      rc=0; "${G[@]}" -c "${k%extraheader}$auth_marker=match" config --get-urlmatch "http.$auth_marker" "$origin_url" >/dev/null 2>&1 || rc=$?
      case $rc in
        0) auth_matches+=("$k"); auth_seen[$k]=yes ;;
        1) auth_seen[$k]=no ;;
        *) die "cannot match workspace HTTP headers" ;;
      esac
    fi
    [[ ${auth_seen[$k]} == yes ]] || continue
    if [[ -n $auth_scope && $auth_scope != "$k" ]]; then
      matched=$("${G[@]}" -c "${auth_scope%extraheader}$auth_marker=best" -c "${k%extraheader}$auth_marker=candidate" \
        config --get-urlmatch "http.$auth_marker" "$origin_url") || die "cannot match workspace HTTP headers"
      [[ $matched == candidate ]] || continue
    fi
    auth_scope=$k
    [[ -n $v ]] || header=""
    [[ ${v,,} != authorization:* ]] || header=$v
  done <<< "$headers"
  [[ -n $auth_scope && $auth_scope != http.extraheader ]] || auth_scope="http.$origin_url.extraheader"
  if [[ -n ${GH_TOKEN:-} ]]; then
    header="AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)"
  fi
fi
git_config_env() {
  local n=${GIT_CONFIG_COUNT:-0}
  export "GIT_CONFIG_KEY_$n=$1" "GIT_CONFIG_VALUE_$n=$2" GIT_CONFIG_COUNT=$(( n + 1 ))
}
git_config_env http.extraheader ''
for k in "${auth_matches[@]}"; do [[ $k == http.extraheader ]] || git_config_env "$k" ''; done
# A final reset at the selected scope also clears additive values from earlier, less specific scopes.
if [[ -n $auth_scope ]]; then
  git_config_env "$auth_scope" ''
  [[ -z $header ]] || git_config_env "$auth_scope" "$header"
fi
unset header headers h k v matched auth_matches auth_seen auth_scope auth_marker
unset -f git_config_env

# --- the pinned keys (lib/hzreceipt.ts verifyReceipt's key rule and its exact-bytes rule): mandatory ------------------
KEYDIR="$BC/mirror-keys"; rm -rf "$KEYDIR"; mkdir -p "$KEYDIR" || exit 1; HAVE_KEYS=0
while IFS=$'\t' read -r kid kb; do
  [[ $kid =~ ^[A-Za-z0-9_.:-]{1,64}$ ]] || { log "a key with an unusable id: not taken"; continue; }
  if [[ ${kid,,} == *test* ]]; then log "key $kid: a test key, never taken"; continue; fi
  [[ $(base64 -d <<< "$kb" 2>/dev/null | wc -c) == 32 ]] || { log "key $kid: not 32 bytes of base64, not taken"; continue; }
  [[ $(base64 -d <<< "$kb" | sha256sum | cut -c1-16) == "$kid" ]] || { log "key $kid: its id is not the first 16 hex of its sha256, not taken"; continue; }
  # (the raw key as DER SubjectPublicKeyInfo: the Ed25519 prefix, then the 32 bytes)
  { printf '\x30\x2a\x30\x05\x06\x03\x2b\x65\x70\x03\x21\x00'; base64 -d <<< "$kb"; } |
    openssl pkey -pubin -inform DER -outform PEM -out "$KEYDIR/$kid.pem" 2>/dev/null && HAVE_KEYS=1
done < <(jq -r 'to_entries[] | select(.value | type == "string") | [.key, .value] | @tsv' <<< "$ACCEPT_MIRROR_KEYS" 2>/dev/null)
if (( ! HAVE_KEYS )); then
  echo "::error title=Accept mirror::no key in ACCEPT_MIRROR_KEYS can be used (production keys only): the mirror refuses to run"
  die "no key in ACCEPT_MIRROR_KEYS can be used: refusing to run, nothing read, nothing pushed"
fi
sig_ok() {  # $1 the receipt (JSON): 0 when its sig verifies over the record's exact bytes under a key taken above
  local kid f="$BC/sig.$BASHPID"
  kid=$(jq -r '.key_id // "" | strings' <<< "$1")
  [[ $kid =~ ^[A-Za-z0-9_.:-]{1,64}$ && -r $KEYDIR/$kid.pem ]] || return 1
  [[ $(jq -r '.record | fromjson | .key_id // ""' <<< "$1" 2>/dev/null) == "$kid" ]] || return 1
  jq -j '.record' <<< "$1" > "$f.msg" && jq -r '.sig' <<< "$1" | base64 -d > "$f.sig" 2>/dev/null || { rm -f "$f".*; return 1; }
  openssl pkeyutl -verify -pubin -inkey "$KEYDIR/$kid.pem" -rawin -in "$f.msg" -sigfile "$f.sig" > /dev/null 2>&1; local rc=$?
  rm -f "$f".*; return $rc
}

# --- the site (the same token and call as tools/site_batch.sh: a fresh OIDC token per call, the body on stdin) -------
token() {
  if [[ -n ${SITE_OIDC:-} ]]; then printf '%s' "$SITE_OIDC"; return 0; fi
  [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]] || return 1
  curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value'
}
# The kill switch (the site's OMA_ACCEPT_KILL, or credit at acceptance off: OMA_ACCEPT_CREDIT): the mirror actions refuse
# with one of these errors (HTTP 409 as the site does; 403 or 423 too), or HTTP 404 (an older site without the actions: the same); the
# mirror then stops at once, nothing pushed. killed: the site's answer.
KILL_ERRORS='^(accept_killed|accept_kill|accept_off|accept_credit_off|accept_disabled|mirror_disabled|mirror_off)$'
rm -f "$BC/mirror.killed"
killed() { head -c 200 "$BC/mirror.killed" 2>/dev/null | tr -cd '[:alnum:] _.-'; }
queue_api() {  # $1 a JSON object (the action and its fields); prints the answer; fails unless HTTP 200 (3 tries); 4: the
  # kill switch (killed: the site's answer), never tried again
  local t code oidc e ao="$BC/api.$BASHPID.out"
  for t in 1 2 3; do
    code=000
    if oidc=$(token); then
      code=$(OIDC="$oidc" jq -c '. + {oidc: env.OIDC}' <<< "$1" |
        curl -sS -m 60 -o "$ao" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary @- "$SITE/api/queue" 2>/dev/null) || code=000
      [[ $code == 200 ]] && { cat "$ao"; rm -f "$ao"; return 0; }
      if [[ $code =~ ^(403|404|409|423)$ ]]; then
        e=$(jq -r '.error // "" | strings' "$ao" 2>/dev/null) || e=""
        # (in a file too: the callers read the answer in a command substitution, a subshell)
        if [[ $e =~ $KILL_ERRORS || $code == 404 ]]; then printf 'HTTP %s%s\n' "$code" "${e:+ $e}" > "$BC/mirror.killed"; rm -f "$ao"; return 4; fi
      fi
    fi
    log "the site's queue ($(jq -r '.action' <<< "$1")): try $t of 3 failed, HTTP $code$(jq -r '.error // empty | strings | select(test("^[A-Za-z0-9_]{1,40}$")) | ": " + .' "$ao" 2>/dev/null)"
    rm -f "$ao"; (( t == 3 )) || sleep $(( 5 * t ))
  done
  return 1
}

# --- main --------------------------------------------------------------------------------------------------------------
fetch_main() {  # main into refs/batch/main, 500 parent generations from its tip; LIVE its commit
  local w=120 lock; time_left 0 || return 1
  # WS belongs exclusively to this serial job; no fetch is still running between calls. Recover a
  # shallow transaction left by SIGKILL (including when the entire previous mirror was killed).
  lock=$("${G[@]}" rev-parse --git-path shallow.lock) || return 1
  [[ $lock == /* ]] || lock=$WS/$lock
  [[ ! -e $lock ]] || { log "recovering stale workspace shallow.lock"; rm -f -- "$lock" || return 1; }
  merger_t0=$(date +%s)   # (the look's start: tools/batch_lib.sh merger_yield_for)
  # (--depth=500 on every fetch, as the clone: without it, a merge of a pull request whose branch forked before the
  # clone's shallow boundary brings that branch's whole history, down to main's root (Neon's repro: a depth-10 clone of
  # a 101-commit repo held 73 commits after one fetch). 500 from main's tip along every parent holds main's last 200
  # first-parent commits (the merger's turn) and its last hour (the push gap), but NOT a bounded total commit count.
  # Older basis ancestry is read separately,
  # never by deepening this workspace)
  timeout -k 5 "$w" "${G[@]}" fetch -q --no-tags --depth=500 origin "+refs/heads/main:refs/batch/main" 2>/dev/null || return 1
  LIVE=$("${G[@]}" rev-parse -q --verify refs/batch/main) || return 1
  return 0
}
# .github/publisher-lanes on main as fetched (tools/batch_lib.sh publisher_lanes_on's rule: "use <expiry>" unexpired: the
# lanes go through the sole publisher). Fail closed: 0 use, 1 off (no such file, or a mode other than an unexpired use),
# 2 unreadable. The switch's blob is read with no lazy fetch from the clone, else from the job's own checkout ($ROOT,
# when its blob id is main's); else (a switch edited on main since the job started, which the blob-less clone does not
# have) fetched ONCE from GitHub (then in the clone); failing that: unreadable, nothing pushed.
mirror_publisher_lanes() {
  local line oid mode exp f=$ROOT/.github/publisher-lanes
  line=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$1" -- .github/publisher-lanes 2>/dev/null) || return 2
  [[ -n $line ]] || return 1
  oid=$(awk '$2 == "blob" { print $3; exit }' <<< "$line")
  [[ $oid =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || return 2
  if GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$oid" 2>/dev/null; then
    line=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file blob "$oid" 2>/dev/null) || return 2
  elif [[ -f $f && $("${G[@]}" hash-object --no-filters -- "$f" 2>/dev/null) == "$oid" ]]; then
    line=$(cat -- "$f") || return 2
  else
    log ".github/publisher-lanes on main changed since the job started: its blob fetched"
    line=$(GIT_NO_LAZY_FETCH=0 timeout -k 5 60 "${G[@]}" cat-file blob "$oid" 2>/dev/null) || return 2
  fi
  line=${line%%$'\n'*}
  read -r mode exp _ <<< "$line"
  [[ $mode == use && $exp =~ ^[0-9]{1,12}$ ]] && (( 10#$exp > $(date +%s) )) && return 0
  return 1
}
# switches on main as fetched: 0 the mirror may push, 3 it may not (and why, logged)
switches_ok() {
  local o p=0
  mirror_publisher_lanes "$LIVE" || p=$?
  if (( p == 0 )); then log ".github/publisher-lanes on main is use (the sole publisher lands): nothing pushed here"; return 3; fi
  if (( p == 2 )); then log ".github/publisher-lanes on main could not be read: nothing pushed"; return 3; fi
  o=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$LIVE" -- .github/land-audit-stop 2>/dev/null) || { log "main's tree could not be read: nothing pushed"; return 3; }
  [[ -z $o ]] || { log "the land audit stop (.github/land-audit-stop) is on main: no checking server's accept lands without the stock check"; return 3; }
  return 0
}

# --- the cursor and the job's skip list (both in $BC, kept across this job's calls) -----------------------------------
CURSOR=$(head -c 20 "$BC/mirror.cursor" 2>/dev/null); [[ $CURSOR =~ ^[0-9]{1,12}$ ]] && CURSOR=$(( 10#$CURSOR )) || CURSOR=0
RUN_START=$CURSOR; WRAPPED=0; NEXT=$CURSOR
save_cursor() { printf '%s\n' "$CURSOR" > "$BC/mirror.cursor.$$" && mv -f "$BC/mirror.cursor.$$" "$BC/mirror.cursor"; }
touch "$BC/mirror.skip"
# The persisted claim + signed identity + acceptance time distinguish successive checks of the same bytes.
declare -A ACCEPTANCE=()
skip_reason() { awk -F'\t' -v s="$1" -v b="$2" -v a="${ACCEPTANCE[$1]:-}" '$1 == s && $2 == b && $3 == a { print $4; exit }' "$BC/mirror.skip"; }
skip_note() { printf '%s\t%s\t%s\t%s\n' "$1" "$2" "${ACCEPTANCE[$1]:-}" "$3" >> "$BC/mirror.skip"; }
identities() { local seq; for seq; do printf '%s\n' "${ACCEPTANCE[$seq]}"; done | jq -sc '.'; }
# Collect by reason so a whole page of skipped rows costs a bounded number of site calls.
declare -a REQUEUE_SEQ=() REQUEUE_REASON=()
requeue_note() { [[ $1 =~ ^[1-9][0-9]{0,11}$ ]] || return 0; REQUEUE_SEQ+=("$1"); REQUEUE_REASON+=("$2"); }
report_requeued() {
  local i reason seqs rc
  (( ${#REQUEUE_SEQ[@]} )) || return 0
  for (( i = 0; i < ${#REQUEUE_SEQ[@]}; i++ )); do printf '%s\t%s\n' "${REQUEUE_SEQ[$i]}" "${REQUEUE_REASON[$i]}"; done > "$BC/mirror.requeue"
  while IFS= read -r reason; do
    seqs=$(awk -F'\t' -v r="$reason" '$2 == r { print $1 }' "$BC/mirror.requeue" | jq -sc 'unique')
    identities $(jq -r '.[]' <<< "$seqs") > "$BC/mirror.identities.json" || return 1
    rc=0
    queue_api "$(jq -nc --slurpfile ids "$BC/mirror.identities.json" --argjson s "$seqs" --arg r "$reason" '{action: "mirror_requeue", seqs: $s, acceptances: $ids[0], reason: $r}')" >/dev/null || rc=$?
    if (( rc )); then
      REPORT_FAILED=1; CURSOR=0; save_cursor
      (( rc != 4 )) || KILL_STOP=1
      log "the site's mirror_requeue report failed: nothing more pushed; retry the pending rows next pass"
      return "$rc"
    fi
    log "requeued $(jq length <<< "$seqs") receipts: $reason"
  done < <(cut -f2 "$BC/mirror.requeue" | sort -u)
  REQUEUE_SEQ=(); REQUEUE_REASON=()
}


# One round's rows: the pending rows after the cursor, up to MAX rows and BYTES of content (a first row alone over
# BYTES: taken alone). NEXT, the cursor after a clean round (round() saves it then, never before: rows a round left
# unpushed, as at the run's deadline, are read again): the last row read (stuck rows too: the later ones are reached);
# back to 0 at the end of the queue (the stuck ones are looked at again on the next pass). MORE=1: another round may
# find more. A run goes back to the first row at most once, and only when it started past it: rows stuck at the head
# of the queue are read once per run, never once per round.
read_rows() {
  local after=$CURSOR start=$CURSOR got=0 bytes=0 ans page np n k b lim rc ended=0 cut=0
  : > "$BC/mirror.rows"
  while (( got < MAX && bytes < BYTES )); do
    lim=$(( MAX - got < PAGE ? MAX - got : PAGE ))
    rc=0; ans=$(queue_api "$(jq -nc --argjson l "$lim" --argjson a "$after" '{action: "mirror_pending", limit: $l} + (if $a > 0 then {after: $a} else {} end)')") || rc=$?
    if (( rc == 4 )); then log "the site refuses the mirror (kill switch: $(killed)): stopped, nothing pushed"; return 4; fi
    if (( rc )); then (( got )) && { cut=1; break; }; log "the site's mirror_pending failed: nothing mirrored"; return 1; fi
    np=$(jq '.files | if type == "array" then length else 0 end' <<< "$ans" 2>/dev/null) || np=0
    [[ $np =~ ^[0-9]+$ ]] || np=0
    if (( np == 0 )); then
      # (an empty page with more: a row the site cannot serve yet; this round stops there, the cursor kept)
      if jq -e '.more == true' <<< "$ans" > /dev/null 2>&1; then cut=1; log "an empty page with more rows behind it: the site cannot serve the next row yet"; else ended=1; fi
      break
    fi
    page=$(jq -c --argjson rem $(( BYTES - bytes )) --argjson any "$got" '
      (.files | if type == "array" then . else [] end) | reduce .[] as $x ({b: 0, out: [], stop: false};
        if .stop then . else
          ((try ($x.content | strings | utf8bytelength) catch 0) // 0) as $n
          | if .b + $n > $rem and ((.out | length) > 0 or $any > 0) then .stop = true else .b += $n | .out += [$x] end
        end)' <<< "$ans") || { log "the site's answer could not be read: nothing mirrored"; return 1; }
    n=$(jq '.out | length' <<< "$page"); b=$(jq '.b' <<< "$page")
    # (the byte cap reached at the first row of a page after the first: nothing of the page taken; the cursor stays
    # past the last row read, never back to 0)
    if (( n == 0 )) && jq -e '.stop' <<< "$page" > /dev/null; then log "the round's byte cap ($(( BYTES / 1048576 )) MB) reached at $got rows"; break; fi
    jq -c '.out[]' <<< "$page" >> "$BC/mirror.rows"
    got=$(( got + n )); bytes=$(( bytes + b ))
    k=$(jq '[.out[] | try .seq catch null | numbers | floor] | max // 0' <<< "$page")
    # (a site whose seqs do not move forward: the end, never a loop)
    [[ $k =~ ^[0-9]+$ ]] && (( k > after )) || { ended=1; break; }
    after=$k
    jq -e '.stop' <<< "$page" > /dev/null && { log "the round's byte cap ($(( BYTES / 1048576 )) MB) reached at $got rows"; break; }
    if ! jq -e '.more == true' <<< "$ans" > /dev/null 2>&1 && (( np < lim )); then ended=1; break; fi
  done
  MORE=0
  if (( ended )); then
    # (nothing after the cursor: the next round starts from the first row, once a run, when the run started past it)
    NEXT=0; if (( got == 0 && start > 0 && RUN_START > 0 && ! WRAPPED )); then MORE=1; WRAPPED=1; fi
  else
    NEXT=$after; (( cut )) || MORE=1
  fi
  GOT=$got
}

# one round: rows read, checked, mirrored
declare -a SEQ=() PATHS=() BLOB=() SHA=() ENV=() SENV=() PREREQS=() ACC=() ADD=() ALREADY=() CONFLICT=() HELD=()
round() {
  local rc
  # (nothing of the previous round's is used again: a lost push of the previous round is found on main as "already")
  SEQ=(); PATHS=(); BLOB=(); SHA=(); ENV=(); SENV=(); PREREQS=(); ACC=(); ADD=(); ALREADY=(); CONFLICT=(); HELD=(); C=""; PUSHED=""; MORE=0; GOT=0; DEFERRED=0
  BASIS_CHECK=(); BASIS_HISTORY_ERROR=(); BASIS_BUDGET_LIVE=""; BASIS_ATTEMPT=""; BASIS_GRAPH_BLOCKED=0
  REQUEUE_SEQ=(); REQUEUE_REASON=(); ACCEPTANCE=()
  # (the switches on main first: while one is on, nothing of the queue is read, checked or planned (a 5-minute pass was
  # its page reads, signature checks, plan and lookups for no push); exit 3 at once, the cursor kept. A fetch that fails
  # here: the rows read as before, and mirror()'s fetches (their tries) and its switch check decide before any push)
  if fetch_main; then rc=0; switches_ok || rc=$?; (( rc == 0 )) || return "$rc"; fi
  rc=0; read_rows || rc=$?; (( rc == 0 )) || return "$rc"
  rc=0; round_rows || rc=$?
  # (the cursor saved only after a clean round: rows the run's deadline left unpushed (DEFERRED), or a failed or
  # stopped round's, are read again by the next pass; a failed report has set it back to 0 itself)
  if (( rc == 0 && ! DEFERRED && ! REPORT_FAILED && ! KILL_STOP )); then CURSOR=$NEXT; save_cursor; fi
  return "$rc"
}
round_rows() {
  (( GOT )) || { (( MORE )) || log "nothing pending"; return 0; }
  # each row against its receipt, from the bytes served (one jq for every row's fields, \x1f between them and a last
  # field END: an empty or missing field never shifts the others; the bytes, row by row)
  local skipped=0 why j row cf="$BC/mirror.content" b s r rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsenv rsha rblob racc rpre rend
  jq -r 'def s: if . == null then "" else tostring end;
    # lib/acceptshadow.ts normPrereqs / PRE_RE (only statement/reduction inputs).
    def prereqs:
      (if type == "array" then .
       elif type == "object" then to_entries | map({path: .key, blob: .value})
       else null end) as $ps
      | if $ps == null then "!invalid"
        elif all($ps[]; type == "object" and
          (.path | type == "string" and test("\\A(statements|reductions)/(?:[A-Za-z0-9_\u0027-][A-Za-z0-9_.\u0027-]*/){0,8}[A-Za-z0-9_.\u0027-]+\\.lean\\z") and (contains("..") | not)) and
          (.blob | type == "string" and test("\\A[0-9a-f]{40}\\z")))
        then $ps | map(.path) | unique | join(" ") else "!invalid" end;
    try (
      ((.receipt.record | strings | fromjson? | objects) // null) as $r
      | [ ((.seq | numbers | floor | tostring) // ""), ((.path | strings) // ""), (.content | type),
          (if $r == null then "-" else ($r.seq | s) end), ($r.path | s), ($r.verdict | s), ($r.sha256 | s),
          ($r.git_blob | s), (($r.snapshot_commit // $r.env_commit // .envCommit // .env_commit) | s), ($r.env_commit | s),
          (.sha256 | s), ((.gitBlob // .git_blob) | s),
          (((.acceptedAt // .accepted_at) | strings | sub("\\.[0-9]+Z$"; "Z") | fromdateiso8601? | floor | tostring) // ""),
          ($r.prereqs | prereqs), "END" ]
      | map(gsub("[\u001f\n\r]"; " ")) | join("\u001f")
    ) catch "-"' "$BC/mirror.rows" > "$BC/mirror.fields" || { log "the rows could not be read: nothing mirrored"; return 1; }
  # (mirror.rows and mirror.fields line by line together: one row each, jq -c output holds no newline)
  while IFS=$'\x1f' read -r rseq rpath ctype rcs rcp rcv rcsha rcblob renv rsenv rsha rblob racc rpre rend <&3 && IFS= read -r row <&4; do
    local identity_seq identity
    identity_seq=$(jq -r 'try (.seq | numbers | select(. == floor)) catch empty' <<< "$row")
    identity=$(jq -cS 'try .acceptance // null' <<< "$row")
    if [[ $identity_seq =~ ^[1-9][0-9]{0,11}$ && $identity != null && -n $identity ]]; then ACCEPTANCE[$identity_seq]=$identity
    else log "a pending row without its persisted acceptance identity: held for a compatible site"; continue; fi
    [[ $rend == END ]] || { requeue_note "$(jq -r 'try (.seq | numbers | select(. == floor)) catch empty' <<< "$row")" "malformed"; log "a row that could not be parsed: skipped"; skipped=$(( skipped + 1 )); continue; }
    [[ $rseq =~ ^[1-9][0-9]{0,11}$ && $rpath =~ $SUB_RE ]] || { requeue_note "$rseq" "malformed"; log "a row with no usable seq or path: skipped"; skipped=$(( skipped + 1 )); continue; }
    [[ $rcs != - ]] || { log "receipt $rseq ($rpath): no readable receipt record: skipped, requeued"; requeue_note "$rseq" "receipt_unreadable"; skipped=$(( skipped + 1 )); continue; }
    jq -j '.content | strings' <<< "$row" > "$cf" || { log "receipt $rseq: its bytes could not be read: skipped"; requeue_note "$rseq" "content_unreadable"; skipped=$(( skipped + 1 )); continue; }
    b=$("${G[@]}" hash-object -w -- "$cf") || b=""; s=$(sha256sum < "$cf" | cut -c1-64)
    why=""
    [[ $ctype == string ]] || why+="no content; "
    # Same binding as lib/hzreceipt.ts: an independent hz1 counter is bound by this persisted claim's batch.
    if ! jq -e '(.receipt.record | fromjson) as $r | .acceptance as $a |
        $a.seq == .seq and ($a.hzSeq == null or $a.hzSeq == $r.seq) and
        ($a.hzKeyId == null or ($a.hzKeyId == $r.key_id and $a.hzKeyId == .receipt.key_id)) and
        (($r.seq == .seq) or
         (($r.seq | type == "number" and . == floor and abs <= 9007199254740991) and
          ($a.claim | type == "string" and test("^[A-Za-z0-9_]{8,64}$")) and
          ($r.client_batch_id | type == "string" and startswith($a.claim + "-") and
            (ltrimstr($a.claim + "-") | test("^(r[0-9]{1,6}-)?p[0-9]{1,6}$")))))' <<< "$row" >/dev/null 2>&1; then
      why+="receipt identity / claim binding differs; "
    fi
    [[ $rcp == "$rpath" ]] || why+="receipt path differs; "
    [[ $rcv == accepted ]] || why+="receipt verdict '$rcv'; "
    [[ $rcsha == "$s" ]] || why+="sha256 $s, receipt $rcsha; "
    [[ $rcblob == "$b" ]] || why+="git blob $b, receipt $rcblob; "
    [[ $rsha == "$s" ]] || why+="the row's sha256 differs; "
    [[ $rblob == "$b" ]] || why+="the row's git blob differs; "
    # (the commit the Land-audit line names, the receipt's snapshot_commit // env_commit: 40 hex, or no landing; an
    # empty one would write a commitless line that the land audit cannot place)
    [[ $renv =~ ^[0-9a-f]{40}$ ]] || why+="no snapshot_commit / env_commit of 40 hex in the receipt (nor the row's envCommit); "
    if [[ -z $why ]] && ! sig_ok "$(jq -c '.receipt' <<< "$row")"; then why+="signature not verified under a pinned key; "; fi
    if [[ -n $why ]]; then log "receipt $rseq ($rpath): MISMATCH, never mirrored, requeued: ${why%; }"; requeue_note "$rseq" "receipt_mismatch"; skipped=$(( skipped + 1 )); continue; fi
    SEQ+=("$rseq"); PATHS+=("$rpath"); BLOB+=("$b"); SHA+=("$s"); ENV+=("$renv"); SENV+=("$rsenv"); PREREQS+=("$rpre"); ACC+=("$racc")
  done 3< "$BC/mirror.fields" 4< "$BC/mirror.rows"
  rm -f "$cf"
  log "${#SEQ[@]} of $GOT pending files match their receipts ($skipped skipped)"
  report_requeued || return $?
  (( ${#SEQ[@]} )) || return 0
  mirror
}

# Durable landing recovery: only the job identity, a single-parent mirror subject and an exact trailer/blob
# constitute evidence. A bare identical file is a duplicate, never a landing report. This is deliberately separate
# from the basis ancestry machinery: recovery runs first, even when later main changes invalidated that basis.
mirror_history() {
  local c parent
  # Read metadata separately from bodies: a contributor-controlled message must not forge a log-record header.
  GIT_NO_LAZY_FETCH=1 "${G[@]}" log --first-parent --format='%H%x09%P%x09%an%x09%ae%x09%cn%x09%ce%x09%s' \
    -E --grep='^Mirrored: [0-9]+ ' "$LIVE" -- |
    awk -F'\t' -v n="$BOT_NAME" -v e="$BOT_EMAIL" '
      NF==7 && length($2)==40 && $2 ~ /^[0-9a-f]+$/ && $3==n && $4==e && $5==n && $6==e &&
        $7 ~ /^\[site\] [0-9]+ files \(claim m[0-9]+\)$/ { print $1, $2 }' > "$BC/mirror.candidates" || return 1
  while read -r c parent; do
    GIT_NO_LAZY_FETCH=1 "${G[@]}" log -1 --format=%B "$c" |
      awk -v c="$c" -v parent="$parent" '/^Mirrored: [0-9]+ / && NF==4 { print $2,$3,$4,c,parent }' || return 1
  done < "$BC/mirror.candidates"
}

declare -A RECOVERED=() RECOVERY_UNKNOWN=()
recover_landings() {
  local seq path sha c parent i blob before shallow
  local -A wanted=() history=()
  RECOVERED=(); RECOVERY_UNKNOWN=()
  for (( i=0; i<${#SEQ[@]}; i++ )); do wanted[${SEQ[$i]}]=$i; done
  # Incomplete/unreadable history is never evidence of absence, and must not cause a requeue.
  mirror_history > "$BC/mirror.history" || return 1
  GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-list --first-parent "$LIVE" > "$BC/mirror.first-parents" || return 1
  while read -r c; do history[$c]=1; done < "$BC/mirror.first-parents"
  shallow=$("${G[@]}" rev-parse --path-format=absolute --git-path shallow) || return 1
  while read -r seq path sha c parent; do
    [[ -n ${wanted[$seq]+x} ]] || continue; i=${wanted[$seq]}
    [[ -z ${RECOVERED[$i]:-} && $path == "${PATHS[$i]}" && $sha == "${SHA[$i]}" ]] || continue
    blob=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse -q --verify "$c:$path" 2>/dev/null) || continue
    [[ $blob == "${BLOB[$i]}" ]] || continue
    # A trailer on a commit that did not change the file cannot credit a second copy.
    before=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree "$parent" -- "$path" 2>/dev/null) || { RECOVERY_UNKNOWN[$i]=1; continue; }
    [[ $before != *" $blob"$'\t'* ]] || continue
    RECOVERED[$i]=$c
  done < "$BC/mirror.history"
  if [[ -s $shallow ]]; then
    for (( i=0; i<${#SEQ[@]}; i++ )); do
      [[ -n ${RECOVERED[$i]:-} || -n ${history[${SENV[$i]:-missing}]:-} ]] || RECOVERY_UNKNOWN[$i]=1
    done
  fi
}

# the files whose indexes are in ADD on main as LIVE: a commit (C), or none when every file is there already. No blob
# of main's is read (none is in the blob-less clone: reading one fetched it from GitHub, one at a time, ~156k of them):
# the index from main's trees, main's blob ids from it, write-tree --missing-ok, every step with GIT_NO_LAZY_FETCH=1.
plan_on_live() {
  local i idx onmain r
  local -A bypath=()
  ADD=(); ALREADY=(); CONFLICT=(); HELD=()
  idx="$BC/mirror.index"; rm -f "$idx"
  GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$LIVE" || { rm -f "$idx"; return 1; }
  # main's blob at each path, from the index (one pass over it; no blob read)
  # (the paths are SUB_RE's, never quoted by ls-files; a quoted path of main's is not one of them)
  printf '%s\n' "${PATHS[@]}" > "$BC/mirror.want"
  onmain=$(GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" ls-files -s -- proofs statements reductions |
    awk -F'\t' 'FNR == NR { W[$0] = 1; next } ($2 in W) { split($1, m, " "); print $2 "\t" m[2] }' "$BC/mirror.want" -) || { rm -f "$idx"; return 1; }
  declare -A MB=()
  while IFS=$'\t' read -r p b; do [[ -n $p ]] && MB[$p]=$b; done <<< "$onmain"
  recover_landings || { rm -f "$idx"; return 1; }
  for i in "${!RECOVERED[@]}"; do ALREADY+=("$i"); done
  basis_on_live || { rm -f "$idx"; return 1; }
  recheck_on_live || { rm -f "$idx"; return 1; }
  declare -A HD=(); for i in "${HELD[@]}"; do HD[$i]=1; done
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -z ${RECOVERED[$i]:-} && -z ${HD[$i]:-} ]] || continue
    r=$(skip_reason "${SEQ[$i]}" "${BLOB[$i]}")
    if [[ -n $r ]]; then HELD+=("$i"); continue; fi
    if [[ -n ${RECOVERY_UNKNOWN[$i]:-} && -n ${MB[${PATHS[$i]}]:-} ]]; then
      HELD+=("$i"); log "receipt ${SEQ[$i]}: landing history incomplete: left pending"; continue
    fi
    if [[ -n ${bypath[${PATHS[$i]}]+x} ]]; then
      skip_note "${SEQ[$i]}" "${BLOB[$i]}" "pending_conflict"; HELD+=("$i"); continue
    fi
    bypath[${PATHS[$i]}]=$i
    if [[ -z ${MB[${PATHS[$i]}]:-} ]]; then ADD+=("$i")
    else CONFLICT+=("$i"); fi
  done
  basis_batch || { rm -f "$idx"; return 1; }
  C=""
  if (( ${#ADD[@]} )); then
    for i in "${ADD[@]}"; do printf '100644 %s\t%s\n' "${BLOB[$i]}" "${PATHS[$i]}"; done |
      GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --index-info || { rm -f "$idx"; return 1; }
    local tree; tree=$(GIT_NO_LAZY_FETCH=1 GIT_INDEX_FILE=$idx "${G[@]}" write-tree --missing-ok) || { rm -f "$idx"; return 1; }
    # (the message from a file: 2000 files' lines are past the 128 KB a single argument may hold)
    message > "$BC/mirror.msg" || { rm -f "$idx"; return 1; }
    C=$(GIT_NO_LAZY_FETCH=1 GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
         "${G[@]}" commit-tree "$tree" -p "$LIVE" -F "$BC/mirror.msg") || { rm -f "$idx"; return 1; }
  fi
  rm -f "$idx"
}

# Reuse lint's callable gate and prooflen's shortest-proof rule at the exact LIVE
# that commit-tree will use. Recovered landings are already final. Any unreadable
# rule/data/tree holds the affected rows; a definitive hit requeues its identity.
recheck_on_live() {
  local i reason rc=0
  local -A held=()
  local -a candidates=()
  for i in "${HELD[@]}" "${ALREADY[@]}"; do held[$i]=1; done
  for (( i=0; i<${#SEQ[@]}; i++ )); do
    [[ -z ${held[$i]:-} ]] || continue
    candidates+=("$i")
  done
  (( ${#candidates[@]} )) || return 0
  for i in "${candidates[@]}"; do printf '%s\t%s\t%s\n' "$i" "${PATHS[$i]}" "${BLOB[$i]}"; done |
    jq -Rn '[inputs | split("\t") | {index: (.[0] | tonumber), path: .[1], blob: .[2]}]' > "$BC/mirror.recheck-input.json" || return 1
  timeout -k 5 180 python3 -I "$ROOT/tools/landing_recheck.py" "$WS" "$LIVE" "$BC/mirror.recheck-input.json" \
    > "$BC/mirror.recheck.json" 2> "$BC/mirror.recheck.err" || rc=$?
  if (( rc )) || ! jq -e --slurpfile input "$BC/mirror.recheck-input.json" '
      type == "array" and (map(.index) == ($input[0] | map(.index))) and
      all(.[]; .reason == null or (.reason | type == "string" and startswith("already_proved:") and length <= 240))' \
      "$BC/mirror.recheck.json" >/dev/null; then
    HELD+=("${candidates[@]}")
    log "already-proved recheck unavailable on ${LIVE:0:12}: left pending ($(head -c 240 "$BC/mirror.recheck.err"))"
    return 0
  fi
  while IFS=$'\t' read -r i reason; do
    HELD+=("$i")
    if [[ -n ${RECOVERY_UNKNOWN[$i]:-} ]]; then
      log "receipt ${SEQ[$i]}: already proved but landing history incomplete: left pending"; continue
    fi
    skip_note "${SEQ[$i]}" "${BLOB[$i]}" "$reason"
    log "receipt ${SEQ[$i]} (${PATHS[$i]}): $reason: never mirrored, returning to the queue"
  done < <(jq -r '.[] | select(.reason != null) | [.index, .reason] | @tsv' "$BC/mirror.recheck.json")
}
# The signed env_commit must be an ancestor of LIVE, with identical watched tree entries. No blobs are read.
# Proven ancestral watched tree changes enter mirror.skip; every other doubt stays retryable.
# Not checked here: main's review flags (flagged_on needs a blob of main's); see the go-live preconditions.
declare -F catalogue_files > /dev/null || catalogue_files() {
  local id=${1##*/}; id=${id%.lean}
  while [[ $id =~ ^(.+)\.R[0-9]+(\.H[0-9]+)?$ ]]; do id=${BASH_REMATCH[1]}; done
  [[ -n $id ]] || return 1
  printf 'content/proposals/%s.json\ncontent/physics/problems/%s.json\n' "$id" "$id"
}
BASIS_RULES=(tools/lint.py tools/landing_recheck.py tools/prooflen.py data/problem_twins.json data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz
  data/placeholders.json tools/check.sh tools/oma_guard.lean tools/oma_audit.lean tools/oma_stage.lean
  tools/step-disproofs-enabled tools/proof_checkout.py)
# Recovery never interprets absence/non-ancestry as a definitive negative. Only an ancestral watched tree diff
# enters the job's basis skip list; holds never expire.
BASIS_MAX_COMMITS=$(num "${ACCEPT_MIRROR_HISTORY_COMMITS:-}" 32000 1 1000000)
BASIS_ENV_S=$(num "${ACCEPT_MIRROR_ENV_S:-}" 60 1 3600)
# Shared graph allowance, its kill grace, and one full env attempt; never shrink the old minimum.
BASIS_NETWORK_S=$((90 + 5 + BASIS_ENV_S))
(( BASIS_NETWORK_S >= 120 )) || BASIS_NETWORK_S=120
declare -A BASIS_CHECK=() BASIS_TREE=() BASIS_WATCHED=() BASIS_WATCH_ERROR=() BASIS_REASON=()
declare -A BASIS_MODULES=() BASIS_HELD_AT=()
# Scheduling only: $BC lasts for this job, never restored/saved across jobs. No row is skipped by this set.
declare -A BASIS_FAILED=()
if [[ -f $BC/mirror.basis-failed ]]; then
  while IFS= read -r e; do
    [[ ! $e =~ ^[0-9a-f]{40}$ ]] || BASIS_FAILED[$e]=1
  done < "$BC/mirror.basis-failed"
fi
# This is written only after a confirmed push, before its site report (which may fail).
# Like mirror.cursor it survives invocations within the serial job, never a history rewrite.
BASIS_KNOWN=""
if [[ -e $BC/mirror.last-main ]]; then
  BASIS_KNOWN=$(head -c 80 "$BC/mirror.last-main" 2>/dev/null) || BASIS_KNOWN=invalid
  [[ $BASIS_KNOWN =~ ^[0-9a-f]{40}$ ]] || BASIS_KNOWN=invalid
fi
BASIS_ANCHOR_LIVE=""; BASIS_GRAPH_REASON=""
declare -A BASIS_ANCESTOR=() BASIS_HISTORY_ERROR=()
BASIS_CHAIN_REPO=""; BASIS_CHAIN_LIVE=""; BASIS_BOUNDARY=""
basis_clear_failure() {
  [[ -n ${BASIS_FAILED[$1]:-} ]] || return 0
  local e
  { for e in "${!BASIS_FAILED[@]}"; do [[ $e == "$1" ]] || printf '%s\n' "$e"; done; } > "$BC/mirror.basis-failed.tmp" &&
    mv "$BC/mirror.basis-failed.tmp" "$BC/mirror.basis-failed" || return 1
  unset 'BASIS_FAILED[$1]'
}
basis_hold() {
  BASIS_HELD_AT[${SEQ[$1]}:${BLOB[$1]}]=${ACC[$1]:-}
}
basis_summary() {
  local now at age count=0 oldest=0
  now=$(date +%s)
  for at in "${BASIS_HELD_AT[@]}"; do
    # Unknown/invalid acceptance dates cannot establish a hold's age.
    [[ $at =~ ^[0-9]{1,12}$ ]] || continue
    (( 10#$at >= 946684800 && 10#$at <= now )) || continue
    age=$((now - 10#$at))
    (( age <= 86400 )) || count=$((count + 1))
    (( age <= oldest )) || oldest=$age
  done
  log "held_over_24h=$count oldest_held_h=$((oldest / 3600))"
}
BASIS_LEFT=$BASIS_NETWORK_S; BASIS_BUDGET_LIVE=""; BASIS_ATTEMPT=""
unset GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_OBJECT_DIRECTORY
BASIS_INIT_REPO=""; BASIS_REPO=""; BASIS_LIVE=""; BASIS_WINDOW=86400; BASIS_GRAPH_BLOCKED=0
basis_cleanup() {
  [[ -z $BASIS_INIT_REPO ]] || rm -rf -- "$BASIS_INIT_REPO"
  [[ -z $BASIS_REPO ]] || rm -rf -- "$BASIS_REPO"
}
trap 'basis_summary; basis_cleanup' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
basis_cap() {  # requested seconds -> BASIS_CAP; keep a minute for the final site check/push
  BASIS_CAP=$1
  (( BASIS_CAP <= BASIS_LEFT )) || BASIS_CAP=$BASIS_LEFT
  local left
  if (( ${BASIS_GRAPH_DEADLINE:-0} > 0 )); then
    left=$(( BASIS_GRAPH_DEADLINE - $(date +%s) ))
    (( BASIS_CAP <= left )) || BASIS_CAP=$left
  fi
  if (( deadline > 0 )); then
    left=$(( deadline - $(date +%s) - 65 ))
    (( BASIS_CAP <= left )) || BASIS_CAP=$left
  fi
  (( BASIS_CAP >= 0 )) || BASIS_CAP=0
}
basis_charge() {
  BASIS_LEFT=$(( BASIS_LEFT - ($(date +%s) - $1) ))
  (( BASIS_LEFT > 0 )) || BASIS_LEFT=0
}
basis_tree() {
  if [[ -z ${BASIS_TREE[$1]:-} ]]; then
    GIT_NO_LAZY_FETCH=1 "${G[@]}" cat-file -e "$1^{tree}" 2>/dev/null || return 1
  fi
  basis_clear_failure "$1" || return 1
  BASIS_TREE[$1]=1
}
# Dates only select a fetch window. Only actual fetched parent paths prove ancestry;
# a stopped first-parent walk is continued from its shallow boundary, irrespective of dates.
basis_scan() {  # repo; sets BASIS_ANCHOR_LIVE, BASIS_ANCESTOR, BASIS_COMPLETE
  local repo=$1 e tail commit t0 rc failed=0
  BASIS_COMPLETE=0; BASIS_BOUNDARY=""; BASIS_CHAIN_REPO=""; BASIS_CHAIN_LIVE=""
  # Identity requires no subprocess or budget, and a saved landing cannot veto it.
  for e in "${!OLDEST[@]}"; do [[ $e != "$LIVE" ]] || BASIS_ANCESTOR[$e:$LIVE]=1; done
  basis_cap 10; (( BASIS_CAP > 0 )) || return 2
  t0=$(date +%s); rc=0
  GIT_NO_LAZY_FETCH=1 timeout -k 5 "$BASIS_CAP" git -C "$repo" rev-list --first-parent "$LIVE" > "$BC/mirror.chain" 2>/dev/null || rc=$?
  basis_charge "$t0"; (( rc == 0 )) || return 2
  BASIS_CHAIN_REPO=$repo; BASIS_CHAIN_LIVE=$LIVE
  if [[ -z $BASIS_KNOWN ]] || grep -qxF "$BASIS_KNOWN" "$BC/mirror.chain"; then BASIS_ANCHOR_LIVE=$LIVE; fi
  # A raw commit's parent list distinguishes the real root from a shallow boundary.
  tail=$(tail -1 "$BC/mirror.chain")
  commit=$(GIT_NO_LAZY_FETCH=1 git -C "$repo" cat-file commit "$tail" 2>/dev/null) || return 2
  if ! grep -q '^parent ' <<< "${commit%%$'\n\n'*}"; then BASIS_COMPLETE=1
  else BASIS_BOUNDARY=$tail; fi
  for e in "${!OLDEST[@]}"; do
    [[ -z ${BASIS_HISTORY_ERROR[$e:$LIVE]:-} ]] || { failed=2; continue; }
    [[ -z ${BASIS_ANCESTOR[$e:$LIVE]:-} ]] || continue
    # Even a first-parent match must pass the ancestry command: an error must not
    # become a positive result and authorize a permanent watched-content skip.
    # Recompute the budget/deadline for EVERY subprocess, including merge parents.
    basis_cap 10; (( BASIS_CAP > 0 )) || return 2
    t0=$(date +%s); rc=0
    GIT_NO_LAZY_FETCH=1 timeout -k 5 "$BASIS_CAP" git -C "$repo" merge-base --is-ancestor "$e" "$LIVE" 2>/dev/null || rc=$?
    basis_charge "$t0"
    if (( rc == 0 )); then BASIS_ANCESTOR[$e:$LIVE]=1
    elif (( rc > 1 )); then
      # Missing env objects are expected before history recovery; all other
      # errors hold this env for the round, even if a later scan could succeed.
      if (( rc == 128 )) && ! GIT_NO_LAZY_FETCH=1 git -C "$repo" cat-file -e "$e^{commit}" 2>/dev/null; then continue; fi
      BASIS_HISTORY_ERROR[$e:$LIVE]=1; failed=2
    fi
  done
  return "$failed"
}
basis_graph_hint() {
  printf '%s %s\n' "$LIVE" "$BASIS_WINDOW" > "$BC/mirror.graph-window.tmp" &&
    mv -f "$BC/mirror.graph-window.tmp" "$BC/mirror.graph-window"
}
basis_graph_discard() {
  [[ -z $BASIS_REPO ]] || rm -rf -- "$BASIS_REPO"
  BASIS_REPO=""
}
basis_graph_check() {  # after EVERY fetch, successful or not; never scan an oversized graph
  local count t0
  t0=$(date +%s)
  count=$(GIT_NO_LAZY_FETCH=1 timeout -k 5 10 git -C "$BASIS_REPO" rev-list --count --all 2>/dev/null) || count=invalid
  basis_charge "$t0"
  if [[ ! $count =~ ^[0-9]+$ ]] || (( count > BASIS_MAX_COMMITS )); then
    BASIS_GRAPH_REASON=commit_limit; BASIS_GRAPH_BLOCKED=1
    log "ancestry graph commits=$count cap=$BASIS_MAX_COMMITS: deleting graph, holding rows (commit_limit)"
    basis_graph_discard; return 2
  fi
  if [[ $(git -C "$BASIS_REPO" rev-parse --is-shallow-repository 2>/dev/null) != true ]]; then
    BASIS_GRAPH_REASON=graph_not_shallow
    log "ancestry graph is not shallow: deleting graph, holding unresolved rows"
    basis_graph_discard; return 2
  fi
}
basis_graph() {
  [[ $BASIS_ATTEMPT != "$LIVE" ]] || return 2
  BASIS_ATTEMPT=$LIVE
  local t0 start url rc anchor stamp since hint_live hint_window e need graph_left previous_boundary="" continuation="" BASIS_GRAPH_DEADLINE=0
  basis_cap 90; (( BASIS_CAP > 0 )) || { BASIS_GRAPH_REASON=budget; log "ancestry graph budget reached: holding unresolved rows"; return 2; }
  start=$(date +%s)
  BASIS_GRAPH_DEADLINE=$((start + 90))
  if [[ $BASIS_LIVE != "$LIVE" ]]; then
    # Keep a graph when the workspace proves its old tip is on this LIVE's
    # first-parent chain (e.g. our own next push). A jump/rewrite gets a fresh
    # graph. In either case, a large window must never latch onto a later LIVE.
    if [[ -z $BASIS_LIVE || $BASIS_CHAIN_REPO != "$WS" || $BASIS_CHAIN_LIVE != "$LIVE" ]] ||
       ! grep -qxF "$BASIS_LIVE" "$BC/mirror.chain"; then basis_graph_discard; fi
    BASIS_LIVE=$LIVE; BASIS_WINDOW=86400
    if [[ -f $BC/mirror.graph-window ]] && read -r hint_live hint_window < "$BC/mirror.graph-window" &&
       [[ $hint_live == "$LIVE" && $hint_window =~ ^[0-9]{1,12}$ ]] &&
       (( hint_window >= 86400 && hint_window <= 4294967296 )); then BASIS_WINDOW=$hint_window; fi
  fi
  # Prefer the saved landing's committer date, then locally available signed envs.
  # Never fetch an isolated env into this graph; its presence would not prove a path.
  anchor=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" show -s --format=%ct "$LIVE" 2>/dev/null) || return 2
  [[ $anchor =~ ^[0-9]{1,12}$ ]] || return 2
  for e in "$BASIS_KNOWN" "${!OLDEST[@]}"; do
    [[ $e =~ ^[0-9a-f]{40}$ ]] || continue
    stamp=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" show -s --format=%ct "$e" 2>/dev/null) || continue
    if [[ $stamp =~ ^[0-9]{1,12}$ ]] && (( stamp < anchor )); then anchor=$stamp; fi
  done
  if [[ -z $BASIS_REPO ]]; then
    url=$("${G[@]}" remote get-url origin) || return 2
    BASIS_INIT_REPO=$(mktemp -d "$BC/mirror-ancestry.XXXXXX") || return 2
    # No alternates/shared object directory, even if the caller exported one.
    if ! { git init -q --bare --template= "$BASIS_INIT_REPO" && git -C "$BASIS_INIT_REPO" remote add origin "$url"; }; then
      rm -rf -- "$BASIS_INIT_REPO"; BASIS_INIT_REPO=""; return 2
    fi
    BASIS_REPO=$BASIS_INIT_REPO; BASIS_INIT_REPO=""
  fi
  basis_charge "$start"
  while :; do
    graph_left=$((90 - ($(date +%s) - start)))
    basis_cap "$graph_left"
    (( BASIS_CAP > 0 )) || { BASIS_GRAPH_REASON=budget; log "ancestry graph budget reached: holding unresolved rows"; return 2; }
    since=$((anchor - BASIS_WINDOW)); (( since > 0 )) || since=1
    basis_graph_hint || return 2
    t0=$(date +%s); rc=0
    # --depth is NOT a commit bound: merged PRs can bring the whole DAG within
    # a few hundred parent hops. A date window excludes their old fork histories;
    # the count guard below rejects bursts/dense history before using any of it.
    if [[ -n $continuation ]]; then
      # Target just the stopped main spine, NOT LIVE/all shallow PR tips. A small
      # one-generation step crosses old committer dates without opening a years-wide
      # date window (and the old fork histories of every merged PR). Scan after each
      # generation: a larger step can overshoot a nearby env and reach the root,
      # making the graph fail the shallow guard before that env can be proved.
      GIT_NO_LAZY_FETCH=1 timeout -k 5 "$BASIS_CAP" git -C "$BASIS_REPO" fetch -q --no-tags --no-write-fetch-head \
        --filter=tree:0 --deepen=1 origin "$continuation" 2>/dev/null || rc=$?
    else
      GIT_NO_LAZY_FETCH=1 timeout -k 5 "$BASIS_CAP" git -C "$BASIS_REPO" fetch -q --no-tags --no-write-fetch-head \
        --filter=tree:0 --shallow-since="@$since" origin "+$LIVE:refs/heads/main" 2>/dev/null || rc=$?
    fi
    basis_charge "$t0"
    # This serial job owns the graph; timeout has reaped its only writer.
    rm -f -- "$BASIS_REPO/shallow.lock" "$BASIS_REPO/refs/heads/main.lock"
    basis_graph_check || return 2
    if (( rc )); then
      # Keep a valid earlier shallow graph and retry this window next pass. The
      # hint survives EXIT cleanup, so restarting the script does not reset progress.
      BASIS_GRAPH_REASON=graph_unavailable
      if (( rc == 124 || rc == 137 )); then log "ancestry graph fetch budget reached: holding unresolved rows"; fi
      return 2
    fi
    basis_scan "$BASIS_REPO" || { BASIS_GRAPH_REASON=history_error; return 2; }
    need=0
    for e in "${!OLDEST[@]}"; do [[ -n ${BASIS_ANCESTOR[$e:$LIVE]:-} ]] || need=1; done
    (( need )) || return 0
    if (( BASIS_COMPLETE )); then BASIS_GRAPH_REASON=env_not_ancestor; return 2; fi
    # A wider date window that stops at the same commit made no progress. Keep
    # walking from that boundary in bounded steps, even if its parent is years
    # older than the known landing. Stay in this mode until proved/capped/timed out.
    if [[ -n $continuation || $BASIS_BOUNDARY == "$previous_boundary" ]] || (( since == 1 )); then
      continuation=$BASIS_BOUNDARY
    else BASIS_WINDOW=$((BASIS_WINDOW * 2)); fi
    previous_boundary=$BASIS_BOUNDARY
    basis_graph_hint || return 2
  done
}
basis_recover() {
  local e=$1 t0 rc=0 lock
  basis_tree "$e" && return 0
  basis_cap "$BASIS_ENV_S"; (( BASIS_CAP > 0 )) || return 2
  t0=$(date +%s)
  # This workspace is owned by this serial mirror. timeout has reaped the fetch before lock recovery.
  lock=$("${G[@]}" rev-parse --git-path shallow.lock) || return 2
  [[ $lock == /* ]] || lock=$WS/$lock
  GIT_NO_LAZY_FETCH=1 timeout -k 5 "$BASIS_CAP" "${G[@]}" -c fetch.negotiationAlgorithm=noop \
    fetch -q --no-tags --depth=1 --filter=blob:none --no-write-fetch-head origin "$e" 2>/dev/null || rc=$?
  basis_charge "$t0"
  if (( rc == 0 )) && basis_tree "$e"; then return 0; fi
  rm -f -- "$lock"
  # A timeout on a shortened budget/deadline is no evidence of an unhealthy env.
  # Full timeouts and non-timeout failures move it behind untried envs.
  if (( BASIS_CAP >= BASIS_ENV_S || (rc != 124 && rc != 137) )) && [[ -z ${BASIS_FAILED[$e]:-} ]]; then
    BASIS_FAILED[$e]=1
    printf '%s\n' "$e" >> "$BC/mirror.basis-failed"
  fi
  return 2
}
basis_module() {
  local name=${1#*/} prefix LC_ALL=C
  BASIS_MODULE=""
  # check.sh copy_library only copies top-level .lean files.
  [[ $name != */* ]] || return 0
  case $1 in
    statements/*.lean) prefix=OMAStatements.S_ ;;
    reductions/*.lean) prefix=OMAReductions.R_ ;;
    *) return 0 ;;
  esac
  if [[ -n ${BASIS_MODULES[$1]+x} ]]; then BASIS_MODULE=${BASIS_MODULES[$1]}; return 0; fi
  name=${name%.lean}
  # Exact per-character normalization from tools/check.sh:107. Printable ASCII has a Bash fast path;
  # Python handles Unicode characters (an em dash is ONE underscore even under LC_ALL=C).
  if [[ $name == *[![:print:]]* ]]; then
    name=$(python3 -I -c 'import re, sys; print(re.sub(r"[^A-Za-z0-9]", "_", sys.argv[1]))' "$name") || return 1
  else name=${name//[^A-Za-z0-9]/_}; fi
  BASIS_MODULE=$prefix$name; BASIS_MODULES[$1]=$BASIS_MODULE
}
basis_on_live() {
  local i e why f chg pre p depth rc label key at tier order now reason changed env_reserve need
  local -a watched=()
  local -A finalized=()
  for i in "${ALREADY[@]}"; do finalized[$i]=1; done
  local -A OLDEST=() CHANGED=() CHANGED_MODULE=() DIFF_ERROR=()
  if [[ $BASIS_BUDGET_LIVE != "$LIVE" ]]; then
    BASIS_LEFT=$BASIS_NETWORK_S; BASIS_BUDGET_LIVE=$LIVE; BASIS_ATTEMPT=""; BASIS_GRAPH_BLOCKED=0; BASIS_HISTORY_ERROR=()
  fi
  now=$(date +%s)
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -z ${finalized[$i]:-} ]] || continue
    [[ ${PREREQS[$i]:-} != '!invalid' ]] || continue
    e=${SENV[$i]:-}; [[ $e =~ ^[0-9a-f]{40}$ ]] || continue
    at=${ACC[$i]:-}
    if [[ ! $at =~ ^[0-9]{1,12}$ ]] || (( 10#$at < 946684800 || 10#$at > now + 86400 )); then
      at=$now
    else at=$(( 10#$at )); fi
    if [[ -z ${OLDEST[$e]+x} ]] || (( at < OLDEST[$e] )); then OLDEST[$e]=$at; fi
  done
  order=$(for e in "${!OLDEST[@]}"; do
    tier=0; [[ -z ${BASIS_FAILED[$e]:-} ]] || tier=1
    printf '%s %s %s\n' "$tier" "${OLDEST[$e]}" "$e"
  done | sort -k1,1n -k2,2n -k3,3) || return 1
  if (( ${#OLDEST[@]} )); then
    BASIS_GRAPH_REASON=history_inconclusive
    basis_scan "$WS" || :
    need=0
    for e in "${!OLDEST[@]}"; do [[ -n ${BASIS_ANCESTOR[$e:$LIVE]:-} ]] || need=1; done
    if (( need )); then
      log "${#OLDEST[@]} env_commit(s): checking the shared first-parent commit-only history"
      env_reserve=0; (( BASIS_LEFT < BASIS_ENV_S )) || env_reserve=$BASIS_ENV_S
      basis_graph || :
      # Graph setup/timeout cleanup must not consume the reserved full tree attempt.
      # The deadline still caps every attempt, including this reserved allowance.
      (( BASIS_LEFT >= env_reserve )) || BASIS_LEFT=$env_reserve
    fi
    if [[ -n $BASIS_KNOWN && $BASIS_ANCHOR_LIVE != "$LIVE" ]]; then
      log "known commit $BASIS_KNOWN not reached on LIVE ${LIVE:0:12} first-parent chain ($BASIS_GRAPH_REASON): holding unresolved rows; proven envs are their own anchors"
    fi
  fi
  while read -r tier at e; do
    [[ -n $e ]] || continue
    key=$e:$LIVE
    BASIS_CHECK[$key]=2; BASIS_REASON[$e]=$BASIS_GRAPH_REASON
    if [[ -n ${BASIS_HISTORY_ERROR[$key]:-} ]]; then BASIS_REASON[$e]=history_error; continue; fi
    (( ! BASIS_GRAPH_BLOCKED )) && [[ -n ${BASIS_ANCESTOR[$key]:-} ]] || continue
    if ! basis_tree "$e"; then
      basis_cap "$BASIS_ENV_S"
      if (( BASIS_CAP == 0 )); then BASIS_REASON[$e]=budget; continue; fi
      if ! basis_recover "$e"; then BASIS_REASON[$e]=tree_unavailable; continue; fi
    fi
    BASIS_CHECK[$key]=0
  done <<< "$order"
  # One diff per proven ancestral env/LIVE. Against a stale or unrelated LIVE, a difference
  # cannot establish that main changed after the check; leave those rows inconclusive.
  for e in "${!OLDEST[@]}"; do
    [[ ${BASIS_CHECK[$e:$LIVE]:-2} == 0 ]] || continue
    if GIT_NO_LAZY_FETCH=1 "${G[@]}" diff-tree -r --no-renames --no-commit-id --name-only -z "$e" "$LIVE" -- \
        content/proposals content/physics/problems statements reductions "${BASIS_RULES[@]}" tools/large_proofs.txt > "$BC/mirror.basis-diff" 2>/dev/null; then
      while IFS= read -r -d '' p; do
        [[ -n $p ]] || continue
        while :; do
          CHANGED[$e:$p]=1
          basis_module "$p" || { DIFF_ERROR[$e]=1; break; }
          [[ -z $BASIS_MODULE ]] || CHANGED_MODULE[$e:$BASIS_MODULE]=$p
          [[ $p == */* ]] || break
          p=${p%/*}
        done
      done < "$BC/mirror.basis-diff"
    else DIFF_ERROR[$e]=1; fi
  done
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -z ${finalized[$i]:-} ]] || continue
    e=${SENV[$i]:-}; why=""; changed=0
    if [[ ! $e =~ ^[0-9a-f]{40}$ ]]; then why="the receipt has no signed env_commit of 40 hex"
    elif [[ ${PREREQS[$i]:-} == '!invalid' ]]; then why="malformed signed prereqs: expected safe statement/reduction paths and 40-hex blobs"
    else
        key=${SEQ[$i]}:${BLOB[$i]}
        watched=()
        if [[ -n ${BASIS_WATCHED[$key]+x} ]]; then
          while IFS= read -r p; do [[ -z $p ]] || watched+=("$p"); done <<< "${BASIS_WATCHED[$key]}"
          why=${BASIS_WATCH_ERROR[$key]:-}
        else
          # Capture helper output without a per-row/per-hop subshell. Helpers still fail closed.
          catalogue_files "${PATHS[$i]}" > "$BC/mirror.watch" 2>/dev/null || why="catalogue_files failed: the basis could not be read"
          f=$(< "$BC/mirror.watch")
          if [[ -z $why ]]; then
            [[ $f =~ [^[:space:]] ]] || why="catalogue_files failed (empty output): the basis could not be read"
          fi
          watched=()
          while IFS= read -r p; do [[ -n $p ]] && watched+=("$p"); done <<< "$f"
          p=${PATHS[$i]}; depth=0
          while [[ -z $why ]]; do
            rc=0; prerequisite_of "$p" > "$BC/mirror.watch" 2>/dev/null || rc=$?
            pre=$(< "$BC/mirror.watch")
            if (( rc )); then
              if (( rc != 1 )) || [[ $p != statements/* ]]; then why="prerequisite_of failed for $p: the basis could not be read"; fi
              break
            fi
            [[ -n $pre && $pre != "$p" ]] || { why="prerequisite_of failed for $p (empty or self-loop): the basis could not be read"; break; }
            (( depth < 32 )) || { why="the prerequisite chain exceeds 32 hops: the basis could not be read"; break; }
            watched+=("$pre"); p=$pre; depth=$(( depth + 1 ))
          done
          # The signed paths are already validated before signature verification.
          for pre in ${PREREQS[$i]:-}; do watched+=("$pre"); done
          watched+=("${BASIS_RULES[@]}")
          [[ ${PATHS[$i]} != proofs/* ]] || watched+=(tools/large_proofs.txt)
          printf -v f '%s\n' "${watched[@]}"
          BASIS_WATCHED[$key]=$f; BASIS_WATCH_ERROR[$key]=$why
        fi
        chg=""
        if [[ -z $why && -n ${DIFF_ERROR[$e]:-} ]]; then why="diff-tree failed: the basis could not be read"; fi
        for p in "${watched[@]}"; do
          [[ -z $why ]] || break
          if [[ -n ${CHANGED[$e:$p]:-} ]]; then chg+="$p "
          else
            basis_module "$p" || { why="module normalization failed: the basis could not be read"; break; }
            if [[ -n $BASIS_MODULE && -n ${CHANGED_MODULE[$e:$BASIS_MODULE]:-} ]]; then
              chg+="${CHANGED_MODULE[$e:$BASIS_MODULE]} "
            fi
          fi
        done
        if [[ -z $why && -n $chg && ${BASIS_CHECK[$e:$LIVE]:-2} == 0 ]]; then
          changed=1; why="changed on main since its check (env_commit ${e:0:12}): ${chg% }"
        elif [[ -z $why && ${BASIS_CHECK[$e:$LIVE]:-2} != 0 ]]; then
          reason=${BASIS_REASON[$e]:-history_inconclusive}
          why="env_commit ${e:0:12} ancestry inconclusive ($reason)"
        fi
    fi
    if [[ -z $why ]]; then
      unset 'BASIS_HELD_AT[${SEQ[$i]}:${BLOB[$i]}]'
      continue
    fi
    HELD+=("$i"); basis_hold "$i"
    if (( changed )) && [[ -n ${RECOVERY_UNKNOWN[$i]:-} ]]; then
      log "receipt ${SEQ[$i]}: basis changed but landing history incomplete: left pending"; continue
    fi
    if (( changed )); then
      label="basis changed"
      log "receipt ${SEQ[$i]} (${PATHS[$i]}): basis_changed, $why: never mirrored, returning to the queue, not retried in this job"
      skip_note "${SEQ[$i]}" "${BLOB[$i]}" "basis_changed"
    else
      label="basis unchecked"
      log "receipt ${SEQ[$i]} (${PATHS[$i]}): basis_unchecked, $why: never mirrored, left pending, retry on a later pass"
    fi
    echo "::warning title=Accept mirror held ($label)::receipt ${SEQ[$i]} (${PATHS[$i]}): $why (main ${LIVE:0:12})"
  done
}

# Hold dependents against ALL proposed additions at once, independent of row order.
# Removing held rows can only shrink the changes; rebuild both add/report lists before committing.
basis_batch() {
  local i p other key chg
  local -A added=() modules=() held=()
  local -a keep=()
  for i in "${ADD[@]}"; do
    p=${PATHS[$i]}; added[$p]=1
    basis_module "$p" || return 1
    [[ -z $BASIS_MODULE ]] || modules[$BASIS_MODULE]+="$p "
  done
  for i in "${ADD[@]}"; do
    key=${SEQ[$i]}:${BLOB[$i]}; chg=""
    while IFS= read -r p; do
      [[ -n $p ]] || continue
      if [[ $p != "${PATHS[$i]}" && -n ${added[$p]:-} ]]; then chg=$p; break; fi
      basis_module "$p" || return 1
      [[ -n $BASIS_MODULE ]] || continue
      for other in ${modules[$BASIS_MODULE]:-}; do
        [[ $other == "${PATHS[$i]}" ]] || { chg=$other; break; }
      done
      [[ -z $chg ]] || break
    done <<< "${BASIS_WATCHED[$key]}"
    [[ -n $chg ]] || continue
    held[$i]=1; HELD+=("$i"); basis_hold "$i"
    log "receipt ${SEQ[$i]} (${PATHS[$i]}): basis_batch_changed, pending batch addition $chg changes its watched basis: left pending, retry on a later pass"
    echo "::warning title=Accept mirror held (batch basis changed)::receipt ${SEQ[$i]} (${PATHS[$i]}): pending addition $chg"
  done
  for i in "${ADD[@]}"; do [[ -n ${held[$i]:-} ]] || keep+=("$i"); done
  ADD=("${keep[@]}"); keep=()
  for i in "${ALREADY[@]}"; do [[ -n ${held[$i]:-} ]] || keep+=("$i"); done
  ALREADY=("${keep[@]}")
}

message() {
  local i
  printf '[site] %d files (claim %s)\n\n' "${#ADD[@]}" "$MID"
  printf 'Mirror of checked files waiting to land. The site finalizes credit when this landing is reported.\n\n'
  for i in "${ADD[@]}"; do printf 'Mirrored: %s %s %s\n' "${SEQ[$i]}" "${PATHS[$i]}" "${SHA[$i]}"; done
  for i in "${ADD[@]}"; do [[ ${ENV[$i]} =~ ^[0-9a-f]{40}$ ]] || return 1; printf 'Land-audit: leanfast %s %s\n' "${PATHS[$i]}" "${ENV[$i]}"; done
}
# where main's other bytes at a conflicting path came from: the first-parent commit of main's that last set them (trees
# only, no blob read; within the clone's history). Sets ORIGIN_R, "<kind>\t<text>": pr (a merged pull request: the
# site's path barrier should have refused the accept, claude/shadow-accept-r2 live P1-2), site (another [site]
# landing), other. Every look of the run shares one budget, ORIGIN_LEFT (ACCEPT_MIRROR_ORIGIN_S, 120 s), each look at
# most 60 s and never past the run's deadline: once it is spent, the conflicts left are still noted (kind other), not
# looked up (a full queue of conflicts at 60 s each was hours, before any deadline check)
ORIGIN_LEFT=$(num "${ACCEPT_MIRROR_ORIGIN_S:-}" 120 0 3600); ORIGIN_SPENT_LOGGED=0
conflict_origin() {
  local o h subj n sh t t0 rc
  t=$ORIGIN_LEFT; (( t <= 60 )) || t=60
  if (( deadline > 0 && deadline - $(date +%s) < t )); then t=$(( deadline - $(date +%s) )); fi
  if (( t < 1 )); then
    (( ORIGIN_SPENT_LOGGED )) || log "the run's time for looking up where main's conflicting bytes came from is spent: the other conflicts are noted without it"
    ORIGIN_SPENT_LOGGED=1
    ORIGIN_R=$'other\tmain has other bytes at this path (where they came from not looked up: the run\'s time for that is spent)'; return 0
  fi
  sh=$("${G[@]}" rev-parse --path-format=absolute --git-path shallow 2>/dev/null) || sh=""
  t0=$(date +%s)
  o=$(GIT_NO_LAZY_FETCH=1 timeout -k 5 "$t" "${G[@]}" log -1 --first-parent --format='%H%x09%s' "$LIVE" -- "$1" 2>/dev/null); rc=$?
  ORIGIN_LEFT=$(( ORIGIN_LEFT - ($(date +%s) - t0) )); (( ORIGIN_LEFT > 0 )) || ORIGIN_LEFT=0
  if (( rc == 124 || rc == 137 )); then ORIGIN_R=$'other\tmain has other bytes at this path (where they came from not looked up in time)'; return 0; fi
  (( rc == 0 )) || o=""
  h=${o%%$'\t'*}; subj=${o#*$'\t'}
  # (no commit found, or the clone's shallow boundary: that commit only looks as if it set the path)
  if [[ ! $h =~ ^[0-9a-f]{40}$ ]] || { [[ -n $sh && -f $sh ]] && grep -qxF "$h" "$sh"; }; then
    ORIGIN_R=$'other\tmain has other bytes at this path, set before the clone\'s history'; return 0
  fi
  if [[ $subj =~ ^\[site\]\  ]]; then ORIGIN_R=$(printf 'site\tmain has other bytes at this path, landed by %s (%s)' "${h:0:12}" "${subj:0:80}"); return 0; fi
  if [[ $subj =~ \(#([0-9]{1,10})\)$ ]] || [[ $subj =~ ^\[batch\]\  ]]; then
    n=${BASH_REMATCH[1]:-}
    ORIGIN_R=$(printf 'pr\tmain has other bytes at this path from a merged pull request%s (%s): the site'"'"'s path barrier for merged pull requests (claude/shadow-accept-r2, live P1-2) should have refused this accept; needs the site'"'"'s decision' \
      "${n:+ #$n}" "${h:0:12}"); return 0
  fi
  ORIGIN_R=$(printf 'other\tmain has other bytes at this path, set by %s (%s)' "${h:0:12}" "${subj:0:80}")
}
# the mirror lag, accepted_at -> on main (now), of the files whose indexes follow: {min, median, max, n} in seconds (n:
# the files with an accepted_at); {} when none has one
lag_of() {
  local now i; now=$(date +%s)
  for i; do [[ ${ACC[$i]:-} =~ ^[0-9]{1,12}$ ]] && echo $(( now - 10#${ACC[$i]} )); done |
    jq -sc 'sort | if length == 0 then {} else {min: .[0], median: .[(length - 1) / 2 | floor], max: .[-1], n: length} end'
}
report_mirrored() {  # $1 commit, $2 already (true/false), then indexes
  local c=$1 al=$2 seqs lag rc=0; shift 2
  (( $# )) || return 0
  seqs=$(for i; do echo "${SEQ[$i]}"; done | jq -sc '.')
  identities $(jq -r '.[]' <<< "$seqs") > "$BC/mirror.identities.json" || { REPORT_FAILED=1; return 1; }
  lag=$(lag_of "$@"); [[ -n $lag ]] || lag='{}'
  if [[ $lag != '{}' ]]; then
    log "mirror lag (accepted_at -> on main), $(jq -r '"\(.n) files: min \(.min)s, median \(.median)s, max \(.max)s"' <<< "$lag")$( [[ $al == true ]] && echo ' (already on main)')"
  else log "mirror lag: no accepted_at in the rows"; fi
  jq -nc --slurpfile ids "$BC/mirror.identities.json" --argjson s "$seqs" --arg c "$c" --argjson a "$al" --argjson l "$lag" '{action: "mirrored", seqs: $s, acceptances: $ids[0], mirror_sha: $c, lagSeconds: $l} + (if $a then {already: true} else {} end)' > "$BC/mirror.report-pending.json.tmp" &&
    mv -f "$BC/mirror.report-pending.json.tmp" "$BC/mirror.report-pending.json" || { REPORT_FAILED=1; CURSOR=0; save_cursor; return 1; }
  queue_api "$(cat "$BC/mirror.report-pending.json")" > /dev/null || rc=$?
  if (( rc == 0 )); then
    rm -f "$BC/mirror.report-pending.json"
    log "reported mirrored: $# receipts in ${c:0:12}$( [[ $al == true ]] && echo ' (already on main)')"
  elif (( rc == 4 )); then
    log "the site refused the report of $# mirrored receipts (kill switch: $(killed)); their bytes are on main in ${c:0:12}: nothing more is pushed"; REPORT_FAILED=1; KILL_STOP=1
  else
    # Retry the saved landing before reading rows next pass; nothing more is pushed while reports fail.
    log "the report of $# mirrored receipts (${c:0:12}) failed: the next pass retries this exact landing report"
    echo "::warning title=Accept mirror report::the 'mirrored' report of $# receipts (${c:0:12}) failed; they are on main and are reported on the next pass"
    REPORT_FAILED=1; CURSOR=0; save_cursor
  fi
}

# the merger's turn, all of its waits (the yield before, and merger_push_ok after the site's check) under one cap:
# SITE_LAND_YIELD_CAP (600) s from the first such wait, or 90 waits; past it, pushed as outside any turn (150 s)
yield_capped() { (( waits >= 90 )) || (( yield_t0 > 0 && $(date +%s) - yield_t0 >= YCAP )); }
yield_wait() { (( yield_t0 )) || yield_t0=$(date +%s); waits=$(( waits + 1 )); }

mirror() {
  local try=0 w rc out yield_t0=0 waits=0 kind i r landing_sha planned=""
  local -a recovered_indexes=()
  MID="m$(date -u +%Y%m%d%H%M%S)$RANDOM"; PUSHED=""
  while :; do
    time_left 0 || { log "the run's deadline: not pushed, left pending"; MORE=0; DEFERRED=1; return 0; }
    fetch_main || { try=$(( try + 1 )); (( try < TRIES )) || { log "main could not be fetched: left pending"; return 1; }; sleep $(( 5 * try )); continue; }
    # a push of this round whose answer was lost, on main after all
    if [[ -n ${PUSHED:-} ]] && GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-list --first-parent "$LIVE" 2>/dev/null | grep -xF "$PUSHED" >/dev/null; then
      # Its parent was checked before the push. Later LIVE edits cannot undo that completed landing.
      log "the push of ${PUSHED:0:12} is on main (its answer was lost)"; landed "$PUSHED"; return 0
    fi
    # the switches on main as just fetched, before the plan, the conflicts' lookups and the reports (a lost push of
    # this round, above, is still found and reported first)
    rc=0; switches_ok || rc=$?; (( rc == 0 )) || return "$rc"
    # (the plan (main's ~156k-entry index read, the commit built) made once per commit of main: the waits below (the
    # merger's turn, the push gap) fetch again and reuse it while main has not moved; drop_done has taken out what was
    # reported or noted, so C and ADD still hold for LIVE)
    if [[ $planned != "$LIVE" ]]; then plan_on_live || die "cannot build the mirror commit"; planned=$LIVE; fi
    # (a mirror_conflict: an accepted path now has other bytes on main. Requeue it; the others
    # go on: one conflict never stops the fast path; not looked at again in this job (mirror.skip). Loud: a warning
    # annotation in the job's summary, with where main's bytes came from)
    if (( ${#CONFLICT[@]} )); then
      for i in "${CONFLICT[@]}"; do
        conflict_origin "${PATHS[$i]}"; kind=${ORIGIN_R%%$'\t'*}; r=${ORIGIN_R#*$'\t'}
        if [[ $kind == pr ]]; then
          log "receipt ${SEQ[$i]} (${PATHS[$i]}): mirror_conflict_pr_merged, $r: requeued, not retried in this job"
          echo "::warning title=Accept mirror conflict (merged pull request)::receipt ${SEQ[$i]} (${PATHS[$i]}): $r"
          skip_note "${SEQ[$i]}" "${BLOB[$i]}" "mirror_conflict_pr_merged"
          requeue_note "${SEQ[$i]}" "mirror_conflict_pr_merged"
        else
          log "receipt ${SEQ[$i]} (${PATHS[$i]}): mirror_conflict, $r: requeued, not retried in this job"
          echo "::warning title=Accept mirror conflict::receipt ${SEQ[$i]} (${PATHS[$i]}): $r (main ${LIVE:0:12}); requeued, the other files go on"
          skip_note "${SEQ[$i]}" "${BLOB[$i]}" "mirror_conflict"
          requeue_note "${SEQ[$i]}" "mirror_conflict"
        fi
      done
      log "${#CONFLICT[@]} mirror_conflict(s) requeued; ${#ADD[@]} files to add, ${#ALREADY[@]} already on main"
    fi
    for i in "${HELD[@]}"; do
      r=$(skip_reason "${SEQ[$i]}" "${BLOB[$i]}")
      # Only a definitive skip leaves the mirror queue. Inconclusive holds must survive for later passes.
      [[ -z $r ]] || requeue_note "${SEQ[$i]}" "$r"
    done
    report_requeued || return $?
    (( ${#HELD[@]} == 0 )) || log "${#HELD[@]} file(s) held: skip-listed rows requeued, inconclusive rows left pending; ${#ADD[@]} files to add"
    # (reported once; the conflicts and the held noted once: drop_done takes them out before the next attempt)
    # Report each historical landing with its own SHA, never today's tip. Stop before overwriting a failed report.
    while read -r landing_sha; do
      [[ -n $landing_sha ]] || continue
      recovered_indexes=()
      for i in "${ALREADY[@]}"; do [[ ${RECOVERED[$i]} != "$landing_sha" ]] || recovered_indexes+=("$i"); done
      report_mirrored "$landing_sha" true "${recovered_indexes[@]}"
      (( ! REPORT_FAILED )) || break
    done < <(for i in "${ALREADY[@]}"; do echo "${RECOVERED[$i]}"; done | sort -u)
    drop_done
    (( ! KILL_STOP )) || return 4
    (( ! REPORT_FAILED )) || { log "a report failed: nothing more pushed in this call"; return 0; }
    [[ -n $C ]] || { log "nothing to commit"; return 0; }
    # the merger's turn, then the push gap (tools/batch_lib.sh), as a [site] landing
    if ! yield_capped; then
      w=$(merger_yield_for "$LIVE")
      if (( w > 0 )); then yield_wait; (( waits % 6 == 1 )) && log "the merger's turn: waiting for its next opening"; sleep "$w"; continue; fi
    fi
    w=$(gap_wait_for "$LIVE")
    if (( w > 0 && waits < 90 )); then time_left "$w" || { log "the push gap runs past the deadline: left pending"; MORE=0; DEFERRED=1; return 0; }
      log "push gap: in ${w}s"; waits=$(( waits + 1 )); sleep "$w"; continue; fi
    # the kill switch, right before the push (it may have been thrown since the rows were read): refused, nothing pushed;
    # the site not answering: not pushed either (a try spent, tried again). Not started within 60 s of the run's
    # deadline (one try's time): left pending, as at the deadline itself
    time_left 60 || { log "the run's deadline is too close for the site's check before the push: not pushed, left pending"; MORE=0; DEFERRED=1; return 0; }
    rc=0; queue_api '{"action": "mirror_pending", "limit": 1}' > /dev/null || rc=$?
    if (( rc == 4 )); then log "the site refuses the mirror (kill switch: $(killed)): stopped before the push, nothing pushed"; return 4; fi
    if (( rc )); then
      try=$(( try + 1 )); (( try < TRIES )) || { log "the site could not confirm the mirror is not stopped: nothing pushed, left pending"; return 1; }
      log "the site did not answer the check before the push: not pushed, again"; sleep $(( 5 * try )); continue
    fi
    # the merger's opening checked AFTER the site's check (which can take minutes), and the push's time from it
    merger_push_s=150
    if ! yield_capped && ! merger_push_ok "$LIVE"; then
      yield_wait; log "the merger's opening passed before the push: not pushed"; continue
    fi
    w=$merger_push_s; (( w >= 10 )) || w=150
    time_left 0 || { log "the run's deadline: not pushed, left pending"; MORE=0; DEFERRED=1; return 0; }
    [[ $(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse "$C^") == "$LIVE" ]] || die "unexpected parent of the mirror commit"
    out=$(timeout -k 5 "$w" "${G[@]}" push -q origin --force-with-lease="refs/heads/main:$LIVE" "$C:refs/heads/main" 2>&1); rc=$?
    if (( rc == 0 )) || [[ $(timeout 30 "${G[@]}" ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; then
      landed "$C"; return 0
    fi
    kind=other; grep -qiE 'fetch first|non-fast-forward|stale info|cannot lock ref|incorrect old value|failed to update ref' <<< "$out" && kind=race
    grep -qiE 'GH006|protected branch|merge queue|must be signed|permission to .* denied|write access|returned error: 40[13]|authentication failed|declined|rule violations|push protection' <<< "$out" &&
      { log "push refused for a reason a retry does not change: $(grep -E 'rejected|error|remote:|fatal' <<< "$out" | head -2 | tr '\n' ' ' | cut -c1-200): left pending"; return 1; }
    [[ $kind == race ]] || PUSHED=$C   # (a server error may hide a push that landed: looked for on main at the next fetch)
    try=$(( try + 1 ))
    log "push $try of $TRIES refused ($kind, ${#ADD[@]} files): $(grep -E 'rejected|error|remote:|fatal' <<< "$out" | head -1 | cut -c1-160)"
    (( try < TRIES )) || { log "no push went through: left pending"; return 1; }
    local unit=5; [[ $kind == race ]] && unit=1
    sleep $(( unit * 2 ** (try - 1) + RANDOM % 3 ))
  done
}
drop_done() {  # the files reported already on main, and the conflicts, are not planned again (ADD renumbered)
  local -a s=() p=() b=() h=() e=() se=() pr=() a=() t=(); local i; local -A al=() to=()
  for i in "${ALREADY[@]}" "${CONFLICT[@]}" "${HELD[@]}"; do al[$i]=1; done
  (( ${#al[@]} )) || return 0
  for (( i = 0; i < ${#SEQ[@]}; i++ )); do
    [[ -n ${al[$i]:-} ]] && continue
    to[$i]=${#s[@]}; s+=("${SEQ[$i]}"); p+=("${PATHS[$i]}"); b+=("${BLOB[$i]}"); h+=("${SHA[$i]}"); e+=("${ENV[$i]}"); se+=("${SENV[$i]}"); pr+=("${PREREQS[$i]}"); t+=("${ACC[$i]}")
  done
  for i in "${ADD[@]}"; do [[ -n ${to[$i]:-} ]] && a+=("${to[$i]}"); done
  SEQ=("${s[@]}"); PATHS=("${p[@]}"); BLOB=("${b[@]}"); SHA=("${h[@]}"); ENV=("${e[@]}"); SENV=("${se[@]}"); PREREQS=("${pr[@]}"); ACC=("${t[@]}"); ADD=("${a[@]}"); ALREADY=(); CONFLICT=(); HELD=()
}
landed() {  # $1 the mirror commit, on main
  [[ -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
  printf '%s\n' "$1" > "$BC/mirror.last-main.tmp" && mv -f "$BC/mirror.last-main.tmp" "$BC/mirror.last-main" || die "cannot save the known main landing"
  BASIS_KNOWN=$1; BASIS_ANCHOR_LIVE=""
  log "mirrored ${#ADD[@]} files in $1"
  report_mirrored "$1" false "${ADD[@]}"
  PUSHED=""
}

REPORT_FAILED=0; PUSHED=""; KILL_STOP=0; C=""
if [[ -s $BC/mirror.report-pending.json ]]; then
  rc=0; queue_api "$(cat "$BC/mirror.report-pending.json")" >/dev/null || rc=$?
  if (( rc )); then
    CURSOR=0; save_cursor
    (( rc != 4 )) || { log "the site refuses the pending landing report: stopped"; exit 0; }
    log "the pending landing report still failed: no rows read or pushed"; exit 5
  fi
  rm -f "$BC/mirror.report-pending.json"
  log "reported the previous pass's exact landing; later main edits do not change its finality"
fi
[[ ${ACCEPT_MIRROR_REPORT_ONLY:-0} != 1 ]] || exit 0
log "rounds of at most $MAX rows and $(( BYTES / 1048576 )) MB, from the cursor $CURSOR"
for (( r = 1; r <= ROUNDS; r++ )); do
  time_left 60 || { log "the run's deadline"; break; }
  rc=0; round || rc=$?
  if (( rc == 4 || KILL_STOP )); then log "stopped by the site's kill switch ($(killed)): exit 0, nothing more pushed"; exit 0; fi
  if (( REPORT_FAILED )); then log "a mirror report failed: no more rounds now (exit 5; the next pass reports them)"; exit 5; fi
  (( rc == 0 )) || exit "$rc"
  (( MORE )) || break
done
exit 0
