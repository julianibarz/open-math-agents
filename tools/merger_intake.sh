#!/usr/bin/env bash
# Intake batch (Phase B, PB2): reviews without their own GitHub reads.
#
# Today every review asks GitHub for its pull request (pulls/<n>), fetches its head and main (refs/pull/<n>/head, a
# commits-only graph, at times refs/pull/<n>/merge or pulls/<n>/files), reads main again for its lint, and git_merge.sh
# asks for the head once more: 3-6 git transport operations per accepted review, 1-3 per rejected one. At several
# hundred reviews an hour that is what GitHub's gitmon throttled (HTTP 429 "gitmon refuses to schedule us", 11-13 Dec).
#
# With the switch on, the dispatcher reads the next queued pull requests 32 at a time in one GraphQL query (plus one
# for their files' bytes: tools/merger_intake.py) into $ROOT/intake/<pr>.<head>.json, and a review that finds a fresh
# record of its own pull request and head uses it in place of those reads: the checked file is the GraphQL blob, kept
# only when `git hash-object` of its bytes is the blob id GitHub named. Its lint reads the main the dispatcher already
# fetches for itself (refresh(), $ROOT/base, about once a minute while the switch is on), through git's alternates:
# nothing is fetched per review. Anything missing, stale, inconsistent or failing takes today's path, unchanged.
# The rules are not changed: filing order, prerequisites (filed early), shortest proof and duplicates are decided by
# the same code; the head is still confirmed live before any push (git_merge.sh's group leader, confirm_paced_refs),
# and a review whose record does not match its head reads GitHub as today (head moved: stale).
#
# A token bucket in the dispatcher slows admissions while GitHub says 429 or gitmon (any worker log or intake read):
# each 5-minute window with one halves the admission rate, down to 4 a minute.
#
# Switch (trusted, on main): .github/merger-intake = "use <expiry epoch>" or "shadow <expiry epoch>" (records are read
# and compared with today's reads, never used). Missing, "off" or expired: today's path everywhere.
# Sourced by tools/merger_loop.sh (dispatcher) and tools/verdict_one.sh (review).

INTAKE_LIMITED='HTTP 429|gitmon|secondary rate limit|haproxy'

intake_mode() {  # $1 the merger's root: prints use or shadow
  local control="${1:-}/base/.github/merger-intake" mode expiry extra
  [[ -n ${1:-} && -r $control ]] && read -r mode expiry extra < "$control" || return 1
  [[ ( $mode == use || $mode == shadow ) && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
  printf '%s\n' "$mode"
}

intake_max_age() {
  local age=${MERGER_INTAKE_MAX_AGE:-120}
  [[ $age =~ ^[1-9][0-9]{0,3}$ ]] || age=120
  printf '%s\n' "$age"
}

# --- dispatcher ---

intake_note_limited() {  # $1 root: a 429 or gitmon answer was seen now
  date -u +%s >> "$1/intake-429" 2>/dev/null || :
}

intake_note_log() {  # $1 root, $2 a worker's log: note a 429 or gitmon answer in it
  intake_mode "$1" >/dev/null || return 0
  if grep -qE "$INTAKE_LIMITED" "$2" 2>/dev/null; then intake_note_limited "$1"; fi
  return 0
}

intake_rate() {  # $1 root, $2 now: admissions a minute
  local base=${MERGER_INTAKE_RATE:-240} rate t w
  [[ $base =~ ^[1-9][0-9]{0,3}$ ]] || base=240
  rate=$base
  local -A hit=()
  if [[ -s $1/intake-429 ]]; then
    while read -r t; do
      [[ $t =~ ^[1-9][0-9]{9}$ ]] && (( t <= $2 + 5 && $2 - t < 1500 )) || continue
      hit[$(( t >= $2 ? 0 : ($2 - t) / 300 ))]=1
    done < <(tail -n 500 "$1/intake-429")
  fi
  # consecutive 5-minute windows with a 429, counted from now: each halves the rate
  for (( w = 0; w < 5; w++ )); do
    [[ -n ${hit[$w]:-} ]] || break
    rate=$(( rate / 2 ))
  done
  (( rate >= 4 )) || rate=4
  printf '%s\n' "$rate"
}

INTAKE_TOKENS=-1 INTAKE_TOKENS_AT=0 INTAKE_RATE_NOW=0 INTAKE_RATE_AT=0 INTAKE_PID="" INTAKE_LAST=0
intake_bucket_admits() {  # $1 now: takes one token per admitted review while the switch is on
  intake_mode "$ROOT" >/dev/null || return 0
  local now=$1 rate cap=32000
  if (( now - INTAKE_RATE_AT >= 10 )); then
    INTAKE_RATE_AT=$now
    rate=$(intake_rate "$ROOT" "$now")
    if [[ $rate != "$INTAKE_RATE_NOW" ]]; then
      (( INTAKE_RATE_NOW == 0 )) ||
        echo "$(date -u +%H:%M:%S) intake: admissions ${rate}/min (429 or gitmon seen: tools/merger_intake.sh)" >> "$ROOT/merger_out.txt"
      INTAKE_RATE_NOW=$rate
    fi
  fi
  (( INTAKE_TOKENS >= 0 )) || { INTAKE_TOKENS=$cap; INTAKE_TOKENS_AT=$now; }
  INTAKE_TOKENS=$(( INTAKE_TOKENS + (now - INTAKE_TOKENS_AT) * INTAKE_RATE_NOW * 1000 / 60 ))
  INTAKE_TOKENS_AT=$now
  (( INTAKE_TOKENS <= cap )) || INTAKE_TOKENS=$cap
  (( INTAKE_TOKENS >= 1000 )) || return 1
  INTAKE_TOKENS=$(( INTAKE_TOKENS - 1000 ))
}

intake_refresh_every() {  # seconds between the dispatcher's reads of main: 60 while the switch is on (else 120)
  if intake_mode "$ROOT" >/dev/null; then printf '60\n'; else printf '120\n'; fi
}

intake_note_main() {  # $1 root: after a refresh, the main every review may read through alternates
  local head
  head=$(git -C "$1/base" rev-parse --verify 'HEAD^{commit}' 2>/dev/null) && [[ $head =~ ^[0-9a-f]{40}$ ]] || return 0
  printf '%s %s\n' "$head" "$(date -u +%s)" > "$1/intake-main.tmp" && mv -f -- "$1/intake-main.tmp" "$1/intake-main"
}

intake_graphql() {  # $1 root, $2 query file, $3 answer file. GraphQL answers with errors still carry the other rows.
  timeout -k 2 25 bash -c 'gh "$@"' _ api graphql -f query="$(cat "$2")" -f owner="${REPO%/*}" -f name="${REPO#*/}" \
    > "$3" 2> "$3.err" || :
  if grep -qE "$INTAKE_LIMITED" "$3.err" "$3" 2>/dev/null; then intake_note_limited "$1"; fi
  jq -e '.data.repository | type == "object"' "$3" >/dev/null 2>&1
}

intake_fetch() {  # $1 root, $2 rows "pr head": runs in the background
  local root=$1 rows=$2 dir tools="$1/base/tools" answer2=()
  dir=$(mktemp -d "$root/intake/.q.XXXXXX") || return 1
  trap "rm -rf -- $(printf '%q' "$dir")" EXIT   # (runs in the background subshell, after this function's locals)
  python3 -I "$tools/merger_intake.py" query1 <<< "$rows" > "$dir/q1" &&
    intake_graphql "$root" "$dir/q1" "$dir/a1" || { echo "$(date -u +%H:%M:%S) intake: read failed"; return 1; }
  if python3 -I "$tools/merger_intake.py" query2 "$REPO" "$dir/a1" <<< "$rows" > "$dir/q2" 2>/dev/null &&
     intake_graphql "$root" "$dir/q2" "$dir/a2"; then
    answer2=("$dir/a2")
  fi
  echo "$(date -u +%H:%M:%S) intake: $(python3 -I "$tools/merger_intake.py" write "$root/intake" "$REPO" "$dir/a1" "${answer2[@]}" <<< "$rows")"
}

intake_batch() {  # $1 now. The dispatcher's queue (QL from QI on): the next pull requests with no fresh record.
  local now=$1 i id sha att url upd conc title kind pr n=0 rows="" age f at
  intake_mode "$ROOT" >/dev/null || return 0
  [[ ! -e $ROOT/budget_low && -n ${REPO:-} ]] || return 0
  if [[ -n $INTAKE_PID ]] && kill -0 "$INTAKE_PID" 2>/dev/null; then return 0; fi
  [[ -z $INTAKE_PID ]] || wait "$INTAKE_PID" 2>/dev/null || :
  INTAKE_PID=""
  local every=${MERGER_INTAKE_EVERY:-15}
  [[ $every =~ ^[1-9][0-9]{0,3}$ ]] || every=15
  (( now - INTAKE_LAST >= every )) || return 0
  INTAKE_LAST=$now
  age=$(intake_max_age)
  mkdir -p "$ROOT/intake" || return 0
  for (( i = QI; i < ${#QL[@]} && n < 32 && i < QI + 128; i++ )); do
    IFS=$'\t' read -r id sha att url upd conc title kind <<< "${QL[$i]}"
    # (the title last: its match is the one BASH_REMATCH keeps)
    [[ $kind != batch && $sha =~ ^[0-9a-f]{40}$ && $title =~ ^check-proof\ \#([1-9][0-9]{0,8})$ ]] || continue
    pr=${BASH_REMATCH[1]}
    [[ ! -e $ROOT/done/$id.$att ]] || continue
    f="$ROOT/intake/$pr.$sha.json"
    # fresh enough to outlive the wait for a slot: not read again
    if [[ -s $f ]] && at=$(stat -c %Y "$f" 2>/dev/null) && (( now - at < age / 2 )); then continue; fi
    rows+="$pr $sha"$'\n'; n=$(( n + 1 ))
  done
  # records nobody took
  find "$ROOT/intake" -maxdepth 1 -type f -mmin +15 -delete 2>/dev/null || :
  (( n )) || return 0
  ( intake_fetch "$ROOT" "$rows" ) >> "$ROOT/merger_out.txt" 2>&1 &
  INTAKE_PID=$!
}

# --- review (tools/verdict_one.sh, in work_<slot>; PR, HEAD_SHA, GITHUB_WORKSPACE) ---

intake_record() {  # prints the record's path when it is this run's, fresh and well formed
  local root=${GITHUB_WORKSPACE:-} f now age
  f="$root/intake/$PR.$HEAD_SHA.json"
  [[ -n $root && $PR =~ ^[1-9][0-9]*$ && $HEAD_SHA =~ ^[0-9a-f]{40}$ && -r $f ]] || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}; age=$(intake_max_age)
  jq -e --argjson pr "$PR" --arg head "$HEAD_SHA" --argjson now "$now" --argjson age "$age" '
    .v == 1 and .pr == $pr and .head == $head and (.at | type) == "number" and .at <= $now + 5 and $now - .at <= $age and
    (.pr_json | .number == $pr and .state == "open" and .base.ref == "main" and .head.sha == $head) and
    (.files | type) == "array" and all(.files[]; (.filename | type) == "string" and (.status | type) == "string") and
    (if .blob == null then true else
      (.files | length) == 1 and .blob.path == .files[0].filename and (.blob.oid | test("^[0-9a-f]{40}$")) and
      (.blob.text | type) == "string" end)' "$f" >/dev/null 2>&1 || return 1
  printf '%s\n' "$f"
}

# Use mode: pr.json, files.json (intake-files.json) and the checked file (intake-blob, its id in INTAKE_BLOB) from the
# record. The blob's bytes must hash to the id GitHub gave, written into this slot's objects (git hash-object -w).
INTAKE=0 INTAKE_BLOB="" INTAKE_MAIN="" INTAKE_ALT=""
intake_take() {
  local f oid
  [[ $(intake_mode "${GITHUB_WORKSPACE:-}") == use ]] || return 1
  f=$(intake_record) || return 1
  jq '.files' "$f" > intake-files.json && jq '.pr_json' "$f" > intake-pr.json || return 1
  if jq -e '.blob != null' "$f" >/dev/null; then
    jq -j '.blob.text' "$f" > intake-blob || return 1
    oid=$(git -C base hash-object -w --stdin < intake-blob) && [[ $oid == "$(jq -r '.blob.oid' "$f")" ]] || {
      echo "intake: the blob's bytes do not hash to its id: today's path"; return 1; }
    INTAKE_BLOB=$oid
  elif python3 -I -c '
import json, re, sys
f = json.load(open(sys.argv[1]))
needed = len(f) == 1 and re.fullmatch(r"(proofs|reductions|statements)/[A-Za-z0-9_.\x27\-]+\.lean", f[0]["filename"]) and (
    f[0]["status"] == "added" or (f[0]["status"] == "modified" and f[0]["filename"].startswith("proofs/")))
sys.exit(1 if needed else 0)' intake-files.json; then
    :   # no checked file needed: the one-file rule rejects it
  else
    return 1
  fi
  mv -f -- intake-pr.json pr.json || return 1
  INTAKE=1
}

# The main the dispatcher fetched last (refresh(), $ROOT/base), readable here through alternates: INTAKE_MAIN and
# INTAKE_ALT, the objects directory for GIT_ALTERNATE_OBJECT_DIRECTORIES. Not older than MERGER_INTAKE_MAIN_AGE (180 s).
intake_warm_main() {
  local root=${GITHUB_WORKSPACE:-} oid at now max=${MERGER_INTAKE_MAIN_AGE:-180} objects
  [[ $max =~ ^[1-9][0-9]{0,3}$ ]] || max=180
  [[ -n $root && -r $root/intake-main ]] && read -r oid at < "$root/intake-main" || return 1
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ $oid =~ ^[0-9a-f]{40}$ && $at =~ ^[1-9][0-9]{9}$ ]] && (( at <= now + 5 && now - at <= max )) || return 1
  objects=$(git -C "$root/base" rev-parse --path-format=absolute --git-path objects 2>/dev/null) && [[ -d $objects ]] || return 1
  GIT_ALTERNATE_OBJECT_DIRECTORIES=$objects git -C base cat-file -e "$oid^{commit}" 2>/dev/null || return 1
  INTAKE_MAIN=$oid INTAKE_ALT=$objects
}

# Shadow mode: today's reads decided; say whether the record would have given the same pull request, files and blob.
intake_compare() {
  local f same=yes blob=""
  [[ $(intake_mode "${GITHUB_WORKSPACE:-}") == shadow ]] || return 0
  f=$(intake_record) || { tick intakenone; return 0; }
  jq -e --slurpfile pr pr.json --slurpfile files files.json '
    def shape: if length == 1 then map({filename, status}) else "not one file" end;
    (.files | shape) == ($files[0] | shape) and .pr_json.created_at == $pr[0].created_at and
    .pr_json.draft == $pr[0].draft and .pr_json.user.login == $pr[0].user.login and
    (.pr_json.labels | map(.name) | sort) == ($pr[0].labels | map(.name) | sort)' "$f" >/dev/null 2>&1 || same=no
  if [[ $same == yes ]] && jq -e '.blob != null' "$f" >/dev/null 2>&1 && (( ${GITREF:-0} )); then
    blob=$(git -C base rev-parse --verify -q "$HEAD_SHA:$(jq -r '.blob.path' "$f")" 2>/dev/null) || blob=""
    [[ -z $blob || $blob == "$(jq -r '.blob.oid' "$f")" ]] || same=no
  fi
  if [[ $same == yes ]]; then tick intakematch; else
    tick intakediffer
    echo "$(date -u +%H:%M:%S) intake: shadow differs for #$PR at $HEAD_SHA" >> "${GITHUB_WORKSPACE}/merger_out.txt" || :
  fi
}
