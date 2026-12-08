# Production timing (8 Dec): where a job's time goes, cheaply, with no extra GitHub call and a bounded size. Each stage of
# the batch-pr jobs (waiting for a runner, setup, listing the open batches, a site claim and its parts, the checks, the
# pushes to main) and every `gh` call the job makes are written, one short JSON line each, to the job's own file
# ($OT_FILE, under $RUNNER_TEMP, never in the repository). At the job's end (tools/oma_timing.sh send, a step that always
# runs and never fails) the file is sent in ONE request to the checking server (tools/leanfast.py timing: POST
# /v1/timing, signed like every other request; LEANFAST_URL unset: nothing is sent), which keeps an hourly rollup (count,
# p50, p95, max per stage) and the raw lines in a ring of fixed size, and the job's log gets a one-line summary.
#
# GitHub: the `gh` calls are timed by a wrapper put first on PATH (install), which runs the real `gh` with the same
# arguments, input and output and exit status (its standard error is passed on when the call ends) and notes the call's
# kind (the API path with numbers and names of files dropped), how long it took, its exit status and HTTP status, and
# whether GitHub answered with a rate limit; `gh api rate_limit`, which GitHub does not count against any limit, is read
# at the job's start and end. Nothing here reads anything else from GitHub. A shell function named gh (a rented
# runner's token wrapper) goes first: those calls are not timed.
#
# Size: a line is under 400 bytes; the file is cut at OT_MAX_BYTES (4 MB; past it, only stage lines and failed or slow
# gh calls are kept), and send keeps every stage line and the gh calls that failed or took 2 s or more, plus counts.
#
# Sourced (OT_FILE set by install, in the job's environment): ot_begin NAME / ot_end NAME [k=v ...] / ot_event NAME
# [k=v ...]. Unset OT_FILE: every function does nothing, so the scripts run as before (tests, a maintainer's machine).
# Values: k=v pairs (not k, s, b or e: the line's own), v cut to 120 characters of [A-Za-z0-9._:/@+-] (anything else becomes _); numbers stay numbers.
#
# Commands: bash tools/oma_timing.sh install JOB   (once, early: the file, the gh wrapper, the job's start)
#           bash tools/oma_timing.sh mark NAME begin|end [k=v ...]   (a workflow step's stage)
#           bash tools/oma_timing.sh send           (the job's end: the summary and the one request)

ot_ms() { local t; t=$(date +%s%3N 2>/dev/null) && [[ $t =~ ^[0-9]{13}$ ]] && printf '%s\n' "$t" || printf '%s000\n' "$(date +%s)"; }
ot_kv() {  # k=v ... -> ,"k":v,... (k: [a-z0-9_]{1,24}; v: a number or a cleaned string)
  local a k v o=""
  for a in "$@"; do
    [[ $a == *=* ]] || continue
    k=${a%%=*}; v=${a#*=}
    [[ $k =~ ^[a-z][a-z0-9_]{0,23}$ ]] || continue
    case $k in k|s|b|e) continue ;; esac   # (the line's own fields)
    if [[ $v =~ ^[0-9]{1,15}$ ]]; then o+=",\"$k\":$((10#$v))"
    else v=${v:0:120}; v=${v//[^A-Za-z0-9._:\/@+-]/_}; o+=",\"$k\":\"$v\""; fi
  done
  printf '%s' "$o"
}
ot_put() {  # one line, appended in one write (< PIPE_BUF: whole, even with other writers)
  [[ -n ${OT_FILE:-} && -w ${OT_FILE:-/nonexistent} ]] || return 0
  local max=${OT_MAX_BYTES:-4194304} sz
  sz=$(stat -c %s -- "$OT_FILE" 2>/dev/null || echo 0)
  if (( sz > max )) && [[ $1 != '{"k":"stage"'* ]]; then return 0; fi
  printf '%s\n' "$1" >> "$OT_FILE" 2>/dev/null || true
}
ot_begin() {  # NAME: the stage starts now (kept in this shell: ot_end NAME in the same process)
  [[ -n ${OT_FILE:-} ]] || return 0
  local n=${1//[^A-Za-z0-9_]/_}
  printf -v "__ot_b_${n:0:48}" '%s' "$(ot_ms)"
}
ot_end() {  # NAME [k=v ...]: the stage ends now (not begun in this shell: a zero-length stage, b = e)
  [[ -n ${OT_FILE:-} ]] || return 0
  local n=${1//[^A-Za-z0-9_]/_} v b e; shift; n=${n:0:48}
  e=$(ot_ms); v="__ot_b_$n"; b=${!v:-}; [[ $b =~ ^[0-9]{13}$ ]] || b=$e; unset "$v"
  ot_put "{\"k\":\"stage\",\"s\":\"$n\",\"b\":$b,\"e\":$e$(ot_kv "$@")}"
}
ot_event() {  # NAME [k=v ...]: a point in time (b = e)
  [[ -n ${OT_FILE:-} ]] || return 0
  local n=${1//[^A-Za-z0-9_]/_} e; shift; e=$(ot_ms)
  ot_put "{\"k\":\"stage\",\"s\":\"${n:0:48}\",\"b\":$e,\"e\":$e$(ot_kv "$@")}"
}

ot_call() {  # STAGE FUNC ARGS...: FUNC run with its arguments (output and status unchanged), then its stage line
  local __ot_s=$1 __ot_f=$2 __ot_b __ot_rc __ot_d=""; shift 2
  __ot_b=$(ot_ms); "$__ot_f" "$@"; __ot_rc=$?
  if declare -F "ot_desc_$__ot_s" > /dev/null; then __ot_d=$("ot_desc_$__ot_s" "$@" 2> /dev/null); fi
  # shellcheck disable=SC2086   # (k=v words)
  ot_put "{\"k\":\"stage\",\"s\":\"$__ot_s\",\"b\":$__ot_b,\"e\":$(ot_ms)$(ot_kv "exit=$__ot_rc" $__ot_d)}"
  return $__ot_rc
}
ot_wrap() {  # STAGE FUNC...: each FUNC (already defined) timed as STAGE on every call (ot_call; ot_desc_STAGE, when
  # defined, gives k=v words from the call's arguments). A function that exits the script (die) writes no line. Off
  # without OT_FILE, for a FUNC not defined, and for one already wrapped.
  [[ -n ${OT_FILE:-} && $1 =~ ^[a-z][a-z0-9_]{0,47}$ ]] || return 0
  local stage=$1 f; shift
  for f in "$@"; do
    [[ $f =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] && declare -F "$f" > /dev/null && ! declare -F "__ot_$f" > /dev/null || continue
    eval "__ot_$(declare -f "$f")" && eval "$f() { ot_call $stage __ot_$f \"\$@\"; }"
  done
}

# The gh wrapper (install writes it with the real gh's path in place of @REAL@).
ot_wrapper() {
  cat <<'EOF'
#!/usr/bin/env bash
# tools/oma_timing.sh: times this call of gh and runs the real one unchanged
real='@REAL@'
[[ -n ${OT_FILE:-} && -w ${OT_FILE:-/nonexistent} ]] || exec "$real" "$@"
err=$(mktemp 2>/dev/null) || exec "$real" "$@"
t0=$(date +%s%3N); "$real" "$@" 2> "$err"; rc=$?; t1=$(date +%s%3N)
cat -- "$err" >&2
# the call's kind: "api" and its path (no query; numbers and hashes -> N, owner/repository -> X, a file name -> F), else
# gh's first two words ("run list", "workflow run", "pr view")
kind=""; skip=0; api=0
for a in "$@"; do
  if (( skip )); then skip=0; continue; fi
  case $a in
    -X|--method|-f|-F|--field|--raw-field|-H|--header|-q|--jq|-t|--template|--input|--cache|-p|--preview|-R|--repo) skip=1; continue ;;
    -*) continue ;;
  esac
  if (( api )); then kind+=" $a"; break; fi
  kind+="${kind:+ }$a"; [[ $a == api && $kind == api ]] && { api=1; continue; }
  [[ $kind == *" "* ]] && break
done
if (( api )); then
  p=${kind#api }; p=${p%%\?*}; p=${p#/}
  kind="api $(printf '%s' "$p" | awk -F/ '{ o = ""; for (i = 1; i <= NF && i <= 7; i++) { s = $i
    if ($1 == "repos" && (i == 2 || i == 3)) s = "X"; else if (s ~ /^[0-9]+$/ || s ~ /^[0-9a-f]{7,40}$/) s = "N"; else if (s ~ /[.]/) s = "F"
    o = o (i > 1 ? "/" : "") s } print o }')"
fi
kind=${kind:0:80}; kind=${kind//[^A-Za-z0-9 ._\/-]/_}
st=$(grep -aoE 'HTTP [0-9]{3}' -- "$err" | tail -n 1 | cut -c6-); [[ $st =~ ^[0-9]{3}$ ]] || st=0
lim=0; grep -aqiE 'secondary rate limit' -- "$err" && lim=2; (( lim )) || ! grep -aqiE 'rate limit' -- "$err" || lim=1
rm -f -- "$err"
[[ $t0 =~ ^[0-9]{13}$ && $t1 =~ ^[0-9]{13}$ ]] || exit $rc
# past the size cap: only a call that failed, hit a limit or took 2 s or more
if (( $(stat -c %s -- "$OT_FILE" 2>/dev/null || echo 0) > ${OT_MAX_BYTES:-4194304} )) && (( rc == 0 && lim == 0 && t1 - t0 < 2000 )); then exit $rc; fi

printf '{"k":"gh","c":"%s","b":%s,"e":%s,"rc":%s,"http":%s,"lim":%s}\n' "$kind" "$t0" "$t1" "$rc" "$((10#$st))" "$lim" >> "$OT_FILE" 2>/dev/null
exit $rc
EOF
}

ot_rate() {  # $1 begin|end: the token's rate limits now (gh api rate_limit is not counted by GitHub)
  local j real=${OT_REAL_GH:-gh}
  j=$(timeout 15 "$real" api rate_limit 2>/dev/null | jq -c '[.resources | to_entries[] | select(.key == "core" or .key == "search" or .key == "graphql" or .key == "code_search") | {r: .key, used: .value.used, left: .value.remaining, reset: .value.reset}]' 2>/dev/null) || return 0
  [[ -n $j ]] && ot_put "{\"k\":\"rate\",\"at\":\"$1\",\"t\":$(ot_ms),\"v\":$j}"
}

ot_install() {  # $1 the job's name; the job's environment gets OT_FILE (and PATH the wrapper) through GITHUB_ENV / GITHUB_PATH
  local job=${1:-job} dir real start
  [[ -n ${RUNNER_TEMP:-} && -n ${GITHUB_ENV:-} && -n ${GITHUB_PATH:-} ]] || { echo "timing: not on a GitHub runner: off" >&2; return 0; }
  dir="$RUNNER_TEMP/oma-timing"; mkdir -p "$dir/bin" || return 0
  export OT_FILE="$dir/lines.jsonl"; : > "$OT_FILE" || return 0
  real=$(type -P gh 2>/dev/null || true)
  if [[ -n $real && $real != "$dir/bin/gh" ]]; then
    ot_wrapper | sed "s|@REAL@|${real//|/}|" > "$dir/bin/gh" && chmod +x "$dir/bin/gh" && printf '%s\n' "$dir/bin" >> "$GITHUB_PATH"
    printf 'OT_REAL_GH=%s\n' "$real" >> "$GITHUB_ENV"; export OT_REAL_GH=$real
  fi
  printf 'OT_FILE=%s\n' "$OT_FILE" >> "$GITHUB_ENV"
  # the job's start: OT_JOB_START (epoch seconds, a step of the job's own), else $RUNNER_TEMP/ot-job-start (ms), else now
  start=$(cat -- "$RUNNER_TEMP/ot-job-start" 2>/dev/null)
  [[ ${OT_JOB_START:-} =~ ^[0-9]{9,11}$ ]] && start=$(( 10#$OT_JOB_START * 1000 ))
  [[ $start =~ ^[0-9]{13}$ ]] || start=$(ot_ms)
  # the job's start (its first step), and when its run was asked for: the queued_at input of a run this workflow started
  # itself (epoch seconds), else the schedule's minute (event schedule), else unknown (0)
  local q=${OT_QUEUED_AT:-0} sched=0
  [[ $q =~ ^[0-9]{9,11}$ ]] || q=0
  if (( ! q )) && [[ ${GITHUB_EVENT_NAME:-} == schedule ]]; then sched=1; q=$(( (start / 1000) / 60 * 60 )); fi
  ot_put "{\"k\":\"job\",\"queued\":$((q * 1000)),\"start\":$start$(ot_kv "job=$job" "run=${GITHUB_RUN_ID:-0}" "att=${GITHUB_RUN_ATTEMPT:-0}" "ev=${GITHUB_EVENT_NAME:-}" "sched=$sched" "runner=${RUNNER_ENVIRONMENT:-}" "os=${RUNNER_OS:-}")}"
  ot_rate begin
  echo "timing: on ($OT_FILE)" >&2
}

ot_send() {  # the summary in the job's log, and the one request; always exits 0
  [[ -n ${OT_FILE:-} && -s ${OT_FILE:-/nonexistent} ]] || { echo "timing: nothing recorded" >&2; return 0; }
  ot_rate end
  local body="$OT_FILE.send.json" now; now=$(ot_ms)
  # the stages and job lines, the rate snapshots, failed or slow (>= 2 s) gh calls, and per-kind gh counts and times
  jq -cs --argjson now "$now" '
    (map(select(.k == "gh"))) as $gh
    | {v: 1, sent: $now,
       job: (map(select(.k == "job")) | first // {}),
       stages: map(select(.k == "stage")) | .[-4000:],
       rate: map(select(.k == "rate")),
       gh_slow: ($gh | map(select(.rc != 0 or .lim > 0 or (.e - .b) >= 2000)) | .[-2000:]),
       gh: ($gh | group_by(.c) | map({c: .[0].c, n: length, ms: (map(.e - .b) | add), max: (map(.e - .b) | max),
             fail: (map(select(.rc != 0)) | length), lim: (map(select(.lim > 0)) | length)}))}' "$OT_FILE" > "$body" 2>/dev/null \
    || { echo "timing: could not summarise $OT_FILE" >&2; return 0; }
  jq -r '"timing: " + ([.stages | group_by(.s)[] | "\(.[0].s) \(length)x \((map(.e - .b) | add) / 1000 | floor)s"] | join(", "))
         + "; gh: \([.gh[].n] | add // 0) calls, \(([.gh[].ms] | add // 0) / 1000 | floor)s, \([.gh[].fail] | add // 0) failed, \([.gh[].lim] | add // 0) rate-limited"' "$body" >&2 2>/dev/null || true
  if [[ -n ${LEANFAST_URL:-} && -n ${LEANFAST_KEY_ID:-} && -n ${LEANFAST_SECRET:-} ]]; then
    local here; here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
    timeout 30 python3 -I "$here/leanfast.py" timing "$body" >&2 2>/dev/null || echo "timing: not sent" >&2
  else echo "timing: no checking server set (LEANFAST_*): not sent" >&2; fi
  return 0
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  case ${1:-} in
    install) ot_install "${2:-job}" ;;
    mark) n=${2:-}; w=${3:-}; shift 3 2>/dev/null || shift $#
          # a workflow step's stage: begin and end are in different processes, so the start is kept under the job's file
          if [[ $w == begin ]]; then [[ -n ${OT_FILE:-} ]] && ot_ms > "$OT_FILE.step.${n//[^A-Za-z0-9_]/_}" 2>/dev/null
          elif [[ $w == end && -n ${OT_FILE:-} && -f $OT_FILE.step.${n//[^A-Za-z0-9_]/_} ]]; then   # (never begun: no line)
            f="$OT_FILE.step.${n//[^A-Za-z0-9_]/_}"; b=$(cat -- "$f" 2>/dev/null); rm -f -- "$f"; e=$(ot_ms); [[ $b =~ ^[0-9]{13}$ ]] || b=$e
            ot_put "{\"k\":\"stage\",\"s\":\"${n//[^A-Za-z0-9_]/_}\",\"b\":$b,\"e\":$e$(ot_kv "$@")}"
          fi ;;
    send) ot_send ;;
    *) echo "usage: tools/oma_timing.sh install JOB | mark NAME begin|end [k=v ...] | send" >&2 ;;
  esac
  exit 0
fi
