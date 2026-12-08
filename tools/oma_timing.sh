# Production timing (8 Dec): where a job's time goes, cheaply, with no extra GitHub call and a bounded size. Each stage of
# the batch-pr jobs (waiting for a runner, setup, listing the open batches, a site claim and its parts, the checks, the
# pushes to main) and every `gh` call the job makes are written, one short JSON line each, to the job's own file
# ($OT_FILE, under $RUNNER_TEMP, never in the repository). At the job's end (tools/oma_timing.sh send, a step that always
# runs and never fails) the file's summary is sent to the checking server (one POST; again once, newly signed, on a 401) (tools/leanfast.py timing: POST
# /v1/timing, signed like every other request; LEANFAST_URL unset: nothing is sent), which keeps an hourly rollup (count,
# p50, p95, max per stage) and the raw lines in a ring of fixed size, and the job's log gets a one-line summary.
#
# GitHub: the `gh` calls are timed by a wrapper put first on PATH (install), which runs the real `gh` with the same
# arguments, input and output and exit status (its standard error passed on as it comes, on the very file descriptor the
# caller gave, never reopened; a TERM, INT or HUP, as from `timeout`, is passed to the real gh, and the call is still recorded) and notes the call's kind (the API path
# with numbers and names of files dropped: never a query, token or body), how long it took, its exit status and HTTP
# status, and whether GitHub answered with a rate limit. `gh api rate_limit` is read at the job's start and end (GitHub
# does not count it against the primary rate limits; 2 calls a job; OT_RATE=0: not read). Nothing else is read from
# GitHub. A shell function named gh (a rented runner's token wrapper) goes first: those calls are not timed.
#
# Size: a line is under 400 bytes. Past OT_MAX_BYTES (4 MB) only stage lines and the gh calls that failed, hit a limit or
# took 2 s or more are written; past OT_HARD_BYTES (8 MB) nothing more is (the summary then says it was cut). send keeps
# every stage line (over 4,000: each stage name its latest lines in proportion, at least 50, and the count dropped), the
# failed, limited or slow gh calls (the last 300) and per-kind gh counts. truncated: 1 the file was cut, 2 stages sampled.
#
# Sourced (OT_FILE set by install, in the job's environment): ot_begin NAME / ot_end NAME [k=v ...] / ot_event NAME
# [k=v ...] / ot_call STAGE FUNC ARGS... (FUNC run as before, then its stage line). No eval anywhere. Unset OT_FILE: every
# function does nothing (ot_call only calls), so the scripts run as before (tests, a maintainer's machine, the split
# lane's land and work jobs, which never turn timing on).
# Values: k=v pairs (not k, s, b or e: the line's own), v cut to 120 characters of [A-Za-z0-9._:/@+-] (anything else becomes _); numbers stay numbers.
#
# Commands: bash tools/oma_timing.sh install JOB   (once, early: the file, the gh wrapper; the job's start from
#                                                  $RUNNER_TEMP/ot-job-start, else now)
#           bash tools/oma_timing.sh mark NAME begin|end [k=v ...]   (a workflow step's stage)
#           bash tools/oma_timing.sh send           (the job's end: the summary and the one request)

ot_ms() {  # epoch milliseconds (bash 5's EPOCHREALTIME: no fork; else date)
  local t=${EPOCHREALTIME:-}; t=${t//[!0-9]/}
  if [[ $t =~ ^[0-9]{16}$ ]]; then printf '%s\n' "${t:0:13}"; return; fi
  t=$(date +%s%3N 2>/dev/null) && [[ $t =~ ^[0-9]{13}$ ]] && printf '%s\n' "$t" || printf '%s000\n' "$(date +%s)"
}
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
ot_room() {  # $1 1 for a line kept past the soft cap (a stage, a failed or slow call): 0 when it may be written
  local sz soft=4194304 hard=8388608
  [[ ${OT_MAX_BYTES:-} =~ ^[0-9]{1,10}$ ]] && soft=$((10#$OT_MAX_BYTES)); [[ ${OT_HARD_BYTES:-} =~ ^[0-9]{1,10}$ ]] && hard=$((10#$OT_HARD_BYTES))
  sz=$(stat -c %s -- "$OT_FILE" 2>/dev/null || echo 0)
  if (( sz > hard || ( sz > soft && ! ${1:-0} ) )); then : > "$OT_FILE.cut" 2>/dev/null; return 1; fi
  return 0
}
ot_put() {  # one line, appended in one write (< PIPE_BUF: whole, even with other writers); always returns 0
  [[ -n ${OT_FILE:-} && -w ${OT_FILE:-/nonexistent} ]] || return 0
  case $1 in '{"k":"job"'*|'{"k":"rate"'*) ;; '{"k":"stage"'*) ot_room 1 || return 0 ;; *) ot_room 0 || return 0 ;; esac
  printf '%s\n' "$1" >> "$OT_FILE" 2>/dev/null || true
  return 0
}
ot_begin() {  # NAME: the stage starts now (kept in this shell: ot_end NAME in the same process)
  [[ -n ${OT_FILE:-} ]] || return 0
  local n=${1//[^A-Za-z0-9_]/_}
  printf -v "__ot_b_${n:0:48}" '%s' "$(ot_ms)"
  return 0
}
ot_end() {  # NAME [k=v ...]: the stage ends now (not begun in this shell: a zero-length stage, b = e)
  [[ -n ${OT_FILE:-} ]] || return 0
  local n=${1//[^A-Za-z0-9_]/_} v b e; shift; n=${n:0:48}
  e=$(ot_ms); v="__ot_b_$n"; b=${!v:-}; [[ $b =~ ^[0-9]{13}$ ]] && (( b <= e )) || b=$e; unset "$v" 2> /dev/null
  ot_put "{\"k\":\"stage\",\"s\":\"$n\",\"b\":$b,\"e\":$e$(ot_kv "$@")}"
}
ot_event() {  # NAME [k=v ...]: a point in time (b = e)
  [[ -n ${OT_FILE:-} ]] || return 0
  local n=${1//[^A-Za-z0-9_]/_} e; shift; e=$(ot_ms)
  ot_put "{\"k\":\"stage\",\"s\":\"${n:0:48}\",\"b\":$e,\"e\":$e$(ot_kv "$@")}"
}

ot_call() {  # STAGE FUNC ARGS...: FUNC run with its arguments (output and status unchanged), then its stage line, with
  # the exit status and the k=v words of ot_desc_STAGE, when defined (it never fails the call). Off: only the call.
  local __ot_s=$1 __ot_f=$2 __ot_b __ot_rc __ot_d=""; shift 2
  [[ -n ${OT_FILE:-} ]] || { "$__ot_f" "$@"; return; }
  __ot_b=$(ot_ms); "$__ot_f" "$@"; __ot_rc=$?
  local __ot_e; __ot_e=$(ot_ms); (( __ot_b <= __ot_e )) || __ot_b=$__ot_e
  if declare -F "ot_desc_$__ot_s" > /dev/null; then __ot_d=$("ot_desc_$__ot_s" "$@" 2> /dev/null) || __ot_d=""; fi
  local -a __ot_w=(); read -r -a __ot_w <<< "$__ot_d" || true
  ot_put "{\"k\":\"stage\",\"s\":\"${__ot_s//[^A-Za-z0-9_]/_}\",\"b\":$__ot_b,\"e\":$__ot_e$(ot_kv "exit=$__ot_rc" "${__ot_w[@]}")}"
  return $__ot_rc
}

# The gh wrapper (install writes it with the real gh's path in place of @REAL@).
ot_wrapper() {
  cat <<'EOF'
#!/usr/bin/env bash
# tools/oma_timing.sh: times this call of gh and runs the real one unchanged
real='@REAL@'
[[ -n ${OT_FILE:-} && -w ${OT_FILE:-/nonexistent} ]] || exec "$real" "$@"
ms() { local t=${EPOCHREALTIME:-}; t=${t//[!0-9]/}; if [[ $t =~ ^[0-9]{16}$ ]]; then printf '%s' "${t:0:13}"; else date +%s%3N; fi; }
# gh's standard error goes on to ours as it comes, through tee whose OUTPUT is our own fd 2 (inherited, never reopened:
# a caller's log file is neither truncated nor rewritten) and whose one file is the pipe to tail, keeping its last 8 KB in
# a file next to OT_FILE (removed on exit) for the HTTP status and the rate-limit words: one pipeline, reaped below. Both
# ignore TERM, INT and HUP (timeout signals the whole process group), so the tail is always written; tee -p goes on
# passing standard error through if tail cannot write its file (the call is then recorded without a status); nothing of
# theirs reaches the caller's standard error but gh's own.
d=${OT_FILE%/*}; [[ $OT_FILE == */* ]] || d=.; tl="$d/gh-err.$$"
trap 'rm -f -- "$tl"' EXIT
exec {ew}> >({ trap '' TERM INT HUP; { tee -p /dev/fd/5 >&3; } 5>&1 | tail -c 8192 > "$tl"; } 3>&2 1>&2 2> /dev/null) || exec "$real" "$@"
rd=$!
# the real gh as a child (standard input passed on; SIGINT back to its default, which bash sets to ignored in a background
# child: install wrote the env call below when this runner's env can do it); a TERM, INT or HUP is passed on to it, and
# the wrapper waits again until gh itself has ended; the call is recorded with its status (143 ...) like any other
di=(@DI@)
t0=$(ms); "${di[@]}" "$real" "$@" 2>&$ew <&0 & pid=$!
exec {ew}>&-
sig=0
trap 'sig=1; kill -TERM "$pid" 2> /dev/null' TERM; trap 'sig=1; kill -INT "$pid" 2> /dev/null' INT; trap 'sig=1; kill -HUP "$pid" 2> /dev/null' HUP
while :; do sig=0; wait "$pid"; rc=$?; (( sig )) || break; done
trap - TERM INT HUP; t1=$(ms)
# (the pipeline ends when gh's standard error closes: reaped here, no polling)
# (127 = not a child of this shell here: then wait for it by polling, at most 2 s)
wait "$rd" 2> /dev/null; (( $? == 127 )) && for (( i = 0; i < 200; i++ )); do kill -0 "$rd" 2> /dev/null || break; sleep 0.01; done
# the call's kind: "api" and its path (no query; numbers and hashes -> N, owner/repository -> X, a file name -> F, at most
# 7 parts), else gh's first two words ("run list", "workflow run", "pr view")
kind=""; skip=0; api=0; path=""
for a in "$@"; do
  if (( skip )); then skip=0; continue; fi
  case $a in
    -X|--method|-f|-F|--field|--raw-field|-H|--header|-q|--jq|-t|--template|--input|--cache|-p|--preview|-R|--repo) skip=1; continue ;;
    -*) continue ;;
  esac
  if (( api )); then path=$a; break; fi
  kind+="${kind:+ }$a"; [[ $kind == api ]] && { api=1; continue; }
  [[ $kind == *" "* ]] && break
done
if (( api )) && [[ -n $path ]]; then
  path=${path%%\?*}; path=${path#/}; IFS=/ read -r -a parts <<< "$path"; out=""; i=0
  for x in "${parts[@]:0:7}"; do
    if [[ ${parts[0]} == repos ]] && (( i == 1 || i == 2 )); then x=X
    elif [[ $x =~ ^[0-9]+$ || $x =~ ^[0-9a-f]{7,40}$ ]]; then x=N
    elif [[ $x == *.* ]]; then x=F; fi
    out+="${out:+/}$x"; i=$(( i + 1 ))
  done
  kind="api $out"
fi
kind=${kind:0:80}; kind=${kind//[^A-Za-z0-9 ._\/-]/_}
st=0; lim=0
if [[ -s $tl ]]; then
  st=$(grep -aoE 'HTTP [0-9]{3}' -- "$tl" | tail -n 1 | cut -c6-); [[ $st =~ ^[0-9]{3}$ ]] || st=0
  grep -aqiE 'secondary rate limit' -- "$tl" && lim=2; (( lim )) || ! grep -aqiE 'rate limit' -- "$tl" || lim=1
fi
[[ $t0 =~ ^[0-9]{13}$ && $t1 =~ ^[0-9]{13}$ ]] || exit $rc
(( t1 >= t0 )) || t1=$t0   # (a clock stepped back: zero, never negative)
# the size caps (tools/oma_timing.sh ot_room): past 4 MB only a call that failed, hit a limit or took 2 s or more; past
# 8 MB none (and the summary says it was cut)
soft=4194304; hard=8388608
[[ ${OT_MAX_BYTES:-} =~ ^[0-9]{1,10}$ ]] && soft=$((10#$OT_MAX_BYTES)); [[ ${OT_HARD_BYTES:-} =~ ^[0-9]{1,10}$ ]] && hard=$((10#$OT_HARD_BYTES))
sz=$(stat -c %s -- "$OT_FILE" 2>/dev/null || echo 0)
if (( sz > hard || ( sz > soft && rc == 0 && lim == 0 && t1 - t0 < 2000 ) )); then : > "$OT_FILE.cut" 2> /dev/null; exit $rc; fi
printf '{"k":"gh","c":"%s","b":%s,"e":%s,"rc":%s,"http":%s,"lim":%s}\n' "$kind" "$t0" "$t1" "$rc" "$((10#$st))" "$lim" >> "$OT_FILE" 2>/dev/null
exit $rc
EOF
}

ot_rate() {  # $1 begin|end: the token's rate limits now (not counted against the primary limits; OT_RATE=0: not read)
  [[ ${OT_RATE:-1} != 0 && -n ${GH_TOKEN:-} ]] || return 0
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
    local di=""; env --default-signal=INT true 2> /dev/null && di="env --default-signal=INT"   # (probed once, here)
    ot_wrapper | sed -e "s|@REAL@|${real//|/}|" -e "s|@DI@|$di|" > "$dir/bin/gh" && chmod +x "$dir/bin/gh" && printf '%s\n' "$dir/bin" >> "$GITHUB_PATH"
    printf 'OT_REAL_GH=%s\n' "$real" >> "$GITHUB_ENV"; export OT_REAL_GH=$real
  fi
  printf 'OT_FILE=%s\n' "$OT_FILE" >> "$GITHUB_ENV"
  # the job's start: $RUNNER_TEMP/ot-job-start (ms, written by the job's first step), else now
  start=$(head -c 20 -- "$RUNNER_TEMP/ot-job-start" 2>/dev/null)
  [[ $start =~ ^[0-9]{13}$ ]] || start=$(ot_ms)
  # when its run was asked for: the queued_at input of a run this workflow started itself (epoch seconds), else unknown (0:
  # a schedule's or a push's run, whose request time the job cannot see without asking GitHub)
  local q=${OT_QUEUED_AT:-0}
  [[ $q =~ ^[0-9]{9,11}$ ]] || q=0
  ot_put "{\"k\":\"job\",\"queued\":$((10#$q * 1000)),\"start\":$start$(ot_kv "job=$job" "run=${GITHUB_RUN_ID:-0}" "att=${GITHUB_RUN_ATTEMPT:-0}" "ev=${GITHUB_EVENT_NAME:-}" "runner=${RUNNER_ENVIRONMENT:-}" "os=${RUNNER_OS:-}")}"
  ot_rate begin
  echo "timing: on ($OT_FILE)" >&2
}

ot_send() {  # the summary in the job's log, and the one request; always exits 0
  [[ -n ${OT_FILE:-} && -s ${OT_FILE:-/nonexistent} ]] || { echo "timing: nothing recorded" >&2; return 0; }
  ot_rate end
  local body="$OT_FILE.send.json" now; now=$(ot_ms)
  # the stages and job lines, the rate snapshots, failed or slow (>= 2 s) gh calls, and per-kind gh counts and times
  local cut=0; [[ -e $OT_FILE.cut ]] && cut=1
  jq -cs --argjson now "$now" --argjson cut "$cut" '
    (map(select(.k == "gh"))) as $gh
    | (map(select(.k == "stage"))) as $all | ($all | length) as $n
    # over 4,000 stage lines: every stage name keeps its last lines in proportion to its count, at least 50 (so a rare
    # stage such as main_clone is never lost to a frequent one), and the summary says how many were dropped
    | (if $n <= 4000 then $all
       else [$all | group_by(.s)[] | .[-([length, ([50, (4000 * length / $n | floor)] | max)] | min):][]] | sort_by(.b) end) as $kept
    # every stage: its count, total, longest and a histogram of its durations (ms <= each edge of $E, then over), from ALL its
    # lines, before any sampling: the collector reads these (the kept lines are examples)
    | [10, 20, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000, 200000, 500000, 1000000, 2000000, 5000000] as $E
    | ($all | group_by(.s) | map((map([0, .e - .b] | max)) as $d
        | {s: .[0].s, n: ($d | length), ms: ($d | add), max: ($d | max),
           h: (reduce $d[] as $x ([range(0; ($E | length) + 1) | 0]; .[[$E[] | select(. < $x)] | length] += 1))})) as $stats
    | {v: 1, sent: $now, truncated: ($cut + (if ($kept | length) < $n then 2 else 0 end)), dropped: ($n - ($kept | length)),
       stage_stats: $stats,
       job: (map(select(.k == "job")) | first // {}),
       stages: $kept,
       rate: map(select(.k == "rate")),
       gh_slow: ($gh | map(select(.rc != 0 or .lim > 0 or (.e - .b) >= 2000)) | .[-300:]),
       gh: ($gh | group_by(.c) | map({c: .[0].c, n: length, ms: (map(.e - .b) | add), max: (map(.e - .b) | max),
             fail: (map(select(.rc != 0)) | length), lim: (map(select(.lim > 0)) | length)}))}' "$OT_FILE" > "$body" 2>/dev/null \
    || { echo "timing: could not summarise $OT_FILE" >&2; return 0; }
  jq -r '"timing: " + ([.stage_stats[] | "\(.s) \(.n)x \(.ms / 1000 | floor)s"] | join(", "))
         + (if .truncated % 2 == 1 then " (cut at the size cap)" else "" end)
         + (if .dropped > 0 then " (\(.dropped) stage lines sampled out of the summary)" else "" end)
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
            f="$OT_FILE.step.${n//[^A-Za-z0-9_]/_}"; b=$(cat -- "$f" 2>/dev/null); rm -f -- "$f"; e=$(ot_ms); [[ $b =~ ^[0-9]{13}$ ]] && (( b <= e )) || b=$e
            ot_put "{\"k\":\"stage\",\"s\":\"${n//[^A-Za-z0-9_]/_}\",\"b\":$b,\"e\":$e$(ot_kv "$@")}"
          fi ;;
    send) ot_send ;;
    *) echo "usage: tools/oma_timing.sh install JOB | mark NAME begin|end [k=v ...] | send" >&2 ;;
  esac
  exit 0
fi
