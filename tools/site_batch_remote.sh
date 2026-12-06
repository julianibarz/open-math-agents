# shellcheck shell=bash disable=SC2034,SC2153,SC2154  # (sourced by tools/site_batch.sh: its globals, set and read there)
# The claim's checks on the remote checking server (tools/leanfast.py), for tools/site_batch.sh: sourced by it only
# when SITE_REMOTE_WAVES=1 and LEANFAST_URL, LEANFAST_KEY_ID and LEANFAST_SECRET are all set (its "remote" section says
# what the modes mean). It decides what it can and leaves the rest undecided for the checks here (run_phases), so every
# invariant after the checks (filing order, prerequisites, credit holds, the claim's lease, the push) is the same code.
#
# Rounds: every file that can be checked now is sent in ONE POST (no statements -> reductions -> proofs barrier): a file
# whose prerequisite is not in the claim, or is on main already, on main as it is (the first round: the claim's START;
# later rounds: the last landing). A file whose prerequisite is in the claim and not landed yet: SITE_REMOTE_ACCEPT=land,
# sent in a later round, once that prerequisite has landed in a wave; check, checked here (the phase flow, as before).
# Waves (land): every BATCH_WAVE_SECONDS (150) while verdicts come, and when nothing is in flight, the files accepted so
# far land (land_accepted: the same plan, push and refusal rules) and the decided files are reported (report_wave).
# Verdicts (each needs env_commit, the main the server checked against, to contain the commit the file was sent on:
# else it is checked again, keeping its place):
#   rejected (a genuine Lean error)  final
#   accepted                        land: a new file lands (a shorter proof replacing one, or a file whose prerequisite
#                                   was not on the commit it was sent on, is checked here); check: checked here
#   fault, timed_out                the second-try rule (tools/site_batch.sh "Second tries"): the first goes back with
#                                   "slow" (no try used), a second one is rejected, saying so; never re-run alone here
#   fault, lint                     checked here (the official lint's reason goes to the author)
#   other fault                     defer: back to the queue, no try used, for a week at most (block); local: here
#   no verdict (unreachable, 429, the deadline, the batch cancelled)  back to the queue, keeping its place, no try used
# Env: SITE_REMOTE_TRY_TIMEOUT (1800, 60..3600), SITE_REMOTE_LEASE (900, 60..7200), BATCH_WAVE_SECONDS (150),
# SITE_REMOTE_TAIL (600: no wait for verdicts closer than this to the run's deadline), SITE_REMOTE_WAIT_MAX (the longest
# wait for the verdicts: land 5400, then the files go back; check 300, then they are checked here), SITE_REMOTE_LOST_SECONDS (600: the server unanswered this long, the claim's
# files in flight go back), SITE_REMOTE_429_TRIES (3).

r_num() {  # $1 value, $2 default, $3 min, $4 max
  local v=$1; [[ $v =~ ^[0-9]{1,7}$ ]] || v=$2; v=$(( 10#$v )); (( v < $3 )) && v=$3; (( v > $4 )) && v=$4; echo "$v"
}
declare -gA RSTATE=() RBASE=() LOCAL=() BYID=() RAFTER=() RDONE=(); declare -ga RB=()

# r_ready <index>: 0 when the file can be sent now; may decide it (LOCAL in check mode, rejected after its prerequisite)
r_ready() {
  local i=$1 pre j
  [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${RSTATE[$i]:-} && -z ${LOCAL[$i]:-} ]] || return 1
  pre=$(prerequisite_of "${PATHS[$i]}") || return 0
  j=$(index_of "$pre") || return 0
  [[ $j != "$i" && -z ${LANDED_AT[$j]:-} ]] || return 0   # its prerequisite landed (here or earlier): on main now
  if [[ ${VERDICT[$j]} == rejected ]]; then   # (rejected as already on main: there, so this file can be checked)
    on_tree "$START" "$pre" && return 0
    VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this claim was rejected"; return 1
  fi
  [[ $r_acc == land ]] || { LOCAL[$i]=1; return 1; }   # (check: the phase flow, here, puts it on its prerequisite)
  return 1   # waits for its prerequisite to land in a wave (or goes back with it: defer_dependents)
}
# r_waits: 0 when an undecided file waits for an accepted prerequisite to land (a wave would let it be sent)
r_waits() {
  local i j pre
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${RSTATE[$i]:-} && -z ${LOCAL[$i]:-} ]] || continue
    pre=$(prerequisite_of "${PATHS[$i]}") || continue
    j=$(index_of "$pre") || continue
    [[ ${VERDICT[$j]} == accepted && -z ${LANDED_AT[$j]:-} ]] && return 0
  done
  return 1
}
r_inflight() { local i n=0; for (( i = 0; i < N; i++ )); do [[ ${RSTATE[$i]:-} == sent && -z ${VERDICT[$i]} ]] && n=$(( n + 1 )); done; echo "$n"; }
r_unlanded() { local i n=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && n=$(( n + 1 )); done; echo "$n"; }
r_back() {  # $1 reason, then indexes: back to the queue, keeping their place, no try used
  local why=$1 i; shift
  for i; do [[ -z ${VERDICT[$i]} ]] && keep_place "$i" "$why"; done
}

# r_submit <base commit> <index>...: one POST for the round (retried with the same client_batch_id: never queued twice)
r_submit() {
  local base=$1 cbid="$CLAIM-r$r_round" man="$BC/rf/manifest.$r_round" i out st ra bid t=0 sent=() o; shift
  mkdir -p "$BC/rf"; : > "$man"
  for i; do
    if ! "${G[@]}" cat-file blob "${BLOB[$i]}" > "$BC/rf/$i.lean" 2>/dev/null; then keep_place "$i" "the file could not be read to send it: tried again"; continue; fi
    o=${AT_MS[$i]}; [[ $o =~ ^[1-9][0-9]{9,14}$ ]] || o=$(date +%s%3N)   # order: receipt time (ms) * 1000 + seq mod 1000
    printf 's%s\t%s\t%s\t%s\n' "${SEQ[$i]}" "${PATHS[$i]}" "$(( o * 1000 + SEQ[i] % 1000 ))" "$BC/rf/$i.lean" >> "$man"
    sent+=("$i")
  done
  (( ${#sent[@]} )) || return 0
  while :; do
    out=$("${LF[@]}" submit "$man" --commit "$base" --client-batch-id "$cbid" --try-timeout "$r_try" --lease "$r_lease" 2>/dev/null) || out=""
    st=$(jq -r '.status // 0' <<< "$out" 2>/dev/null) || st=0
    case $st in
      200|202)
        bid=$(jq -r '.body.batch_id // empty' <<< "$out" 2>/dev/null)
        [[ $bid =~ ^[A-Za-z0-9_-]{1,80}$ ]] || { r_back "the checking server's answer had no batch: tried again" "${sent[@]}"; return 1; }
        break ;;
      429)
        ra=$(jq -r '.retry_after // .body.retry_after_s // 60 | numbers' <<< "$out" 2>/dev/null); [[ $ra =~ ^[0-9]+$ ]] || ra=60
        t=$(( t + 1 ))
        if (( t < r_429 )) && time_left $(( ra + r_try + r_tail )); then
          log "the checking server's queue is full ($(jq -c '.body | {queued_all, limit}' <<< "$out" 2>/dev/null)): again in ${ra}s"
          sleep "$(( ra > 300 ? 300 : ra ))"; continue
        fi
        for i in "${sent[@]}"; do keep_place "$i" "the checking server's queue is full: tried again" "$(( ra < 300 ? 300 : ra ))"; done
        log "round $r_round: the checking server's queue stayed full: ${#sent[@]} files back to the queue"; return 1 ;;
      400|413)
        log "error: the checking server refused round $r_round (HTTP $st): $(jq -c '.body' <<< "$out" 2>/dev/null | cut -c1-200)"
        for i in "${sent[@]}"; do block "$i" "the checking server refused to check it (HTTP $st): tried again" 900; done; return 1 ;;
      *)
        t=$(( t + 1 ))
        if (( t < 3 )); then sleep $(( 5 * t )); continue; fi
        log "round $r_round: the checking server did not take the files (HTTP $st: $(jq -c '.body' <<< "$out" 2>/dev/null | cut -c1-160))"
        r_back "the checking server did not answer (HTTP $st): tried again" "${sent[@]}"; return 1 ;;
    esac
  done
  for i in "${sent[@]}"; do RSTATE[$i]=sent; RBASE[$i]=$base; BYID[s${SEQ[$i]}]=$i; done
  RB+=("$bid"); RAFTER[$bid]=0; printf '%s\n' "$bid" >> "$BC/remote.batches"; checked=1
  log "round $r_round: ${#sent[@]} files sent to the checking server at once (batch $bid, on ${base:0:12}$(jq -r 'if .body.duplicate then ", the same batch again" else "" end' <<< "$out" 2>/dev/null))"
}

# r_env_ok <env_commit> <base>: the server's main contains the commit the file was sent on
r_env_ok() {
  [[ $1 =~ ^[0-9a-f]{40}$ ]] || return 1
  if ! "${G[@]}" cat-file -e "$1^{commit}" 2>/dev/null; then
    "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/remote-env" 2>/dev/null || return 1
  fi
  "${G[@]}" merge-base --is-ancestor "$2" "$1" 2>/dev/null
}
# r_pre_on_base <index>: its prerequisite (if any) was on the commit it was sent on (landing it never skips filing order)
r_pre_on_base() {
  local pre j
  pre=$(prerequisite_of "${PATHS[$1]}") || return 0
  if j=$(index_of "$pre") && [[ -n ${LANDED_AT[$j]:-} ]]; then return 0; fi
  on_tree "${RBASE[$1]}" "$pre"
}
# r_verdict <index>: the server's result ($BC/v.<index>.json) as this claim's verdict (or LOCAL: checked here)
r_verdict() {
  local i=$1 f="$BC/v.$1.json" v reason to ec err
  v=$(jq -r '.verdict // "none"' "$f" 2>/dev/null) || v=none
  reason=$(jq -r '.reason // ""' "$f" 2>/dev/null | tr '\n' ' ' | sed 's/ *$//' | cut -c1-240)
  to=$(jq -r '.timed_out == true' "$f" 2>/dev/null)
  ec=$(jq -r '.env_commit // ""' "$f" 2>/dev/null)
  log "${PATHS[$i]} (receipt ${SEQ[$i]}): checking server: $v $reason (attempt $(jq -r '.attempt // "?"' "$f" 2>/dev/null), env ${ec:0:12})"
  if [[ ( $v == accepted || $v == rejected ) && -z $ec ]]; then   # (a server that does not say: bounded, a week at most)
    block "$i" "the checking server did not say which main it checked against: tried again" 900; return
  fi
  if [[ $v == accepted || $v == rejected ]] && ! r_env_ok "$ec" "${RBASE[$i]}"; then
    keep_place "$i" "the checking server checked it against an older main than this claim needs (${ec:-none}): checked again"; return
  fi
  case $v in
    rejected)
      err=$(jq -r '.log // ""' "$f" 2>/dev/null | grep -m1 -E ':[0-9]+:[0-9]+: error' | cut -c1-200)
      VERDICT[$i]=rejected; REASON[$i]=$(printf '%s' "${reason:-Lean error}${err:+: $err}" | tr '\n' ' ' | cut -c1-300) ;;
    accepted)
      if [[ $r_acc == land && ${STATUS[$i]} == A ]] && r_pre_on_base "$i"; then VERDICT[$i]=accepted; REASON[$i]=""
      else LOCAL[$i]=1; fi ;;
    *)
      if [[ $to == true ]]; then   # the second-try rule, as a timeout here
        if (( SLOW[i] == 0 )); then
          keep_place "$i" "second try: a check ran over its time limit; it is checked once more in a later batch" "$second_retry"; SLOWREP[$i]=1
        else
          VERDICT[$i]=rejected
          REASON[$i]=$(printf '%s' "timeout: checked again, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; make it faster and send it again ($reason)" | cut -c1-300)
        fi
      elif [[ $reason == "lint: "* || ( $v == fault && $r_fault == local ) ]]; then LOCAL[$i]=1
      elif [[ $v == fault ]]; then block "$i" "the checking server could not check it ($reason): tried again" 900
      else keep_place "$i" "its check on the checking server ended without a verdict ($reason): tried again"; fi ;;
  esac
}
# r_poll: one long-poll of each open batch; its results recorded
r_poll() {
  local b out st w=20 open=() ev id i nxt
  for b in "${RB[@]}"; do [[ -n ${RDONE[$b]:-} ]] || open+=("$b"); done
  (( ${#open[@]} > 1 )) && w=5
  (( ${#open[@]} )) || { sleep 2; return; }
  for b in "${open[@]}"; do
    out=$("${LF[@]}" events "$b" "${RAFTER[$b]}" "$w" 2>/dev/null) || out=""
    st=$(jq -r '.status // 0' <<< "$out" 2>/dev/null) || st=0
    if [[ $st != 200 ]]; then log "the checking server's events (batch $b): HTTP $st"; sleep 5; continue; fi
    r_heard=$(date +%s)
    while IFS=$'\t' read -r id ev; do
      i=${BYID[$id]:-}
      [[ -n $i && ${RSTATE[$i]:-} == sent ]] || continue
      RSTATE[$i]=got
      [[ -z ${VERDICT[$i]} ]] || continue   # (decided meanwhile: it went back with its prerequisite)
      base64 -d <<< "$ev" > "$BC/v.$i.json" 2>/dev/null || echo '{"verdict":"none","reason":"unreadable result"}' > "$BC/v.$i.json"
      r_verdict "$i"
    done < <(jq -r '.body.events[]? | select(.type == "job.done" or .type == "job.failed") | [(.data.id // "" | tostring), ((.data.result // {}) | tojson | @base64)] | @tsv' <<< "$out" 2>/dev/null)
    nxt=$(jq -r '.body.next_after // empty | numbers' <<< "$out" 2>/dev/null); [[ $nxt =~ ^[0-9]+$ ]] && RAFTER[$b]=$nxt
    [[ $(jq -r '.body.batch_done == true' <<< "$out" 2>/dev/null) == true ]] && RDONE[$b]=1
  done
}
r_wave() {
  log "wave: landing $(r_unlanded) accepted files"
  land_accepted; report_wave; defer_dependents; r_last_wave=$(date +%s)
}

remote_checks() {
  local i todo start now n why=""
  if (( ! second_try_ok )); then log "the site gives no slow/attempts counts: this claim is checked here"; return 0; fi
  r_try=$(r_num "${SITE_REMOTE_TRY_TIMEOUT:-}" 1800 60 3600); r_lease=$(r_num "${SITE_REMOTE_LEASE:-}" 900 60 7200)
  r_wave_s=$(r_num "${BATCH_WAVE_SECONDS:-}" 150 1 86400); r_tail=$(r_num "${SITE_REMOTE_TAIL:-}" 600 0 86400)
  r_lost=$(r_num "${SITE_REMOTE_LOST_SECONDS:-}" 600 30 86400); r_429=$(r_num "${SITE_REMOTE_429_TRIES:-}" 3 1 10)
  r_acc=${SITE_REMOTE_ACCEPT:-check}; [[ $r_acc == land ]] || r_acc=check
  # (check: the server only rejects early, so its stragglers are not waited for long: they are checked here)
  if [[ $r_acc == check ]]; then r_wait=$(r_num "${SITE_REMOTE_WAIT_MAX:-}" 300 1 86400); else r_wait=$(r_num "${SITE_REMOTE_WAIT_MAX:-}" 5400 1 86400); fi
  r_fault=${SITE_REMOTE_FAULT:-defer}; [[ $r_fault == local ]] || r_fault=defer
  r_round=0; start=$(date +%s); r_heard=$start; r_last_wave=$start
  log "checking server: accepted files $([[ $r_acc == land ]] && echo land || echo "are checked here too"), faults $r_fault, $r_try s a try"
  while :; do
    defer_dependents
    todo=(); for (( i = 0; i < N; i++ )); do r_ready "$i" && todo+=("$i"); done
    if (( ${#todo[@]} )); then
      if time_left $(( r_try + r_tail )); then r_round=$(( r_round + 1 )); r_submit "${MERGED:-$START}" "${todo[@]}"
      else r_back "the run's deadline is too near to send it to the checking server: tried again" "${todo[@]}"; fi
    fi
    n=$(r_inflight); now=$(date +%s)
    if (( n == 0 )); then
      if [[ $r_acc == land && -z $stop ]] && (( ! lapsed && $(r_unlanded) > 0 )) && r_waits; then r_wave; continue; fi
      break
    fi
    if ! time_left "$r_tail"; then why=deadline; log "the run's deadline: $n files still on the checking server go back"; break; fi
    if (( now - r_heard > r_lost )); then why=lost; log "the checking server has not answered for $(( now - r_heard ))s: $n files left"; break; fi
    if (( now - start > r_wait )); then why="wait"; log "no verdict for $n files within ${r_wait}s: left"; break; fi
    r_poll
    if [[ $r_acc == land ]] && (( $(r_unlanded) > 0 && $(date +%s) - r_last_wave >= r_wave_s )); then r_wave; fi
  done
  for (( i = 0; i < N; i++ )); do   # in flight (check, not at the deadline: checked here) or never sent: back, keeping their place
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${LOCAL[$i]:-} ]] || continue
    if [[ ${RSTATE[$i]:-} == sent && $r_acc == check && $why != deadline ]]; then LOCAL[$i]=1
    elif [[ ${RSTATE[$i]:-} == sent ]]; then keep_place "$i" "no verdict from the checking server in this run: tried again"
    else keep_place "$i" "not checked in this run: tried again"; fi
  done
  for i in "${RB[@]}"; do [[ -n ${RDONE[$i]:-} ]] || "${LF[@]}" cancel "$i" > /dev/null 2>&1 || true; done   # (frees its queued jobs)
  rm -f "$BC/remote.batches"
  n=0; for (( i = 0; i < N; i++ )); do [[ -n ${LOCAL[$i]:-} && -z ${VERDICT[$i]} ]] && n=$(( n + 1 )); done
  log "checking server: $r_round rounds; $n files left to check here"
}
