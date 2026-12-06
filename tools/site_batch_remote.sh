# shellcheck shell=bash disable=SC2034,SC2153,SC2154  # (sourced by tools/site_batch.sh: its globals, set and read there)
# The claim's checks on the remote checking server (tools/leanfast.py), for tools/site_batch.sh: sourced by it only
# when SITE_REMOTE_WAVES=1 and LEANFAST_URL, LEANFAST_KEY_ID and LEANFAST_SECRET are all set (its "remote" section says
# what the modes mean). It decides what it can and leaves the rest undecided for the checks here (run_phases), so every
# invariant after the checks (filing order, prerequisites, credit holds, the claim's lease, the push) is the same code.
#
# Rounds: every file that can be checked now is sent at once (no statements -> reductions -> proofs barrier): a file
# whose prerequisite is not in the claim (on main, or a catalogue problem: plan() decides it at landing, as for a file
# checked here), or is in the claim and landed already, on main as it is (the first round: the claim's START; later
# rounds: the last landing). A file whose prerequisite is in the claim and not landed yet: SITE_REMOTE_ACCEPT=land, sent
# in a later round once that prerequisite has landed in a wave (a prerequisite checked here: the file is checked here
# too, after it); check, checked here (the phase flow, as before). A prerequisite in the claim that was rejected: the
# file is rejected, as plan() does ("its prerequisite ... was not merged"). These rules are applied until nothing
# changes (r_settle), so whole chains are decided at once.
# Room: a round is sent in parts that fit the server's room (GET /v1/capacity: room, limit_queued_all; never more than
# limit_queued_all or 500 files in one POST), each with its own client_batch_id (<claim>-r<round>-p<part>, so a retried
# POST never queues twice). Files that do not fit wait for room (polling what is in flight, or SITE_REMOTE_ROOM_SECONDS
# between capacity calls), up to SITE_REMOTE_WAIT_MAX and never past the run's deadline; a file never sent goes back,
# keeping its place, no try used.
# Waves (land): every BATCH_WAVE_SECONDS (150) while verdicts come, and when nothing is in flight, the files accepted so
# far land (land_accepted: the same plan, push and refusal rules) and the decided files are reported (report_wave).
# Verdicts (each needs env_commit, the main the server checked against, to contain the commit the file was sent on:
# else it is checked again, bounded by the week rule, block):
#   rejected (a genuine Lean error)  final
#   accepted                        land: a new file lands if the result shows the parity checks (parity "reviewed",
#                                   checks with guard and axioms, or compile for a statement) and no sorry in its log
#                                   or reason, and only while its prerequisites' blobs on main are those at env_commit
#                                   (plan: r_ctx_same); else (a shorter proof replacing one, no parity, a sorry) it is
#                                   checked here; check: checked here
#   fault, timed_out in phase lean  the second-try rule (tools/site_batch.sh "Second tries"): the first goes back with
#                                   "slow" (no try used), a second one is rejected, saying so; never re-run alone here
#   fault, timed_out otherwise      (build, lint, shortest, a lock wait, the gateway's "job"): the server's doing:
#                                   SITE_REMOTE_FAULT defer: back, no try used, a week at most (block); local: here
#   fault, lint                     checked here (the official lint's reason goes to the author)
#   other fault                     defer: back to the queue, no try used, for a week at most (block); local: here
#   no verdict (unreachable, 429, the deadline, the batch cancelled, lost or ended without its result)  back to the
#                                   queue, keeping its place, no try used
# The server failing before anything of the claim was sent (POST refused, unreachable, its queue staying full): the
# files go back (no try used) and the run exits 7 (tools/site_lane.sh waits SITE_LANE_ERROR_SECONDS, tools/batch_pr.sh
# ends its site pass), never 6 (claimed again at once). SITE_REMOTE_FAULT=local: they are checked here instead.
# Leases: each server batch has lease_s (SITE_REMOTE_LEASE), renewed at least every lease_s / 3 by the claim's renewal
# loop (tools/site_batch.sh) and by every event poll; the batches still open are cancelled at the end and on any exit
# (r_cancel_all, from the EXIT trap; DELETE tried 3 times, a failure logged).
# Env: SITE_REMOTE_TRY_TIMEOUT (1800, 60..3600), SITE_REMOTE_LEASE (900, 60..7200), BATCH_WAVE_SECONDS (150),
# SITE_REMOTE_TAIL (600: no wait for verdicts closer than this to the run's deadline), SITE_REMOTE_WAIT_MAX (the longest
# wait for the verdicts: land 5400, then the files go back; check 300, then they are checked here),
# SITE_REMOTE_LOST_SECONDS (600: the server unanswered for this long while polling, waves and waits not counted, the
# claim's files in flight go back), SITE_REMOTE_429_TRIES (3: POSTs refused with 429 in a row although the capacity
# showed room), SITE_REMOTE_ROOM_SECONDS (30, 1..600: the pause between capacity calls while nothing is in flight).

r_num() {  # $1 value, $2 default, $3 min, $4 max
  local v=$1; [[ $v =~ ^[0-9]{1,7}$ ]] || v=$2; v=$(( 10#$v )); (( v < $3 )) && v=$3; (( v > $4 )) && v=$4; echo "$v"
}
r_ra() { r_num "${1:-}" 60 5 600; }   # a Retry-After, clamped to 5..600 s
declare -gA RSTATE=() RBASE=() RBAT=() LOCAL=() BYID=() RAFTER=() RDONE=(); declare -ga RB=() R_TODO=()
r_backoff=0; r_silent=0; r_limit=120; r_room=""

# r_ready <index>: 0 when the file can be sent now; may decide it (LOCAL: checked here; rejected: plan()'s rule)
r_ready() {
  local i=$1 pre j
  [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${RSTATE[$i]:-} && -z ${LOCAL[$i]:-} ]] || return 1
  pre=$(prerequisite_of "${PATHS[$i]}") || return 0
  j=$(index_of "$pre") || return 0   # (not in the claim: on main or a catalogue problem; plan() decides at landing)
  [[ $j != "$i" && -z ${LANDED_AT[$j]:-} ]] || return 0   # its prerequisite landed (here or earlier): on main now
  if [[ ${VERDICT[$j]} == rejected ]]; then   # (plan(): a prerequisite in the claim that is not merged)
    VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this claim was not merged"; return 1
  fi
  # (check: the phase flow, here, puts it on its prerequisite; land: a prerequisite checked here, so is this file)
  if [[ $r_acc != land || -n ${LOCAL[$j]:-} ]]; then LOCAL[$i]=1; fi
  return 1   # (land: waits for its prerequisite to land in a wave, or goes back with it: defer_dependents)
}
# r_settle: the readiness rules and defer_dependents until nothing changes (a chain decided whole, in any index order);
# R_TODO: the indexes that can be sent now (not printed: a subshell would lose the decisions)
r_settle() {
  local k pass before after
  for (( pass = 0; pass <= N; pass++ )); do
    defer_dependents
    before=""; after=""
    for (( k = 0; k < N; k++ )); do before+="${VERDICT[$k]}${LOCAL[$k]:-}|"; done
    for (( k = 0; k < N; k++ )); do r_ready "$k" > /dev/null; done
    for (( k = 0; k < N; k++ )); do after+="${VERDICT[$k]}${LOCAL[$k]:-}|"; done
    [[ $before != "$after" ]] || break
  done
  R_TODO=(); for (( k = 0; k < N; k++ )); do r_ready "$k" && R_TODO+=("$k"); done
}
# r_waits: 0 when an undecided file waits for an accepted prerequisite to land (a wave would let it be sent)
r_waits() {
  local k j pre
  for (( k = 0; k < N; k++ )); do
    [[ -z ${VERDICT[$k]} && -z ${WAIT[$k]:-} && -z ${RSTATE[$k]:-} && -z ${LOCAL[$k]:-} ]] || continue
    pre=$(prerequisite_of "${PATHS[$k]}") || continue
    j=$(index_of "$pre") || continue
    [[ ${VERDICT[$j]} == accepted && -z ${LANDED_AT[$j]:-} ]] && return 0
  done
  return 1
}
r_inflight() { local k n=0; for (( k = 0; k < N; k++ )); do [[ ${RSTATE[$k]:-} == sent && -z ${VERDICT[$k]} ]] && n=$(( n + 1 )); done; echo "$n"; }
r_unlanded() { local k n=0; for (( k = 0; k < N; k++ )); do [[ ${VERDICT[$k]} == accepted && -z ${LANDED_AT[$k]:-} ]] && n=$(( n + 1 )); done; echo "$n"; }
r_back() {  # $1 reason, then indexes: back to the queue, keeping their place, no try used
  local why=$1 k; shift
  for k; do [[ -z ${VERDICT[$k]} ]] && keep_place "$k" "$why"; done
}
# r_infra <reason> <index>...: the server failed them (not the author's doing): SITE_REMOTE_FAULT=local, checked here;
# else back to the queue, no try used, for a week at most (block); logged
r_infra() {
  local why=$1 k; shift
  log "checking server: $# files not checked there ($why)"
  for k; do
    [[ -z ${VERDICT[$k]} ]] || continue
    if [[ $r_fault == local ]]; then LOCAL[$k]=1; else block "$k" "$why" 900; fi
  done
}
r_ok() { r_silent=0; }   # (any answer from the server: the liveness clock starts again)

# r_cap: the server's room and limit (r_room, r_limit); 1 when it did not answer
r_cap() {
  local out
  out=$("${LF[@]}" capacity 2>/dev/null) || out=""
  [[ $(jq -r '.status // 0' <<< "$out" 2>/dev/null) == 200 ]] || return 1
  r_ok
  r_room=$(jq -r '.body.room // empty | numbers | floor' <<< "$out" 2>/dev/null)
  local l; l=$(jq -r '.body.limit_queued_all // empty | numbers | floor' <<< "$out" 2>/dev/null)
  [[ $l =~ ^[0-9]+$ ]] && (( l > 0 )) && r_limit=$l
  [[ $r_room =~ ^[0-9]+$ ]]
}

# r_post <base> <client batch id> <index>...: one POST (retried with the same client_batch_id on no answer or a server
# error: never queued twice); sets r_st (HTTP status), r_bid, r_ra (Retry-After, clamped), r_out
r_post() {
  local base=$1 cbid=$2 man="$BC/rf/manifest.$2" k o t=0; shift 2
  mkdir -p "$BC/rf"; : > "$man"
  for k; do
    o=${AT_MS[$k]}; [[ $o =~ ^[1-9][0-9]{9,14}$ ]] || o=$(date +%s%3N)   # order: receipt time (ms) * 1000 + seq mod 1000
    printf 's%s\t%s\t%s\t%s\n' "${SEQ[$k]}" "${PATHS[$k]}" "$(( o * 1000 + SEQ[k] % 1000 ))" "$BC/rf/$k.lean" >> "$man"
  done
  while :; do
    r_out=$("${LF[@]}" submit "$man" --commit "$base" --client-batch-id "$cbid" --try-timeout "$r_try" --lease "$r_lease" 2>/dev/null) || r_out=""
    r_st=$(jq -r '.status // 0' <<< "$r_out" 2>/dev/null) || r_st=0; [[ $r_st =~ ^[0-9]+$ ]] || r_st=0
    r_ra=$(r_ra "$(jq -r '.retry_after // .body.retry_after_s // empty | numbers | floor' <<< "$r_out" 2>/dev/null)")
    r_bid=$(jq -r '.body.batch_id // empty' <<< "$r_out" 2>/dev/null)
    (( r_st > 0 )) && r_ok
    if (( r_st == 0 || r_st >= 500 )) && (( ++t < 3 )); then sleep $(( 5 * t )); continue; fi
    return 0
  done
}

# r_submit <base commit> <index>...: the files sent, in receipt order, in parts that fit the server's room. Returns 0
# when all were sent or decided, 3 when some wait for room (left undecided and unsent), 1 when the server failed them
r_submit() {
  local base=$1 k part=0 size sent=() left=() chunk=() full=0; shift
  mkdir -p "$BC/rf"
  for k; do
    if ! "${G[@]}" cat-file blob "${BLOB[$k]}" > "$BC/rf/$k.lean" 2>/dev/null; then keep_place "$k" "the file could not be read to send it: tried again"; continue; fi
    left+=("$k")
  done
  (( ${#left[@]} )) || return 0
  r_round=$(( r_round + 1 ))
  while (( ${#left[@]} )); do
    if ! r_cap; then r_room=$r_limit; fi   # (no capacity answer: the POST's own 429 bounds it)
    if (( r_room <= 0 )); then log "round $r_round: the checking server has no room now: ${#left[@]} files wait"; return 3; fi
    size=${#left[@]}; (( size > r_room )) && size=$r_room; (( size > r_limit )) && size=$r_limit; (( size > 500 )) && size=500
    chunk=("${left[@]:0:size}"); part=$(( part + 1 ))
    r_post "$base" "$CLAIM-r$r_round-p$part" "${chunk[@]}"
    case $r_st in
      200|202)
        if [[ ! $r_bid =~ ^[A-Za-z0-9_-]{1,80}$ ]]; then
          r_backoff=1; r_infra "the checking server's answer had no batch: tried again" "${left[@]}"; return 1
        fi
        for k in "${chunk[@]}"; do RSTATE[$k]=sent; RBASE[$k]=$base; RBAT[$k]=$r_bid; BYID[s${SEQ[$k]}]=$k; done
        RB+=("$r_bid"); RAFTER[$r_bid]=0; printf '%s\n' "$r_bid" >> "$BC/remote.batches"; checked=1; full=0
        log "round $r_round part $part: ${#chunk[@]} files sent to the checking server at once (batch $r_bid, on ${base:0:12}$(jq -r 'if .body.duplicate then ", the same batch again" else "" end' <<< "$r_out" 2>/dev/null))"
        left=("${left[@]:size}") ;;
      429)
        full=$(( full + 1 ))
        if (( full < r_429 )) && time_left $(( r_ra + r_try + r_tail )); then
          log "the checking server's queue is full ($(jq -c '.body | {queued_all, limit}' <<< "$r_out" 2>/dev/null)): again in ${r_ra}s"
          sleep "$r_ra"; part=$(( part - 1 )); continue
        fi
        for k in "${left[@]}"; do keep_place "$k" "the checking server's queue is full: tried again" "$(( r_ra < 300 ? 300 : r_ra ))"; done
        r_backoff=1; log "round $r_round: the checking server's queue stayed full: ${#left[@]} files back to the queue"; return 1 ;;
      400|413)
        log "error: the checking server refused round $r_round part $part (HTTP $r_st): $(jq -c '.body' <<< "$r_out" 2>/dev/null | cut -c1-200)"
        r_infra "the checking server refused to check it (HTTP $r_st): tried again" "${chunk[@]}"
        left=("${left[@]:size}") ;;
      *)
        r_backoff=1
        r_infra "the checking server did not take the files (HTTP $r_st: $(jq -c '.body' <<< "$r_out" 2>/dev/null | cut -c1-160)): tried again" "${left[@]}"
        return 1 ;;
    esac
  done
  return 0
}

# r_env_ok <env_commit> <base>: 0 the server's main contains the commit the file was sent on; 1 it does not; 2 env_commit
# malformed or not fetchable
r_env_ok() {
  [[ $1 =~ ^[0-9a-f]{40}$ ]] || return 2
  if ! "${G[@]}" cat-file -e "$1^{commit}" 2>/dev/null; then
    "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/remote-env" 2>/dev/null
    "${G[@]}" cat-file -e "$1^{commit}" 2>/dev/null || return 2
  fi
  "${G[@]}" merge-base --is-ancestor "$2" "$1" 2>/dev/null
}
# r_blob <commit> <path>: the blob id of <path> in <commit>'s tree ("-" when absent); from the tree alone (ls-tree: never
# a blob fetch in the blob-less clone, as on_tree); 2 when the tree cannot be read
r_blob() {
  local o; o=$("${G[@]}" ls-tree "$1" -- "$2" 2>/dev/null) || return 2
  if [[ -z $o ]]; then echo -; else o=${o#* blob }; echo "${o%%$'\t'*}"; fi
}
# r_ctx_same <index> <main>: 0 when every prerequisite of the file (its chain up to its statement, as
# tools/proof_checkout.py materializes them) has on <main> the blob it had at the env_commit the server checked it
# against, and, for one that is not a file of this claim, also the blob it had on START (the main the claim's filing
# order was decided on: a statement that reached main after START, seen by the server, must not let a proof filed
# before it land: the next claim decides it, filed-early rule included); 1 one differs (A -> B -> A on main: the check
# holds for the statement it saw only); 3 one differs from START; 2 unreadable. By blob ids from the trees (ls-tree).
r_ctx_same() {
  local i=$1 live=$2 p=${PATHS[$1]} pre a b c
  while pre=$(prerequisite_of "$p"); do
    a=$(r_blob "${ENVC[$i]}" "$pre") || return 2; b=$(r_blob "$live" "$pre") || return 2
    [[ $a == "$b" ]] || return 1
    if ! index_of "$pre" > /dev/null; then c=$(r_blob "$START" "$pre") || return 2; [[ $a == "$c" ]] || return 3; fi
    p=$pre
  done
  return 0
}
# r_pre_on_base <index>: its prerequisite, when in the claim, landed (a wave): landing it never skips filing order (a
# prerequisite not in the claim is plan()'s to decide at landing, a catalogue problem's statement included)
r_pre_on_base() {
  local pre j
  pre=$(prerequisite_of "${PATHS[$1]}") || return 0
  j=$(index_of "$pre") || return 0
  [[ -n ${LANDED_AT[$j]:-} ]]
}
# r_parity <index>: the server's accept means check.sh's (lts-check parity, PARITY.md): parity "reviewed", the checks
# it ran (guard and axioms for a proof or reduction, compile for a statement), and no sorry in its log or reason
r_parity() {
  jq -e --arg p "${PATHS[$1]}" '(.parity == "reviewed")
    and ((.checks | type) == "array")
    and (if ($p | startswith("statements/")) then (.checks | index("compile")) != null
         else ((.checks | index("guard")) != null and (.checks | index("axioms")) != null) end)
    and ((((.log // "") | tostring) + " " + ((.reason // "") | tostring)) | test("sorry"; "i") | not)' "$BC/v.$1.json" > /dev/null 2>&1
}
# r_verdict <index>: the server's result ($BC/v.<index>.json) as this claim's verdict (or LOCAL: checked here)
r_verdict() {
  local i=$1 f="$BC/v.$1.json" v reason to ph ec err rc
  v=$(jq -r '.verdict // "none"' "$f" 2>/dev/null) || v=none
  reason=$(jq -r '.reason // ""' "$f" 2>/dev/null | tr '\n' ' ' | sed 's/ *$//' | cut -c1-240)
  to=$(jq -r '.timed_out == true' "$f" 2>/dev/null)
  ph=$(jq -r '.timeout_phase // "job" | tostring' "$f" 2>/dev/null)
  ec=$(jq -r '.env_commit // ""' "$f" 2>/dev/null)
  log "${PATHS[$i]} (receipt ${SEQ[$i]}): checking server: $v $reason (attempt $(jq -r '.attempt // "?"' "$f" 2>/dev/null), env ${ec:0:12})"
  if [[ $v == accepted || $v == rejected ]]; then   # (bounded, as every deferral that is the server's doing: block)
    r_env_ok "$ec" "${RBASE[$i]}"; rc=$?
    if (( rc == 2 )); then
      log "${PATHS[$i]}: the checking server's env_commit (${ec:-none}) is malformed or cannot be fetched"
      block "$i" "the checking server did not say which main it checked against (${ec:-none}): tried again" 900; return
    elif (( rc != 0 )); then
      block "$i" "the checking server checked it against an older main than this claim needs (${ec}): checked again" 900; return
    fi
  fi
  case $v in
    rejected)
      err=$(jq -r '.log // ""' "$f" 2>/dev/null | grep -m1 -E ':[0-9]+:[0-9]+: error' | cut -c1-200)
      VERDICT[$i]=rejected; REASON[$i]=$(printf '%s' "${reason:-Lean error}${err:+: $err}" | tr '\n' ' ' | cut -c1-300) ;;
    accepted)
      if [[ $r_acc == land && ${STATUS[$i]} == A ]] && r_pre_on_base "$i" && r_parity "$i"; then
        VERDICT[$i]=accepted; REASON[$i]=""; ENVC[$i]=$ec
      else
        [[ $r_acc == land ]] && ! r_parity "$i" && log "${PATHS[$i]}: the server's accept has no parity checks or mentions sorry: checked here"
        LOCAL[$i]=1
      fi ;;
    *)
      if [[ $to == true && $ph == lean && $reason != "timeout: waited over"* ]]; then   # the second-try rule, as a timeout here
        if (( SLOW[i] == 0 )); then
          keep_place "$i" "second try: a check ran over its time limit; it is checked once more in a later batch" "$second_retry"; SLOWREP[$i]=1
        else
          VERDICT[$i]=rejected
          REASON[$i]=$(printf '%s' "timeout: checked again, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; make it faster and send it again ($reason)" | cut -c1-300)
        fi
      elif [[ $to == true ]]; then   # (not Lean's time: a build, the lint, a lock wait, the gateway's own limit)
        if [[ $r_fault == local ]]; then LOCAL[$i]=1
        else block "$i" "the checking server ran out of time before its Lean check ended ($ph: $reason): tried again" 900; fi
      elif [[ $reason == "lint: "* || ( $v == fault && $r_fault == local ) ]]; then LOCAL[$i]=1
      elif [[ $v == fault ]]; then block "$i" "the checking server could not check it ($reason): tried again" 900
      else keep_place "$i" "its check on the checking server ended without a verdict ($reason): tried again"; fi ;;
  esac
}
# r_result <index> <base64 of its result JSON>: recorded and decided (an unreadable or empty result: no verdict)
r_result() {
  local i=$1
  RSTATE[$i]=got
  [[ -z ${VERDICT[$i]} ]] || return 0   # (decided meanwhile: it went back with its prerequisite)
  if [[ -z $2 ]] || ! base64 -d <<< "$2" > "$BC/v.$i.json" 2>/dev/null || ! jq -e 'type == "object"' "$BC/v.$i.json" > /dev/null 2>&1; then
    echo '{"verdict":"none","reason":"unreadable result"}' > "$BC/v.$i.json"
  fi
  r_verdict "$i"
}
# r_lost_batch <batch> <reason>: its files still in flight go back, keeping their place
r_lost_batch() {
  local k
  RDONE[$1]=1
  for (( k = 0; k < N; k++ )); do
    [[ ${RBAT[$k]:-} == "$1" && ${RSTATE[$k]:-} == sent ]] || continue
    RSTATE[$k]=got; [[ -z ${VERDICT[$k]} ]] && keep_place "$k" "$2"
  done
}
# r_reconcile <batch>: the batch ended (batch_done) with files of it still in flight: their results from GET
# /v1/batches/{id} (a job cancelled, or an event missed); a file without one goes back, keeping its place
r_reconcile() {
  local b=$1 out k id st res
  out=$("${LF[@]}" status "$b" 2>/dev/null) || out=""
  if [[ $(jq -r '.status // 0' <<< "$out" 2>/dev/null) == 200 ]]; then
    r_ok
    while IFS=$'\x1f' read -r id st res; do
      [[ $id =~ ^s[0-9]{1,12}$ ]] || continue
      k=${BYID[$id]:-}
      [[ -n $k && ${RBAT[$k]:-} == "$b" && ${RSTATE[$k]:-} == sent ]] || continue
      [[ ( $st == "done" || $st == "failed" ) && -n $res ]] || continue
      log "${PATHS[$k]}: its result read from the batch (no event for it)"
      r_result "$k" "$res"
    done < <(jq -r '.body.jobs[]? | [(.id // "" | tostring), (.state // "" | tostring),
                    (if (.result | type) == "object" and .result.verdict != null then (.result + {attempt: (.attempts // .result.attempt)} | tojson | @base64) else "" end)]
                  | join("\u001f")' <<< "$out" 2>/dev/null)
  fi
  r_lost_batch "$b" "the checking server ended its batch without a result for it: tried again"
}
# r_poll: one long-poll of each open batch; its results recorded
r_poll() {
  local b out st w=20 open=() id ev k nxt t0
  for b in "${RB[@]}"; do [[ -n ${RDONE[$b]:-} ]] || open+=("$b"); done
  (( ${#open[@]} > 1 )) && w=5
  (( ${#open[@]} )) || { sleep 2; return; }
  for b in "${open[@]}"; do
    t0=$(date +%s)
    out=$("${LF[@]}" events "$b" "${RAFTER[$b]}" "$w" 2>/dev/null) || out=""
    st=$(jq -r '.status // 0' <<< "$out" 2>/dev/null) || st=0
    if [[ $st == 404 ]]; then   # (the server no longer knows the batch: its files go back)
      r_ok; log "the checking server lost batch $b (HTTP 404)"
      r_lost_batch "$b" "the checking server lost its batch: tried again"; continue
    fi
    if [[ $st != 200 ]]; then
      log "the checking server's events (batch $b): HTTP $st"; sleep 5
      r_silent=$(( r_silent + $(date +%s) - t0 )); continue
    fi
    r_ok
    while IFS=$'\x1f' read -r id ev; do
      [[ $id =~ ^s[0-9]{1,12}$ ]] || continue
      k=${BYID[$id]:-}
      [[ -n $k && ${RSTATE[$k]:-} == sent ]] || continue
      r_result "$k" "$ev"
    done < <(jq -r '.body.events[]? | select(.type == "job.done" or .type == "job.failed")
                    | [(.data.id // "" | tostring), (if (.data.result | type) == "object" then (.data.result | tojson | @base64) else "" end)]
                    | join("\u001f")' <<< "$out" 2>/dev/null)
    nxt=$(jq -r '.body.next_after // empty | numbers' <<< "$out" 2>/dev/null); [[ $nxt =~ ^[0-9]+$ ]] && RAFTER[$b]=$nxt
    if [[ $(jq -r '.body.batch_done == true' <<< "$out" 2>/dev/null) == true ]]; then
      RDONE[$b]=1
      for (( k = 0; k < N; k++ )); do
        [[ ${RBAT[$k]:-} == "$b" && ${RSTATE[$k]:-} == sent ]] && { r_reconcile "$b"; break; }
      done
    fi
  done
}
r_wave() {
  log "wave: landing $(r_unlanded) accepted files"
  land_accepted; report_wave; defer_dependents; r_last_wave=$(date +%s)
}
# r_cancel_all: every batch of the claim not done is cancelled on the server (its queued and running jobs freed);
# DELETE tried 3 times, a failure logged (its lease ends it otherwise; the server not answering at all: the other
# batches are not tried, so an exit near the deadline is not held up). Also from the EXIT trap (die, a signal)
r_cancel_all() {
  local b t st ok down=0
  [[ -s $BC/remote.batches ]] || return 0
  while read -r b; do
    [[ $b =~ ^[A-Za-z0-9_-]{1,80}$ && -z ${RDONE[$b]:-} ]] || continue
    ok=0; st=0
    if (( ! down )); then
      for (( t = 1; t <= 3; t++ )); do
        st=$("${LF[@]}" cancel "$b" 2>/dev/null | jq -r '.status // 0' 2>/dev/null) || st=0
        [[ $st =~ ^20[02]$ ]] && { ok=1; break; }
        (( t < 3 )) && sleep "$t"
      done
      [[ $st == 0 ]] && down=1
    fi
    if (( ok )); then RDONE[$b]=1; else log "error: could not cancel batch $b on the checking server (HTTP $st; its lease, ${r_lease:-?} s, ends it)"; fi
  done < "$BC/remote.batches"
  rm -f "$BC/remote.batches"
}

remote_checks() {
  local ri todo start now n why="" rs
  if (( ! second_try_ok )); then log "the site gives no slow/attempts counts: this claim is checked here"; return 0; fi
  r_try=$(r_num "${SITE_REMOTE_TRY_TIMEOUT:-}" 1800 60 3600)
  r_wave_s=$(r_num "${BATCH_WAVE_SECONDS:-}" 150 1 86400); r_tail=$(r_num "${SITE_REMOTE_TAIL:-}" 600 0 86400)
  r_lost=$(r_num "${SITE_REMOTE_LOST_SECONDS:-}" 600 30 86400); r_429=$(r_num "${SITE_REMOTE_429_TRIES:-}" 3 1 10)
  r_roomwait=$(r_num "${SITE_REMOTE_ROOM_SECONDS:-}" 30 1 600)
  r_acc=${SITE_REMOTE_ACCEPT:-check}; [[ $r_acc == land ]] || r_acc=check
  # (check: the server only rejects early, so its stragglers are not waited for long: they are checked here)
  if [[ $r_acc == check ]]; then r_wait=$(r_num "${SITE_REMOTE_WAIT_MAX:-}" 300 1 86400); else r_wait=$(r_num "${SITE_REMOTE_WAIT_MAX:-}" 5400 1 86400); fi
  r_fault=${SITE_REMOTE_FAULT:-defer}; [[ $r_fault == local ]] || r_fault=defer
  r_round=0; start=$(date +%s); r_silent=0; r_last_wave=$start
  log "checking server: accepted files $([[ $r_acc == land ]] && echo land || echo "are checked here too"), faults $r_fault, $r_try s a try"
  while :; do
    r_settle; todo=("${R_TODO[@]}")
    rs=0
    if (( ${#todo[@]} )); then
      if ! time_left $(( r_try + r_tail )); then r_back "the run's deadline is too near to send it to the checking server: tried again" "${todo[@]}"
      elif (( $(date +%s) - start > r_wait )); then r_backoff=1; r_back "the checking server had no room for it in this run: tried again" "${todo[@]}"
      else r_submit "${MERGED:-$START}" "${todo[@]}"; rs=$?; fi
    fi
    n=$(r_inflight); now=$(date +%s)
    if (( lapsed )) || [[ -n $stop ]]; then why=stop; log "the claim's landing stopped (${stop:-its lease lapsed}): $n files on the checking server left"; break; fi
    if (( n == 0 )); then
      if (( rs == 3 )); then sleep "$r_roomwait"; continue; fi   # (waiting for room: bounded by the checks above)
      if [[ $r_acc == land ]] && (( $(r_unlanded) > 0 )) && r_waits; then r_wave; continue; fi
      break
    fi
    if ! time_left "$r_tail"; then why=deadline; log "the run's deadline: $n files still on the checking server go back"; break; fi
    if (( r_silent > r_lost )); then why=lost; log "the checking server has not answered for ${r_silent}s of polling: $n files left"; break; fi
    if (( now - start > r_wait )); then why="wait"; log "no verdict for $n files within ${r_wait}s: left"; break; fi
    r_poll
    if [[ $r_acc == land ]] && (( $(r_unlanded) > 0 && $(date +%s) - r_last_wave >= r_wave_s )); then r_wave; fi
  done
  r_settle   # (a file whose prerequisite the last results sent here goes with it; a rejected one's dependents too)
  for (( ri = 0; ri < N; ri++ )); do   # in flight (check, not at the deadline: checked here) or never sent: back, keeping their place
    [[ -z ${VERDICT[$ri]} && -z ${WAIT[$ri]:-} && -z ${LOCAL[$ri]:-} ]] || continue
    if [[ ${RSTATE[$ri]:-} == sent && $r_acc == check && $why != deadline && $why != stop ]]; then LOCAL[$ri]=1
    elif [[ ${RSTATE[$ri]:-} == sent ]]; then keep_place "$ri" "no verdict from the checking server in this run: tried again"
    else keep_place "$ri" "not checked in this run: tried again"; fi
  done
  r_cancel_all   # (frees their queued jobs)
  n=0; for (( ri = 0; ri < N; ri++ )); do [[ -n ${LOCAL[$ri]:-} && -z ${VERDICT[$ri]} ]] && n=$(( n + 1 )); done
  log "checking server: $r_round rounds; $n files left to check here"
}
