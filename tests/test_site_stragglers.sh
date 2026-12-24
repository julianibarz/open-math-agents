#!/usr/bin/env bash
# Production scheduling, reporting, final landing and credit selection; local git
# origins and deterministic service/clock fakes only. No sockets or Lean needed.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=${SITE_STRAGGLER_FIXTURES:-$(mktemp -d)}; mkdir -p "$fx"; fx=$(cd "$fx" && pwd)
[[ -n ${SITE_STRAGGLER_FIXTURES:-} ]] || trap 'rm -rf "$fx"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-24T00:00:00Z GIT_COMMITTER_DATE=2026-12-24T00:00:00Z
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
source "$here/tools/batch_lib.sh"
source "$here/tools/path_reserve.sh"
load_fn() {
  local first
  first=$(sed -n "/^$1()/p" "$src/site_batch.sh" | head -1)
  [[ -n $first ]] || return 0   # the baseline has no straggler functions
  if [[ $first == *'}' || $first == *'} '* ]]; then eval "$first"
  else source <(sed -n "/^$1()/,/^}/p" "$src/site_batch.sh"); fi
}
run_case() (
  name=$1; mode=${2:-on}; n=${3:-1}; src=${4:-$here/tools}
  d="$fx/$name"; mkdir -p "$d"; WS="$d/ws"; BC="$d/bc"; mkdir -p "$BC"
  git init -q --bare -b main "$d/origin.git"; git init -q -b main "$d/seed"
  mkdir -p "$d/seed/statements" "$d/seed/.github"
  echo old > "$d/seed/statements/old.lean"
  case $mode in
    on) printf 'on\n' > "$d/seed/.github/site-release-stragglers" ;;
    bare) printf on > "$d/seed/.github/site-release-stragglers" ;;
    double) printf 'on\n\n' > "$d/seed/.github/site-release-stragglers" ;;
    space) printf 'on \n' > "$d/seed/.github/site-release-stragglers" ;;
    executable) printf 'on\n' > "$d/seed/.github/site-release-stragglers"; chmod +x "$d/seed/.github/site-release-stragglers" ;;
    symlink) printf on > "$d/seed/enabled"; ln -s ../enabled "$d/seed/.github/site-release-stragglers" ;;
  esac
  [[ $name != coalesce_timeout ]] || printf 'on\n' > "$d/seed/.github/site-land-coalesce"
  git -C "$d/seed" add -A; git -C "$d/seed" commit -qm base
  git -C "$d/seed" push -q "$d/origin.git" main; git clone -q "$d/origin.git" "$WS"
  G=(git -C "$WS"); MAIN_REF=refs/batch/main; START=$("${G[@]}" rev-parse HEAD)
  "${G[@]}" update-ref "$MAIN_REF" "$START"
  # A working-tree switch is deliberately the opposite of the committed one.
  mkdir -p "$WS/.github"; printf on > "$WS/.github/site-release-stragglers"
  [[ $mode != on && $mode != bare ]] || printf off > "$WS/.github/site-release-stragglers"
  ROOT=$here; SPLIT=""; CLAIM=c202612240000001; SITE=http://fixture.invalid
  BOT_NAME=bot; BOT_EMAIL=bot@test; LAND_STOP_FILE=.github/land-audit-stop
  REMOTE=1; NOLOCAL=0; CHECK_ONLY=0; auth=(); second_try_ok=1; runner_max=3; max_attempts=5
  nl_src=fixture; co_same=0; co_diff=0; co_none=0
  declare -A CO_SAID=()
  second_retry=600; nolocal_retry=300; check_max=60; deadline=0; LANES=2
  LAND_WAIT_T0=0; land_wait_max=1800; LAND_FINAL=0; WAVE_SKIPPED=0
  OVL_AFTER=""; OVL_GE=/dev/null; LANE_PEND_KEY=""; LANES_USED=0; checked=0
  SITE_CHECKED_FILE="$d/checked"; SITE_LANDED_FILE="$d/landed"
  SITE_REMOTE_ACCEPT=land; SITE_REMOTE_TAIL=0; SITE_REMOTE_WAIT_MAX=60; SITE_REMOTE_SEND_MARGIN=0
  BATCH_PUSH_GAP=0; SITE_PUSH_MAX=8; BATCH_WAVE_SECONDS=1000; SITE_WAVE_MIN_SECONDS=1000
  unset SITE_STRAGGLER_CLAIM_MIN SITE_STRAGGLER_MAX SITE_STRAGGLER_SENT_S SITE_ACCEPT_SHADOW RECHECK_ONE_IN SITE_REMOTE_FAULT
  N=$(( n + 1 )); TIP=$START; SPLIT_AT=98200; STRAGGLERS=0; STRAGGLER_RELEASED=0
  declare -A RELEASED=() STRAGGLER_SENT_AT=() LANDED_AT=() ENVC=() REFUSED=() KEEP=() REASON=() RETRY=() OWN_PUSH=()
  declare -A LAND_STOP_SEEN=() RSAMPLE=() RSENT=() RMATCH=() RMIS=() RQUEUED=() CHECKED=() HZACC=() ASHADOW=()
  declare -A SLOWREP=() RUNREP=() PASSED=() REPORTED=() REPORTED_OK=() NEEDLOC=() LATE=() EARLY_LANDED=() SPLIT_GONE=()
  declare -a PATHS=() SEQ=() HANDLE=() ENTRY=() AGENT=() MODEL=() KIND=() STATUS=() VERDICT=() BLOB=()
  declare -a CLAIMS=() SLOW=() RUNF=() ATTEMPTS=() NLIN=() WAIT=() AT=()
  for (( k=0; k<N; k++ )); do
    PATHS[$k]=statements/n$k.lean; SEQ[$k]=$(( k+1 )); HANDLE[$k]=alice; ENTRY[$k]=entry$k
    AGENT[$k]=test; MODEL[$k]=test; KIND[$k]=statements; STATUS[$k]=A; VERDICT[$k]=""
    BLOB[$k]=$(printf proof | "${G[@]}" hash-object -w --stdin)
    CLAIMS[$k]=$CLAIM; SLOW[$k]=0; RUNF[$k]=0; ATTEMPTS[$k]=1; NLIN[$k]=""; AT[$k]=1
  done
  VERDICT[0]=accepted
  : > "$BC/own-landed"; echo 100000 > "$d/clock"; : > "$d/api"; : > "$d/credits"
  # Load definitions without starting the top-level claim/renewal services.
  for fn in with_files time_left tree_ready first_try block keep_place land_stop_at lane_audit_back \
    land_wait_reaches land_wait_over land_hold_until land_bound_is hold_until \
    recheck_report recheck_post recheck_outbox_file recheck_outbox_add recheck_outbox_send accept_shadow \
    ovl_mark prev_landing own_local next_local needs_lean needs_hosted timed_out alone_due retry_worthy runner_failed check_only_said \
    defer_dependents results report report_wave run_phases checkout_tip log_times \
    site_stragglers_on stragglers_init stragglers_allowed stragglers_release; do load_fn "$fn"; done
  source <(sed -n '/^index_of()/,/^# SITE_SPLIT (tools\/site_split.sh): claim/{ /^# SITE_SPLIT (tools\/site_split.sh): claim/!p; }' "$src/site_batch.sh")
  source "$src/site_batch_remote.sh"
  for (( k=1; k<N; k++ )); do RSTATE[$k]=sent; RBASE[$k]=$START; RBAT[$k]=batch; BYID[s$k]=$k; STRAGGLER_SENT_AT[$k]=98200; done
  RB=(batch); RAFTER[batch]=0
  date() { if [[ $* == +%s ]]; then cat "$d/clock"; else command date "$@"; fi; }
  sleep() { echo "$(( $(cat "$d/clock") + $1 ))" > "$d/clock"; [[ $name != fifo ]] || touch "$OVL_AFTER"; }
  log() { echo "$*" >&2; }
  die() { echo "FAIL $name: $*" >&2; exit 1; }
  lease_until() { echo 103600; }
  merger_yield_for() { echo 0; }; merger_push_ok() { return 0; }; gap_wait_for() { echo 0; }
  main_tips() { MAIN_TIPS=(); }
  on_tree() { local x; x=$("${G[@]}" ls-tree "$1" -- "$2") || return 2; [[ -n $x ]]; }
  # No fixture can reach the network, including an unexpected new API path.
  curl() { die "unexpected curl"; }; gh() { die "unexpected gh"; }
  queue_api() {
    echo "$1" >> "$d/api"
    case $(jq -r .action <<< "$1") in
      renew) jq -nc --argjson n "$N" '{held:[range(1; $n+1)]}' ;;
      report)
        if jq -e 'any(.results[]; (.reason // "") | startswith("straggler release:"))' <<< "$1" >/dev/null; then
          [[ -e $d/release-at ]] || date +%s > "$d/release-at"
        fi
        if [[ $name == report_retry && ! -e $d/report-failed ]]; then touch "$d/report-failed"; return 1; fi
        jq -c '.results[]' <<< "$1" >> "$d/reports"
        jq -c '{results:[.results[] | {seq,ok:true}]}' <<< "$1" ;;
      *) die "unexpected queue action: $1" ;;
    esac
  }
  # Keep the real verdict reader; the service transport supplies an immutable accept.
  timeout_result() { jq -nc --arg ec "$START" '{verdict:"fault",reason:"timeout: Lean",timed_out:true,timeout_phase:"lean",timeout_s:1800,lean_ms:1800000,env_commit:$ec}'; }
  accepted_result() { jq -nc --arg ec "$START" '{verdict:"accepted",reason:"",env_commit:$ec,env_pinned:true,parity:"reviewed",checks:["compile"]}'; }
  r_poll() {
    echo poll >> "$d/polls"
    for (( pk=1; pk<N; pk++ )); do
      [[ ${RSTATE[$pk]:-} == sent ]] || continue
      r_result "$pk" "$(accepted_result | base64)"
    done
  }
  r_cancel_all() { echo cancel >> "$d/cancels"; }
  check_fresh() { :; }
  check_one() { echo "$1 ${3:-shared}" >> "$d/checks"; accepted_result > "$BC/v.$1.json"; }
  check_only_total() { :; }
  credit_one() { echo "$1" >> "$d/credits"; echo ok; }
  case $name in
    young) SPLIT_AT=98801; STRAGGLER_SENT_AT[1]=98801 ;;
    sent_young) STRAGGLER_SENT_AT[1]=98201 ;;
    mixed_age) STRAGGLER_SENT_AT[$n]=98201 ;;
    decimal) SITE_STRAGGLER_CLAIM_MIN=0020; SITE_STRAGGLER_MAX=003; SITE_STRAGGLER_SENT_S=001800 ;;
    invalid) SITE_STRAGGLER_CLAIM_MIN=oops; SITE_STRAGGLER_MAX=-1; SITE_STRAGGLER_SENT_S=bad ;;
    max2) SITE_STRAGGLER_MAX=2 ;;
    local|slow_local|local_young|local_oldsite)
      REMOTE=0; RSTATE=(); [[ $name != local_young ]] || { SPLIT_AT=98801; STRAGGLER_SENT_AT[1]=98801; }
      [[ $name != slow_local ]] || SLOW[1]=1
      [[ $name != local_oldsite ]] || second_try_ok=0 ;;
    local_running|local_remaining|claims_local|sample_local)
      REMOTE=0; RSTATE=(); SPLIT_AT=100000; STRAGGLER_SENT_AT[1]=100000
      SITE_STRAGGLER_SENT_S=0
      [[ $name != local_remaining ]] || { SITE_STRAGGLER_SENT_S=1800; STRAGGLER_SENT_AT[1]=98201; }
      load_fn check_one; load_fn check_fresh
      CHECK="$d/check.sh"
      printf 'echo started > "%s"
timeout -k 1 2 bash -c "sleep 0.1"
echo finished > "%s"
echo '\''{"verdict":"accepted"}'\''
' "$d/local-started" "$d/local-finished" > "$CHECK" ;;
    local_phases)
      REMOTE=0; RSTATE=(); SPLIT_AT=100000; PATHS[2]=proofs/other.lean; KIND[2]=proofs; ATTEMPTS[2]=2
      check_one() {
        echo "$1 ${3:-shared}" >> "$d/checks"
        [[ $1 != 1 ]] || sleep 1260
        accepted_result > "$BC/v.$1.json"
      } ;;
    hosted) NOLOCAL=1; LOCAL[1]=1; LOCALWHY[1]='a lint fault'; unset 'RSTATE[1]' ;;
    timeout_local|timeout_lean_local|timeout_trial)
      SITE_REMOTE_FAULT=local; r_local 1 'remote check timed out'
      timeout_phase=job
      [[ $name != timeout_lean_local ]] || timeout_phase=lean
      [[ $name != timeout_trial ]] || { CHECK_ONLY=1; timeout_phase=lint; }
      jq -nc --arg p "$timeout_phase" '{verdict:"fault",timed_out:true,timeout_phase:$p,reason:("timeout: " + $p)}' > "$BC/v.1.json" ;;
    fault_local)
      SITE_REMOTE_FAULT=local
      r_poll() { echo poll >> "$d/polls"; r_result 1 "$(printf '%s' '{"verdict":"fault","reason":"out of memory"}' | base64)"; }
      STRAGGLER_SENT_AT[1]=100000 ;;
    wait_local)
      SITE_REMOTE_FAULT=local
      r_poll() { echo poll >> "$d/polls"; sleep 60; }
      STRAGGLER_SENT_AT[1]=100000 ;;
    remote_timeout|remote_partial|second|coalesce_timeout|nolocal_timeout|checkonly_timeout)
      [[ $name != second ]] || { ATTEMPTS[1]=2; CLAIM=c202612240100002; CLAIMS[1]=c202612240000001; }
      [[ $name != nolocal_timeout ]] || NOLOCAL=1
      [[ $name != checkonly_timeout ]] || { CHECK_ONLY=1; ATTEMPTS[1]=2; }
      SPLIT_AT=100000
      for (( k=1; k<N; k++ )); do STRAGGLER_SENT_AT[$k]=100000; done
      r_poll() {
        echo poll >> "$d/polls"
        r_result 1 "$(timeout_result | base64)"
        [[ $name != remote_partial ]] || r_result 2 "$(accepted_result | base64)"
      } ;;
    lost_old*)
      # One poll crosses both the claim-age and silence limits. The receipt's
      # first try is over a week old, so fault routing would reject it.
      echo 1000000 > "$d/clock"; SPLIT_AT=998805; STRAGGLER_SENT_AT[1]=998805
      CLAIMS[1]=c197001010000001
      SITE_REMOTE_WAIT_MAX=3600; unset SITE_REMOTE_FAULT SITE_REMOTE_LOST_SECONDS
      lease_until() { echo 1003600; }
      r_poll() { echo poll >> "$d/polls"; sleep 605; r_silent=605; } ;;
    closure|closure_second)
      # Reverse order forces transitive closure, including a WAIT and an accept.
      PATHS[1]=statements/root.lean; PATHS[2]=proofs/root.R1.H1.lean; KIND[2]=proofs
      PATHS[3]=reductions/root.R1.lean; KIND[3]=reductions
      VERDICT[2]=accepted; VERDICT[3]=""; WAIT[3]=1; HZACC[2]=1
      unset 'RSTATE[2]' 'RSTATE[3]'
      [[ $name != closure_second ]] || ATTEMPTS[1]=2
      STRAGGLER_SENT_AT[1]=100000
      r_poll() { echo poll >> "$d/polls"; r_result 1 "$(timeout_result | base64)"; } ;;
    unsent_dependency)
      PATHS[2]=proofs/n1.lean; KIND[2]=proofs; unset 'RSTATE[2]' ;;
    wait_only) WAIT[1]=1; unset 'RSTATE[1]' ;;
    old_timeout) SLOW[1]=1; REMOTE=0; RSTATE=() ;;
    late_next|retry_landing|retry_capped|retry_checks)
      deadline=116200
      [[ $name != retry_landing && $name != retry_capped ]] || { SITE_CHECKED_FILE=""; }
      [[ $name != retry_capped ]] || land_wait_max=7200
      [[ $name != retry_checks ]] || check_max=5000
      STRAGGLER_SENT_AT[1]=100000
      r_poll() { echo poll >> "$d/polls"; r_result 1 "$(timeout_result | base64)"; [[ $name != retry_checks ]] || r_result 2 "$(accepted_result | base64)"; } ;;
    fifo) OVL_AFTER="$d/previous-landed" ;;
    split_*) SPLIT=${name#split_} ;;
    claims_three) CLAIMS[1]="c1 c2 $CLAIM" ;;
    claims_four) CLAIMS[1]="c1 c2 c3 $CLAIM" ;;
    sample_off) RSAMPLE[1]=1; RECHECK_ONE_IN=0 ;;
    sample_pending) RSAMPLE[1]=1; RECHECK_ONE_IN=1; LOCAL[1]=1 ;;
    guard_claims_dep|guard_sample_dep)
      PATHS[2]=proofs/n1.lean; KIND[2]=proofs; VERDICT[2]=accepted; unset 'RSTATE[2]'
      if [[ $name == guard_claims_dep ]]; then CLAIMS[2]="c1 c2 c3 $CLAIM"
      else RSAMPLE[2]=1; RECHECK_ONE_IN=000001; fi ;;
    canonical_second)
      ATTEMPTS[1]=2; SLOW[1]=1; CLAIM=c202612240100002; CLAIMS[1]="c202612240000001 $CLAIM"
      unset 'RSTATE[1]' 'STRAGGLER_SENT_AT[1]'; STRAGGLER_SENT_AT[2]=100000
      SITE_REMOTE_WAIT_MAX=3600; BATCH_WAVE_SECONDS=3600; SITE_WAVE_MIN_SECONDS=3600
      r_poll() { echo poll >> "$d/polls"; sleep 1260; r_result 2 "$(accepted_result | base64)"; } ;;
    sync_stall)
      STRAGGLER_SENT_AT[1]=100000; ATTEMPTS[1]=2; SITE_REMOTE_WAIT_MAX=3600
      r_poll() {
        echo poll >> "$d/polls"; sleep 1800
        r_result 1 "$(printf '%s' '{"verdict":"fault","reason":"server: main checkout is behind oma_commit"}' | base64)"
        [[ -n ${RSYNCAT[1]:-} ]] || die 'sync retry was not exercised'
        sleep 1800
      } ;;
    outage_*)
      STRAGGLER_SENT_AT[1]=100000; ATTEMPTS[1]=2; SITE_REMOTE_WAIT_MAX=3600
      r_poll() {
        echo poll >> "$d/polls"; sleep 1800
        case $name in
          outage_lost) r_silent=605 ;;
          outage_deadline) deadline=$(date +%s) ;;
          outage_stop) stop=fixture ;;
        esac
      } ;;
    short_timeout|lock_timeout|job_timeout|oom_old|infra_local)
      STRAGGLER_SENT_AT[1]=100000; ATTEMPTS[1]=2; SITE_REMOTE_FAULT=local
      r_poll() {
        echo poll >> "$d/polls"; sleep 1800
        case $name in
          short_timeout) r_result 1 "$(timeout_result | jq '.timeout_s=1499' | base64)" ;;
          lock_timeout) r_result 1 "$(timeout_result | jq '.reason="timeout: waited over 1800 s for the content lock"' | base64)" ;;
          job_timeout) r_result 1 "$(timeout_result | jq '.timeout_phase="job"' | base64)" ;;
          oom_old) r_result 1 "$(printf '%s' '{"verdict":"fault","reason":"out of memory","lean_ms":1800000}' | base64)" ;;
          infra_local) r_infra 'checking server unavailable' 1 ;;
        esac
      } ;;
    sent_stamp) RSTATE=(); STRAGGLER_SENT_AT=() ;;
    off_env) SITE_STRAGGLER_CLAIM_MIN=0; SITE_STRAGGLER_SENT_S=0 ;;
    protected_*)
      PATHS[2]=proofs/n1.lean; KIND[2]=proofs; VERDICT[2]=accepted; unset 'RSTATE[2]'
      case $name in
        protected_landed) LANDED_AT[2]=$START ;;
        protected_reported) REPORTED[2]=1 ;;
        protected_shadow) ASHADOW[2]=1 ;;
        protected_offer) LANE_PEND_IDX=2 ;;
        protected_push) TRIED_I=(2) ;;
      esac ;;
  esac
  if [[ $name == claims_local || $name == sample_local ]]; then
    if [[ $name == claims_local ]]; then CLAIMS[1]="c1 c2 c3 $CLAIM"
    else RSAMPLE[1]=1; RECHECK_ONE_IN=1; fi
    # An expired policy budget must not prevent the normal checker from starting.
    STRAGGLER_SENT_AT[1]=98200
    printf 'echo started > "%s"\necho '\''{"verdict":"accepted"}'\''\n' "$d/local-started" > "$CHECK"
  fi
  declare -F stragglers_init >/dev/null && stragglers_init
  if [[ $name == claims_local || $name == sample_local ]]; then
    check_fresh 1; check_one 1 "$START"
    [[ -e $d/local-started ]] && jq -e '.verdict == "accepted"' "$BC/v.1.json" >/dev/null || die 'protected local check was capped'
    stragglers_release timeout 1 && die 'protected local check released'
    exit 0
  fi
  # Refusal/admission-only cases have no need to wait for the fake server.
  if [[ $name == unsent_dependency || $name == wait_only || $name == split_* || $name == protected_* || $name == guard_* || $name == sample_pending ]]; then
    stragglers_release remote && die 'unexpected release'
    if [[ $name != unsent_dependency ]]; then
      r_params; timeout_result > "$BC/v.1.json"
      stragglers_release timeout 1 && die 'unexpected timeout release'
    fi
    [[ ! -s $d/api && ! -e $d/checked ]] || die 'side effects without release'
    exit 0
  fi
  if [[ $name == sent_stamp ]]; then
    r_params; r_round=0; r_until=110000
    r_newest() { :; }; r_moved() { return 1; }; r_sendable() { return 0; }
    r_cap() { r_room=100; }; r_pending_end() { :; }
    r_post() { r_st=202; r_bid=batch; r_out='{"body":{}}'; }
    r_submit "$START" 1 || die 'submit'
    [[ ${STRAGGLER_SENT_AT[1]:-} == 100000 ]] || die 'send timestamp not recorded'
    echo 100030 > "$d/clock"; r_submit "$START" 1 || die 'resubmit'
    [[ ${STRAGGLER_SENT_AT[1]:-} == 100030 ]] || die 'resend retained sync-wait age'
    exit 0
  fi
  if [[ $name == coalesce_timeout ]]; then
    r_params; r_until=103000; SITE_COALESCE_WAIT_MIN=1
    source <(sed -n '/^r_poll()/,/^}/p' "$src/site_batch_remote.sh")
    r_lf() {
      [[ $2 == events ]] || die 'unexpected coalescing transport'
      echo poll >> "$d/polls"
      jq -nc --argjson r "$(timeout_result)" '{status:200,body:{events:[{type:"job.done",data:{id:"s1",result:$r}}],next_after:1,batch_done:false}}'
    }
    land_coalesce_wait
    [[ -s $d/polls && ${VERDICT[1]} == defer && -z ${RELEASED[1]:-} && ! -s $d/api ]] || die 'release reported inside coalescing budget'
    exit 0
  fi
  if (( REMOTE )); then remote_checks; fi
  if [[ $name == remote_partial ]]; then
    [[ ${RELEASED[1]:-} == 1 && ${VERDICT[1]} == fault && ${VERDICT[2]} == accepted && $STRAGGLER_RELEASED == 0 ]] || die 'a single timeout stopped unrelated checks'
  fi
  if [[ $name == lost_old* ]]; then
    (( $(date +%s) - SPLIT_AT == 1800 && $(date +%s) - STRAGGLER_SENT_AT[1] == 1800 && r_silent == 605 )) || die 'wrong poll boundary'
    (( $(date +%s) - $(first_try 1) > 7 * 86400 )) || die 'receipt not past its week'
    if (( STRAGGLERS )); then
      [[ ${RELEASED[1]:-} == 1 && ${VERDICT[1]} == defer ]] || die 'outage was counted or rejected'
    else
      [[ -z ${RELEASED[1]:-} && ${VERDICT[1]} == rejected ]] || die 'switch-off fault routing changed'
    fi
  fi
  if [[ $name == canonical_second ]]; then
    (( $(date +%s) - SPLIT_AT > 1200 )) || die 'other files did not take 20 minutes'
    [[ -n ${LOCAL[1]:-} && -z ${RELEASED[1]:-}${VERDICT[1]}${STRAGGLER_SENT_AT[1]:-} ]] || die 'unchecked second try was released or charged'
  fi
  run_phases
  if [[ $name == local_running || $name == local_remaining ]]; then
    [[ -e $d/local-started && -e $d/local-finished && -z ${RELEASED[1]:-} ]] || die 'local check was capped'
  fi
  if (( STRAGGLER_RELEASED )); then
    SITE_ACCEPT_SHADOW=1   # late/released accepts must not reach the accept/credit API either
    [[ ( -z $SITE_CHECKED_FILE || -e $d/checked ) && ! -e $d/landed ]] || die 'markers before final landing'
    # Late verdicts through both entry points must not restore any acceptance or
    # even log/parse the verdict. The event path also ignores RSTATE=released.
    before=$(results); late=$(accepted_result | base64)
    for k in "${!RELEASED[@]}"; do
      r_result "$k" "$late"; accepted_result > "$BC/v.$k.json"; r_verdict "$k"
      [[ ${RSTATE[$k]:-released} == released && -z ${HZACC[$k]:-} ]] || die 'late accept survived'
    done
    [[ $(results) == "$before" ]] || die 'late verdict changed report'
    # Even stale acceptance flags cannot send a released file to action:accept.
    # Before release, ASHADOW prevents giving away an already-sent accept.
    for k in "${!RELEASED[@]}"; do
      oldv=${VERDICT[$k]}; VERDICT[$k]=accepted; HZACC[$k]=1
      accept_shadow
      [[ -z ${ASHADOW[$k]:-} ]] || die 'released accept reached shadow sender'
      VERDICT[$k]=$oldv; unset 'HZACC[$k]'
    done
  fi
  # Execute the production final landing/markers/report, followed by its actual
  # credit selection loop. No duplicate test implementation of either decision.
  source <(sed -n '/^# (SITE_SPLIT=land: no push starts/,/^# --- credit/{ /^# --- credit/!p; }' "$src/site_batch.sh")
  source <(sed -n '/^: > "\$BC\/credits"/,/^credit_flush/{ /^credit_flush/!p; }' "$src/site_batch.sh")
  [[ ( -z $SITE_CHECKED_FILE || -e $d/checked ) && -e $d/landed ]] || die 'final markers missing'
  [[ $name != fifo || -e $OVL_AFTER ]] || die 'final landing bypassed its predecessor'
  tip=$(git --git-dir="$d/origin.git" rev-parse main)
  [[ $name == outage_stop || ( -n ${LANDED_AT[0]:-} && ${LANDED_AT[0]} == "$tip" ) ]] || die 'accepted file did not land'
  if (( STRAGGLER_RELEASED )); then
    [[ ! -e $d/checks ]] || die 'released file checked locally'
    expected_credit=1; [[ $name != outage_stop ]] || expected_credit=""
    [[ $(cat "$d/credits") == "$expected_credit" ]] || die 'released file credited'
    expected_path=statements/n0.lean; [[ $name != outage_stop ]] || expected_path=""
    [[ $(git --git-dir="$d/origin.git" diff --name-only "$START" "$tip") == "$expected_path" ]] || die 'released file landed'
    for k in "${!RELEASED[@]}"; do
      expected=defer
      if [[ -n ${SLOWREP[$k]:-} ]]; then
        expected=fault
        (( ATTEMPTS[k] < 2 && SLOW[k] < 1 )) || expected=rejected
      fi
      jq -se --argjson s "${SEQ[$k]}" --arg o "$expected" 'any(.[]; .seq == $s and .outcome == $o and (has("keep") | not) and (has("runnerFault") | not)) and all(.[]; .seq != $s or .outcome == $o)' "$d/reports" >/dev/null || die 'bad release report'
      if [[ $expected == rejected ]]; then
        jq -se --argjson s "${SEQ[$k]}" 'any(.[]; .seq == $s and (.reason | contains("gave up after 2 tries in different claims")))' "$d/reports" >/dev/null || die 'missing terminal reason'
      else
        until=$(jq -rs --argjson s "${SEQ[$k]}" '[.[] | select(.seq == $s)][0].retryAt' "$d/reports")
        (( $(date -u -d "$until" +%s) >= 100900 )) || die 'release not deferred'
        delay=$(( $(date -u -d "$until" +%s) - $(cat "$d/release-at") ))
        (( delay >= 900 && delay <= 3600 )) || die 'retry outside 15..60 minutes'
        case $name in
          late_next) (( delay == 900 )) || die 'lane deadline extended retry' ;;
          retry_landing) (( delay == 1800 )) || die 'landing not included in retry estimate' ;;
          retry_capped) (( delay == 3600 )) || die 'retry cap not applied' ;;
        esac
      fi
    done
    [[ $name != closure* || ${#RELEASED[@]} == 3 ]] || die 'missing transitive dependents'
    if [[ $name == second || $name == closure_second ]]; then
      [[ ${SLOWREP[1]:-} == 1 ]] || die 'terminal release lacked genuine Lean timeout'
    elif [[ $name == remote_timeout || $name == closure || $name == late_next || $name == retry_* ]]; then
      jq -se 'any(.[]; .seq == 2 and .slow == true and .needsLocal == true)' "$d/reports" >/dev/null || die 'timeout/local hint missing'
    else
      ! jq -e 'select(.slow == true)' "$d/reports" >/dev/null || die 'invented timeout hint'
    fi
  fi
  if [[ $name == local_phases ]]; then
    [[ $(cat "$d/checks") == $'1 shared\n2 shared' && ${#RELEASED[@]} == 0 ]] || die 'phase boundary released an unchecked file'
  fi
  if [[ $name == canonical_second ]]; then
    [[ $(cat "$d/checks") == '1 alone' && -z ${RELEASED[1]:-} ]] || die 'owed second check did not run alone'
    ! jq -e 'select(.seq == 2 and (.outcome == "rejected" or .outcome == "fault"))' "$d/reports" >/dev/null || die 'unchecked second try refused'
  fi
  if [[ $name == short_timeout || $name == lock_timeout || $name == job_timeout || $name == oom_old || $name == infra_local || $name == timeout_* || $name == checkonly_timeout ]]; then
    ! jq -e 'select(.slow == true or (.reason // "" | startswith("straggler release:")))' "$d/reports" >/dev/null || die 'nonqualifying result counted or marked slow'
  fi
  if [[ $name == remote_partial || $name == retry_checks ]]; then
    [[ $(cat "$d/credits") == $'1\n3' ]] || die 'partial release credited the straggler or lost an unrelated accept'
    if [[ $name == retry_checks ]]; then
      retry_at=$(jq -rs '[.[] | select(.seq == 2)][0].retryAt' "$d/reports")
      (( $(date -u -d "$retry_at" +%s) - $(cat "$d/release-at") == 3600 )) || die 'remaining-check retry estimate was not capped'
    fi
  fi
  echo "$STRAGGLER_RELEASED" > "$d/released"
  # Identical roots and fake clock produce identical commits, logs and API bodies.
  printf '%s\n' "$tip" > "$d/tip"
)
fails=0
check() {
  local name=$1 expect=$2 mode=${3:-on} n=${4:-1} src=${5:-$here/tools}
  run_case "$name" "$mode" "$n" "$src" > "$fx/$name.out" 2> "$fx/$name.log" || { cat "$fx/$name.log"; fails=$(( fails + 1 )); return; }
  if [[ $expect != guard ]]; then
    [[ $(cat "$fx/$name/released") == "$expect" ]] || { echo "FAIL $name: release expected $expect"; fails=$(( fails + 1 )); }
    count=$(grep -c '^straggler release:' "$fx/$name.log" || :)
    [[ $count == "$expect" ]] || { echo "FAIL $name: $count release log lines"; fails=$(( fails + 1 )); }
  fi
}
# The standalone Node store test needs only these shell-generated API payloads.
if [[ ${1:-} == --store-fixtures ]]; then
  for name in remote_timeout second late_next; do check "$name" 1; done
  for name in one outage_lost outage_deadline outage_stop; do check "$name" 1; done
  for name in sync_stall hosted timeout_local timeout_trial timeout_lean_local; do check "$name" 0; done
  check canonical_second 0 on 2
  check closure 1 on 3; check closure_second 1 on 3
  (( fails == 0 )); exit $?
fi
check one 1
check two 1 on 2
check three 1 on 3
check four 0 on 4
check young 0
check sent_young 0
check mixed_age 0 on 3
check max2 0 on 3
check decimal 1
check invalid 1
check closure 1 on 3
check closure_second 1 on 3
check second 1
check old_timeout 0
check late_next 1
check unsent_dependency guard on 2
check wait_only guard
check local 0
check slow_local 0
check local_oldsite 0
check local_young 0
check local_phases 0 on 2
check local_running 0
check local_remaining 0
check hosted 0
check timeout_local 0
check timeout_lean_local 0
check timeout_trial 0
check fault_local 0
check wait_local 0
check remote_timeout 1
check canonical_second 0 on 2
check sync_stall 0
for why in lost deadline stop; do check "outage_$why" 1; done
for name in short_timeout lock_timeout job_timeout oom_old infra_local nolocal_timeout checkonly_timeout; do check "$name" 0; done
check coalesce_timeout guard
check retry_landing 1
check retry_capped 1
check retry_checks guard on 2
check remote_partial guard on 2
check lost_old 1
check lost_old_off 0 absent
check fifo 1
check report_retry 1
check sent_stamp guard
for split in claim renew work land release; do check "split_$split" guard; done
check claims_three 1
check claims_four 0
check claims_local guard
check guard_claims_dep guard on 2
check sample_pending guard
check sample_local guard
check sample_off 1
check guard_sample_dep guard on 2
for kind in landed reported shadow offer push; do check "protected_$kind" guard on 2; done
for mode in absent double space executable symlink; do check "off_$mode" 0 "$mode"; done
check off_env 0 absent
check exact_bare 1 bare
# A baseline directory is optional for byte-for-byte differential testing against
# the pre-change tools (no dependency on a particular commit in normal CI).
if [[ -n ${SITE_STRAGGLER_BASELINE:-} ]]; then
  check baseline 0 absent 1 "$SITE_STRAGGLER_BASELINE"
  for f in api reports credits tip; do cmp "$fx/baseline/$f" "$fx/off_absent/$f" || { echo "FAIL absent differs from baseline: $f"; fails=$(( fails + 1 )); }; done
  cmp "$fx/baseline.log" "$fx/off_absent.log" || { echo 'FAIL absent log differs from baseline'; fails=$(( fails + 1 )); }
  check lost_old_baseline 0 absent 1 "$SITE_STRAGGLER_BASELINE"
  for f in api reports credits tip; do cmp "$fx/lost_old_baseline/$f" "$fx/lost_old_off/$f" || { echo "FAIL old receipt absent differs from baseline: $f"; fails=$(( fails + 1 )); }; done
  cmp "$fx/lost_old_baseline.log" "$fx/lost_old_off.log" || { echo 'FAIL old receipt absent log differs from baseline'; fails=$(( fails + 1 )); }
fi
(( fails == 0 )) || { echo "site stragglers: $fails failures"; exit 1; }
echo 'site stragglers: all passed'
