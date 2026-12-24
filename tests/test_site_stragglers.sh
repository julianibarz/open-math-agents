#!/usr/bin/env bash
# Production scheduling, reporting, final landing and credit selection; local git
# origins and deterministic service/clock fakes only. No sockets or Lean needed.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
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
  second_retry=600; nolocal_retry=300; check_max=60; deadline=0; LANES=2
  LAND_WAIT_T0=0; land_wait_max=1800; LAND_FINAL=0; WAVE_SKIPPED=0
  OVL_AFTER=""; OVL_GE=/dev/null; LANE_PEND_KEY=""; LANES_USED=0; checked=0
  SITE_CHECKED_FILE="$d/checked"; SITE_LANDED_FILE="$d/landed"
  SITE_REMOTE_ACCEPT=land; SITE_REMOTE_TAIL=0; SITE_REMOTE_WAIT_MAX=60; SITE_REMOTE_SEND_MARGIN=0
  BATCH_PUSH_GAP=0; SITE_PUSH_MAX=8; BATCH_WAVE_SECONDS=1000; SITE_WAVE_MIN_SECONDS=1000
  unset SITE_STRAGGLER_CLAIM_MIN SITE_STRAGGLER_MAX SITE_STRAGGLER_SENT_S SITE_ACCEPT_SHADOW
  N=$(( n + 1 )); TIP=$START; SPLIT_AT=98800; STRAGGLERS=0; STRAGGLER_RELEASED=0
  declare -A RELEASED=() STRAGGLER_SENT_AT=() LANDED_AT=() ENVC=() REFUSED=() KEEP=() REASON=() RETRY=() OWN_PUSH=()
  declare -A LAND_STOP_SEEN=() RSAMPLE=() RSENT=() RMATCH=() RMIS=() RQUEUED=() CHECKED=() HZACC=() ASHADOW=()
  declare -A SLOWREP=() RUNREP=() PASSED=() REPORTED=() REPORTED_OK=() NEEDLOC=() LATE=() EARLY_LANDED=() SPLIT_GONE=()
  declare -a PATHS=() SEQ=() HANDLE=() ENTRY=() AGENT=() MODEL=() KIND=() STATUS=() VERDICT=() BLOB=()
  declare -a CLAIMS=() SLOW=() RUNF=() ATTEMPTS=() NLIN=() WAIT=() AT=()
  for (( k=0; k<N; k++ )); do
    PATHS[$k]=statements/n$k.lean; SEQ[$k]=$(( k+1 )); HANDLE[$k]=alice; ENTRY[$k]=entry$k
    AGENT[$k]=test; MODEL[$k]=test; KIND[$k]=statements; STATUS[$k]=A; VERDICT[$k]=""
    BLOB[$k]=$(printf proof | "${G[@]}" hash-object -w --stdin)
    CLAIMS[$k]=""; SLOW[$k]=0; RUNF[$k]=0; ATTEMPTS[$k]=1; NLIN[$k]=""; AT[$k]=1
  done
  VERDICT[0]=accepted
  : > "$BC/own-landed"; echo 100000 > "$d/clock"; : > "$d/api"; : > "$d/credits"
  # Load definitions without starting the top-level claim/renewal services.
  for fn in with_files time_left tree_ready first_try block keep_place land_stop_at lane_audit_back \
    land_wait_reaches land_wait_over land_hold_until land_bound_is hold_until \
    recheck_report recheck_post recheck_outbox_file recheck_outbox_add recheck_outbox_send accept_shadow \
    ovl_mark prev_landing own_local next_local needs_lean needs_hosted timed_out alone_due \
    defer_dependents results report report_wave run_phases checkout_tip log_times \
    site_stragglers_on stragglers_init stragglers_release; do load_fn "$fn"; done
  source <(sed -n '/^index_of()/,/^# SITE_SPLIT (tools\/site_split.sh): claim/{ /^# SITE_SPLIT (tools\/site_split.sh): claim/!p; }' "$src/site_batch.sh")
  source "$src/site_batch_remote.sh"
  for (( k=1; k<N; k++ )); do RSTATE[$k]=sent; RBASE[$k]=$START; RBAT[$k]=batch; BYID[s$k]=$k; STRAGGLER_SENT_AT[$k]=99400; done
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
        if [[ $name == report_retry && ! -e $d/report-failed ]]; then touch "$d/report-failed"; return 1; fi
        jq -c '.results[]' <<< "$1" >> "$d/reports"
        jq -c '{results:[.results[] | {seq,ok:true}]}' <<< "$1" ;;
      *) die "unexpected queue action: $1" ;;
    esac
  }
  # Keep the real verdict reader; the service transport supplies an immutable accept.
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
    young) SPLIT_AT=98801 ;;
    sent_young) STRAGGLER_SENT_AT[1]=99401 ;;
    mixed_age) STRAGGLER_SENT_AT[$n]=99401 ;;
    decimal) SITE_STRAGGLER_CLAIM_MIN=0020; SITE_STRAGGLER_MAX=003; SITE_STRAGGLER_SENT_S=000600 ;;
    invalid) SITE_STRAGGLER_CLAIM_MIN=oops; SITE_STRAGGLER_MAX=-1; SITE_STRAGGLER_SENT_S=bad ;;
    max2) SITE_STRAGGLER_MAX=2 ;;
    local|slow_local|local_young|local_oldsite)
      REMOTE=0; RSTATE=(); [[ $name != local_young ]] || SPLIT_AT=98801
      [[ $name != slow_local ]] || SLOW[1]=1
      [[ $name != local_oldsite ]] || second_try_ok=0 ;;
    hosted) NOLOCAL=1; LOCAL[1]=1; LOCALWHY[1]='a lint fault'; unset 'RSTATE[1]' ;;
    timeout_local)
      SITE_REMOTE_FAULT=local; r_local 1 'remote check timed out'
      echo '{"verdict":"fault","timed_out":true,"reason":"timeout: Lean"}' > "$BC/v.1.json" ;;
    fault_local)
      SITE_REMOTE_FAULT=local
      r_poll() { echo poll >> "$d/polls"; r_result 1 "$(printf '%s' '{"verdict":"fault","reason":"out of memory"}' | base64)"; }
      STRAGGLER_SENT_AT[1]=100000 ;;
    wait_local)
      SITE_REMOTE_FAULT=local
      r_poll() { echo poll >> "$d/polls"; sleep 60; }
      STRAGGLER_SENT_AT[1]=100000 ;;
    lost_old*)
      # One poll crosses both the claim-age and silence limits. The receipt's
      # first try is over a week old, so fault routing would reject it.
      echo 1000000 > "$d/clock"; SPLIT_AT=999380; STRAGGLER_SENT_AT[1]=999380
      CLAIMS[1]=c197001010000001
      SITE_REMOTE_WAIT_MAX=3600; unset SITE_REMOTE_FAULT SITE_REMOTE_LOST_SECONDS
      lease_until() { echo 1003600; }
      r_poll() { echo poll >> "$d/polls"; sleep 605; r_silent=605; } ;;
    closure)
      # Reverse order forces transitive closure, including a WAIT and an accept.
      PATHS[1]=statements/root.lean; PATHS[2]=proofs/root.R1.H1.lean; KIND[2]=proofs
      PATHS[3]=reductions/root.R1.lean; KIND[3]=reductions
      VERDICT[2]=accepted; VERDICT[3]=""; WAIT[3]=1; HZACC[2]=1
      unset 'RSTATE[2]' 'RSTATE[3]' ;;
    unsent_dependency)
      PATHS[2]=proofs/n1.lean; KIND[2]=proofs; unset 'RSTATE[2]' ;;
    wait_only) WAIT[1]=1; unset 'RSTATE[1]' ;;
    fifo) OVL_AFTER="$d/previous-landed" ;;
    split) SPLIT=work ;;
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
  declare -F stragglers_init >/dev/null && stragglers_init
  # Refusal/admission-only cases have no need to wait for the fake server.
  if [[ $name == unsent_dependency || $name == wait_only || $name == split || $name == protected_* ]]; then
    stragglers_release remote && die 'unexpected release'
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
    [[ ${STRAGGLER_SENT_AT[1]:-} == 100030 ]] || die 'resend did not reset timestamp'
    exit 0
  fi
  if (( REMOTE )); then remote_checks; fi
  if [[ $name == lost_old* ]]; then
    (( $(date +%s) - SPLIT_AT == 1225 && $(date +%s) - STRAGGLER_SENT_AT[1] == 1225 && r_silent == 605 )) || die 'wrong poll boundary'
    (( $(date +%s) - $(first_try 1) > 7 * 86400 )) || die 'receipt not past its week'
    if (( STRAGGLERS )); then
      [[ ${RELEASED[1]:-} == 1 && ${VERDICT[1]} == defer ]] || die 'eligible old receipt rejected instead of released'
    else
      [[ -z ${RELEASED[1]:-} && ${VERDICT[1]} == rejected ]] || die 'switch-off fault routing changed'
    fi
  fi
  run_phases
  if (( STRAGGLER_RELEASED )); then
    SITE_ACCEPT_SHADOW=1   # late/released accepts must not reach the accept/credit API either
    [[ -e $d/checked && ! -e $d/landed ]] || die 'markers before final landing'
    # Late verdicts through both entry points must not restore any acceptance or
    # even log/parse the verdict. The event path also ignores RSTATE=released.
    before=$(results); late=$(accepted_result | base64)
    for k in "${!RELEASED[@]}"; do
      r_result "$k" "$late"; accepted_result > "$BC/v.$k.json"; r_verdict "$k"
      [[ ${RSTATE[$k]:-released} == released && -z ${HZACC[$k]:-} ]] || die 'late accept survived'
    done
    [[ $(results) == "$before" ]] || die 'late verdict changed report'
  fi
  # Execute the production final landing/markers/report, followed by its actual
  # credit selection loop. No duplicate test implementation of either decision.
  source <(sed -n '/^# (SITE_SPLIT=land: no push starts/,/^# --- credit/{ /^# --- credit/!p; }' "$src/site_batch.sh")
  source <(sed -n '/^: > "\$BC\/credits"/,/^credit_flush/{ /^credit_flush/!p; }' "$src/site_batch.sh")
  [[ -e $d/checked && -e $d/landed ]] || die 'final markers missing'
  [[ $name != fifo || -e $OVL_AFTER ]] || die 'final landing bypassed its predecessor'
  tip=$(git --git-dir="$d/origin.git" rev-parse main)
  [[ -n ${LANDED_AT[0]:-} && ${LANDED_AT[0]} == "$tip" ]] || die 'accepted file did not land'
  if (( STRAGGLER_RELEASED )); then
    [[ ! -e $d/checks ]] || die 'released file checked locally'
    [[ $(cat "$d/credits") == 1 ]] || die 'released file credited'
    [[ $(git --git-dir="$d/origin.git" diff --name-only "$START" "$tip") == statements/n0.lean ]] || die 'released file landed'
    for k in "${!RELEASED[@]}"; do
      jq -se --argjson s "${SEQ[$k]}" 'any(.[]; .seq == $s and .outcome == "defer" and (has("keep") | not) and (has("runnerFault") | not)) and all(.[]; .seq != $s or .outcome == "defer")' "$d/reports" >/dev/null || die 'bad give-back report'
    done
    [[ $name != closure || ${#RELEASED[@]} == 3 ]] || die 'missing transitive dependents'
    if [[ $name == timeout_local ]]; then
      jq -se 'any(.[]; .seq == 2 and .slow == true and .needsLocal == true)' "$d/reports" >/dev/null || die 'timeout/local hint missing'
    else
      ! jq -e 'select(.slow == true)' "$d/reports" >/dev/null || die 'invented timeout hint'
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
check unsent_dependency guard on 2
check wait_only guard
check local 1
check slow_local 1
check local_oldsite 1
check local_young 0
check hosted 1
check timeout_local 1
check fault_local 1
check wait_local 1
check lost_old 1
check lost_old_off 0 absent
check fifo 1
check report_retry 1
check sent_stamp guard
check split guard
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
