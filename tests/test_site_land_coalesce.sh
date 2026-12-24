#!/usr/bin/env bash
# The real landing loop, a local bare origin, and deterministic clock/site/check-result stubs. No sockets.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-23T00:00:00Z GIT_COMMITTER_DATE=2026-12-23T00:00:00Z
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
source "$here/tools/batch_lib.sh"
source "$here/tools/path_reserve.sh"
source <(sed -n '/^with_files()/,/^}/p' "$here/tools/site_batch.sh")
# Production guards and durable mismatch handling; only service transports are replaced below.
for fn in time_left tree_ready first_try block keep_place land_stop_at lane_audit_back \
  land_wait_reaches land_wait_over land_hold_until land_bound_is hold_until \
  recheck_report recheck_post recheck_outbox_file recheck_outbox_add recheck_outbox_send accept_shadow; do
  source <(sed -n "/^$fn()/,/^}/p" "$here/tools/site_batch.sh")
done
# Load the production landing functions without starting a claim or its network services.
sed -n '/^index_of()/,/^# SITE_SPLIT (tools\/site_split.sh): claim/{ /^# SITE_SPLIT (tools\/site_split.sh): claim/!p; }' \
  "$here/tools/site_batch.sh" > "$fx/landing.sh"
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
run_case() (
  name=$1 mode=$2 move=$3; shift 3
  d="$fx/$name"; mkdir -p "$d"; WS="$d/ws"; BC="$d/bc"; mkdir -p "$BC"
  command git init -q --bare -b main "$d/origin.git"
  command git init -q -b main "$d/seed"
  mkdir -p "$d/seed/statements" "$d/seed/reductions" "$d/seed/.github"
  echo original > "$d/seed/statements/s2.lean"
  echo reduction > "$d/seed/reductions/s2.R1.lean"
  case $mode in
    on) printf 'on\n' > "$d/seed/.github/site-land-coalesce" ;;
    bare) printf on > "$d/seed/.github/site-land-coalesce" ;;
    off) printf 'off\n' > "$d/seed/.github/site-land-coalesce" ;;
    double) printf 'on\n\n' > "$d/seed/.github/site-land-coalesce" ;;
    space) printf 'on \n' > "$d/seed/.github/site-land-coalesce" ;;
    exec) printf 'on\n' > "$d/seed/.github/site-land-coalesce"; chmod +x "$d/seed/.github/site-land-coalesce" ;;
    link) printf 'on\n' > "$d/seed/enabled"; ln -s ../enabled "$d/seed/.github/site-land-coalesce" ;;
  esac
  command git -C "$d/seed" add -A; command git -C "$d/seed" commit -qm base
  command git -C "$d/seed" push -q "$d/origin.git" main
  command git clone -q "$d/origin.git" "$WS"
  G=(git -C "$WS"); MAIN_REF=refs/batch/main
  START=$(command git -C "$WS" rev-parse HEAD)
  command git -C "$WS" update-ref "$MAIN_REF" "$START"
  ROOT=$here; SPLIT=""; CLAIM=c202612230000001; BOT_NAME=bot; BOT_EMAIL=bot@test; SITE=http://fixture.invalid
  LAND_STOP_FILE=.github/land-audit-stop; N=1; REMOTE=0; auth=()
  PATHS=(proofs/s2.lean); [[ $move != parent && $move != reduction ]] || PATHS=(proofs/s2.R1.H1.lean)
  SEQ=(1); HANDLE=(alice); ENTRY=(entry1); AGENT=(test); MODEL=(test); KIND=(proofs); STATUS=(A)
  VERDICT=(accepted); BLOB=("$(printf proof | command git -C "$WS" hash-object -w --stdin)")
  declare -A LANDED_AT=() ENVC=() REFUSED=() KEEP=() REASON=() RETRY=() OWN_PUSH=()
  declare -A LAND_STOP_SEEN=() RSAMPLE=() RSENT=() RMATCH=() RMIS=() RQUEUED=() CHECKED=() HZACC=()
  CLAIMS=(""); SLOW=(0); RUNF=(0); NOLOCAL=0; LAND_AUDIT_ON=1
  LANE_PEND_KEY=""; LANES_USED=0; deadline=0; LAND_WAIT_T0=0; land_wait_max=1800
  BATCH_PUSH_GAP=0; SITE_PUSH_MAX=8; SITE_COALESCE_WAIT_MIN=0
  : > "$BC/own-landed"; echo 100000 > "$d/clock"; : > "$d/plans"; : > "$d/pushes"
  source "$fx/landing.sh"
  source "$here/tools/site_batch_remote.sh"
  r_params; r_acc=land; r_until=103000; r_tail=0
  # Real plan and tree construction; only external services and scheduling are stubbed.
  eval "$(declare -f plan | sed '1s/plan/production_plan/')"
  plan() { echo plan >> "$d/plans"; production_plan "$@"; }
  date() {
    if [[ $* == +%s ]]; then
      # A frozen clock must not let a broken wait hang the suite. Mark, then stop the claim.
      local ticks=0; [[ ! -f $d/ticks ]] || read -r ticks < "$d/ticks"
      ticks=$(( ticks + 1 )); echo "$ticks" > "$d/ticks"
      if (( ticks > 150 )); then touch "$d/spin" "$BC/lease.gone"; fi
      cat "$d/clock"
    else command date "$@"; fi
  }
  sleep() {
    echo "$1" >> "$d/sleeps"; echo "$(( $(cat "$d/clock") + $1 ))" > "$d/clock"
    echo 0 > "$d/ticks"
    [[ $name != leasegone ]] || touch "$BC/lease.gone"
  }
  log() { echo "$*" >&2; }
  lease_until() { echo "${EXPIRY:-103600}"; }
  prev_landing() { return 1; }
  merger_yield_for() { echo 0; }; merger_push_ok() { return 0; }
  gap_wait_for() { echo 0; }; main_tips() { MAIN_TIPS=(); }
  queue_api() {
    if [[ -e $BC/lease.gone || ( $move == lostlease && -e $d/moved ) ]]; then printf '{"held":[]}'
    elif [[ $move == partiallease && -e $d/moved ]]; then printf '{"held":[1]}'
    else printf '{"held":[1,2,3,4,5,6,7,8]}'; fi
  }
  on_tree() { local x; x=$("${G[@]}" ls-tree "$1" -- "$2") || return 2; [[ -n $x ]]; }
  die() { echo "$*" >&2; exit 1; }
  token() { echo fixture; }
  curl() { cat >> "$d/rechecks"; echo 503; }   # retain unacknowledged mismatches in the real outbox
  lane_wait() { echo pending; }               # publisher transport only; recovery/guards stay real
  # Change the real remote immediately before a push, after retip's fetch. Its lease must refuse that push.
  git() {
    if [[ " $* " == *" push -q origin "*"refs/heads/main"* ]]; then
      echo push >> "$d/pushes"
      if [[ $move != none && ! -e $d/moved ]]; then
        touch "$d/moved"
        case $move in
          overlap|restore|parent) echo changed > "$d/seed/statements/s2.lean" ;;
          reduction) echo changed > "$d/seed/reductions/s2.R1.lean" ;;
          switchoff) printf 'off\n' > "$d/seed/.github/site-land-coalesce" ;;
          path) mkdir -p "$d/seed/proofs"; echo theirs > "$d/seed/proofs/s2.lean" ;;
          rules) mkdir -p "$d/seed/tools"; echo changed > "$d/seed/tools/lint.py" ;;
          review|community)
            mkdir -p "$d/seed/content"; local review=open_review
            [[ $move != community ]] || review=community_review
            printf '{"flagged":{"s2":{}}}\n' > "$d/seed/content/$review.json" ;;
          audit) echo stop > "$d/seed/.github/land-audit-stop" ;;
          *) echo unrelated > "$d/seed/README.md" ;;
        esac
        command git -C "$d/seed" add -A; command git -C "$d/seed" commit -qm moved
        if [[ $move == restore ]]; then
          echo original > "$d/seed/statements/s2.lean"
          command git -C "$d/seed" commit -qam restored
        fi
        command git -C "$d/seed" push -q "$d/origin.git" main
        command git -C "$d/seed" rev-parse HEAD > "$d/moved-tip"
        if [[ $move == pending_race ]]; then
          printf '2 entry2 statements/n1.lean\n' | outbox_put offered earlier key - || exit 92
        fi
      elif [[ $move == twice && ! -e $d/moved-twice ]]; then
        touch "$d/moved-twice"; echo again >> "$d/seed/README.md"
        command git -C "$d/seed" commit -qam again; command git -C "$d/seed" push -q "$d/origin.git" main
        command git -C "$d/seed" rev-parse HEAD > "$d/moved-tip"
      fi
      # An actual successful push must have exactly the remote's advertised tip as its sole parent.
      local c=${!#}; c=${c%:refs/heads/main}
      local remote; remote=$(command git --git-dir="$d/origin.git" rev-parse main)
      if [[ $(command git -C "$WS" rev-parse "$c^") == "$remote" ]]; then
        [[ $(command git -C "$WS" rev-list --parents -n 1 "$c" | wc -w) == 2 ]] || exit 90
      fi
    fi
    if [[ $move == unread && -e $d/moved && " $* " == *" log --format= --no-renames --name-only -m "* ]]; then return 128; fi
    if [[ $move == buildfail && -e $d/moved && ! -e $d/buildfailed && " $* " == *" commit-tree "* ]]; then touch "$d/buildfailed"; return 128; fi
    command git "$@"
  }
  # timeout is normally an external process; preserve the deterministic git wrapper here.
  timeout() {
    [[ ${1:-} != -k ]] || shift 2
    local seconds=$1; shift
    [[ $1 != fake_lf ]] || printf '%s %s\n' "$seconds" "$r_until" >> "$d/poll-budgets"
    "$@"
  }
  # Production r_poll -> r_lf -> r_result -> r_verdict; a fake checking-server transport only.
  LF=(fake_lf)
  fake_lf() {
    [[ $1 == events ]] || return 94
    echo "$*" >> "$d/polls"
    local elapsed=$4 events='[]' k result
    [[ $name != leasegone && $name != growing && $name != drain ]] || elapsed=5
    if [[ $name == mismatch ]]; then
      [[ -s $(recheck_outbox_file) && -s $d/rechecks ]] || touch "$d/mismatch-late"
    fi
    sleep "$elapsed"
    if [[ $name == silent ]]; then printf '{"status":503}'; return; fi
    if [[ $name == growing || $name == drain || ( $name == sync && $(cat "$d/clock") -ge 100550 ) ]]; then
      for (( k=1; k<N; k++ )); do
        if [[ $name == sync ]]; then result='{"verdict":"fault","reason":"server: main checkout is behind oma_commit"}'
        else result=$(jq -nc --arg ec "$START" '{verdict:"accepted",env_commit:$ec,env_pinned:true,parity:"reviewed",checks:["compile"]}'); fi
        events=$(jq -nc --argjson es "$events" --arg id "s$k" --argjson r "$result" '$es + [{type:"job.done",data:{id:$id,result:$r}}]')
      done
    fi
    jq -nc --argjson es "$events" '{status:200,body:{events:$es,next_after:1,batch_done:false}}'
  }
  add_files() {
    N=$1
    for (( k=1; k<N; k++ )); do
      PATHS[$k]=statements/n$k.lean; VERDICT[$k]=$2; KIND[$k]=statements; STATUS[$k]=A
      BLOB[$k]=${BLOB[0]}; SEQ[$k]=$(( k+1 )); HANDLE[$k]=alice; ENTRY[$k]=entry$(( k+1 ))
      SLOW[$k]=0; RUNF[$k]=0; CLAIMS[$k]=""
      RSTATE[$k]=sent; RBAT[$k]=batch; RBASE[$k]=$START; BYID[s$k]=$k
    done
    RB=(batch); RAFTER[batch]=0
  }
  LAND_FINAL=1
  case $name in
    off_*) SITE_COALESCE_WAIT_MIN=1 ;;
    tiny) SITE_COALESCE_WAIT_MIN=1 ;;
    rewait|leasegone) SITE_COALESCE_WAIT_MIN=1 ;;
    threshold) SITE_COALESCE_WAIT_MIN=1; SITE_COALESCE_MIN_FILES=1 ;;
    decimal) SITE_COALESCE_WAIT_MIN=0001; SITE_COALESCE_MIN_FILES=0008 ;;
    defaults) unset SITE_COALESCE_WAIT_MIN ;;
    deadline) SITE_COALESCE_WAIT_MIN=1; deadline=100179 ;;
    lease) SITE_COALESCE_WAIT_MIN=1; EXPIRY=100179 ;;
    wavebound) SITE_COALESCE_WAIT_MIN=1; land_until=100179 ;;
    growing) SITE_COALESCE_WAIT_MIN=1; add_files 8 "" ;;
    drain|mismatch) SITE_COALESCE_WAIT_MIN=1 ;;
    tail) SITE_COALESCE_WAIT_MIN=10; deadline=100900; r_tail=600 ;;
    silent) SITE_COALESCE_WAIT_MIN=10; r_lost=4 ;;
    sync) SITE_COALESCE_WAIT_MIN=10 ;;
    empty_remote) SITE_COALESCE_WAIT_MIN=1; REMOTE=1; LAND_FINAL=0 ;;
    no_remote) SITE_COALESCE_WAIT_MIN=1; LAND_FINAL=0 ;;
    final_remote) SITE_COALESCE_WAIT_MIN=1; REMOTE=1; add_files 2 "" ;;
    partiallease|pending_race) add_files 2 accepted ;;
  esac
  case $name in
    decimal|rewait|leasegone|defaults|deadline|lease|wavebound|threshold|growing|drain|mismatch|tail|silent|sync)
      REMOTE=1; LAND_FINAL=0; (( N > 1 )) || add_files 2 "" ;;
  esac
  [[ $move != audit ]] || ENVC[0]=$START
  if [[ $name == mismatch ]]; then
    add_files 3 ""; VERDICT[2]=defer; RSAMPLE[2]=1; RMIS[2]='Lean mismatch'
  fi
  if [[ $name == pending_other || $name == pending_same ]]; then
    cl=earlier; [[ $name != pending_same ]] || cl=$CLAIM
    printf '1 entry1 proofs/s2.lean\n' | outbox_put offered "$cl" key - || exit 92
  fi
  if [[ $name == rewait ]]; then land_coalesce_wait 2> "$d/wait-log"; land_coalesce_wait 2>> "$d/wait-log"; fi
  land_accepted > "$d/out" 2> "$d/log"
  [[ ! -e $d/spin ]] || return 93
  printf '%s\n' "${VERDICT[@]}" > "$d/verdicts"
  printf '%s\n' "${REASON[@]}" > "$d/reasons"
  printf '%s\n' "${RSYNC[1]:-0} ${RSYNCAT[1]:-0} $r_until ${#RFIN[@]}" > "$d/remote-state"
  command git --git-dir="$d/origin.git" rev-parse main > "$d/tip"
  command git --git-dir="$d/origin.git" log -1 --format=%s main > "$d/subject"
  command git --git-dir="$d/origin.git" rev-parse --verify 'main^' > "$d/parent" 2>/dev/null || :
  if [[ -n ${LANDED_AT[0]:-} ]]; then
    [[ $(command git --git-dir="$d/origin.git" rev-parse "main:${PATHS[0]}") == "${BLOB[0]}" ]] || return 91
  fi
  printf '%s\n' "${LANDED_AT[0]:-}" > "$d/landed"
)
check() {
  local name=$1 mode=$2 move=$3 plans=$4 landed=$5
  run_case "$name" "$mode" "$move" || { fail "$name: landing loop failed"; tail -4 "$fx/$name/log"; }
  local d="$fx/$name" n
  n=$(wc -l < "$d/plans" | tr -d ' ')
  [[ $n == "$plans" ]] || fail "$name: $n plans, expected $plans"
  if [[ $landed == yes ]]; then
    [[ -s $d/tip && $(cat "$d/tip") == "$(cat "$d/landed")" ]] || fail "$name: not pushed/recorded"
    [[ ! -e $d/moved-tip || $(cat "$d/parent") == "$(cat "$d/moved-tip")" ]] || fail "$name: not on advertised tip"
  else [[ -z $(cat "$d/landed") ]] || fail "$name: overlapping file landed"; fi
}
if [[ ${SITE_COALESCE_TEST_OFF_ONLY:-0} == 1 ]]; then
  for mode in absent off double space exec link; do
    check "off_$mode" "$mode" disjoint 2 yes
    [[ ! -e $fx/off_$mode/sleeps || $(wc -l < "$fx/off_$mode/sleeps") == 1 ]] || fail "$mode: coalescing wait with switch off"
    # Stable byte-for-byte transcript for comparing this file against HEAD's landing implementation.
    for f in plans tip parent subject landed log; do
      sed "s|$fx|FIXTURE|g" "$fx/off_$mode/$f"
    done
  done
  (( FAILS == 0 )); exit $?
fi
check disjoint on disjoint 1 yes
check exact_on bare disjoint 1 yes
check overlapping on overlap 2 no
check own_path on path 2 no
# Known pre-existing issue: plan checks only the immediate prerequisite for local checks.
# Do not bless a nested proof landing after its ancestor statement changed (see REPORT-FIX1.md).
check reduction on reduction 2 no
check switchoff on switchoff 2 yes
check lostlease on lostlease 1 no
check partiallease on partiallease 2 yes
[[ $(cat "$fx/partiallease/verdicts") == $'accepted\nlapsed' && $(cat "$fx/partiallease/subject") == '[site] 1 files (claim c202612230000001)' ]] || fail 'partial lease loss: wrong retry files'
! command git --git-dir="$fx/partiallease/origin.git" cat-file -e main:statements/n1.lean 2>/dev/null || fail 'partial lease loss: unleased file landed'
for move in review community audit; do
  check "$move" on "$move" 2 no
  grep -q 'planned again' "$fx/$move/log" || fail "$move: did not re-plan"
done
grep -q 'flagged in review' "$fx/review/reasons" || fail 'review guard did not run'
grep -q 'land audit stop' "$fx/audit/reasons" || fail 'audit guard did not run'
check pending_other on none 2 no
check pending_same on none 0 no
[[ ! -s $fx/pending_other/pushes && ! -s $fx/pending_same/pushes ]] || fail 'pending publisher receipt was pushed'
check pending_race on pending_race 2 yes
[[ $(cat "$fx/pending_race/subject") == '[site] 1 files (claim c202612230000001)' ]] || fail 'pending publisher receipt in reused plan landed'
! command git --git-dir="$fx/pending_race/origin.git" cat-file -e main:statements/n1.lean 2>/dev/null || fail 'pending publisher path landed'
check restored on restore 2 yes
check rules on rules 2 no
check unread on unread 2 yes
check buildfail on buildfail 2 yes
check twice on twice 2 yes   # a reused push failing again falls back to today's plan
for mode in absent off double space exec link; do check "off_$mode" "$mode" disjoint 2 yes; done
check tiny on none 1 yes
[[ $(cat "$fx/tiny/clock") == 100000 ]] || fail 'tiny: waited with final local checks'
for name in no_remote final_remote empty_remote; do
  check "$name" on none 1 yes
  [[ $(cat "$fx/$name/clock") == 100000 && ! -e $fx/$name/polls && ! -e $fx/$name/sleeps ]] || fail "$name: waited without checks that can finish"
done
for name in decimal rewait; do
  check "$name" on none 1 yes
  [[ $(cat "$fx/$name/clock") == 100060 ]] || fail "$name: not one minute total"
done
check threshold on none 1 yes
[[ ! -e $fx/threshold/sleeps ]] || fail 'configured threshold: waited with enough files'
check leasegone on none 0 no
[[ $(cat "$fx/leasegone/clock") == 100005 ]] || fail 'lost lease: kept waiting'
check defaults on none 1 yes
[[ $(cat "$fx/defaults/clock") == 100600 ]] || fail 'defaults: did not wait ten minutes'
for name in deadline lease wavebound; do
  check "$name" on none 1 yes
  [[ ! -e $fx/$name/sleeps ]] || fail "$name: waited near bound"
done
check growing on none 1 yes
[[ $(cat "$fx/growing/clock") == 100005 && $(cat "$fx/growing/subject") == '[site] 8 files (claim c202612230000001)' ]] || fail 'growing: did not collect/check ready files and land at threshold'
check drain on none 1 yes
[[ $(cat "$fx/drain/clock") == 100005 && $(cat "$fx/drain/subject") == '[site] 2 files (claim c202612230000001)' ]] || fail 'drain: waited after the last in-flight result'
check tail on none 1 yes
[[ $(cat "$fx/tail/clock") == 100300 && ! -e $fx/tail/spin ]] || fail 'tail: spun past the polling deadline'
[[ $(cat "$fx/tail/remote-state") == '0 0 103000 1' ]] || fail 'tail: lost the real final poll'
check silent on none 1 yes
[[ $(cat "$fx/silent/clock") == 100025 && $(wc -l < "$fx/silent/polls") == 1 && ! -e $fx/silent/spin ]] || fail 'silence: polled or spun past the silence limit'
check sync on none 1 yes
[[ $(cat "$fx/sync/remote-state") == '1 100650 103000 0' && $(cat "$fx/sync/clock") == 100560 ]] || fail 'sync: coalescing shortened the verdict retry budget or kept waiting'
[[ $(cat "$fx/defaults/remote-state") == '0 0 103000 0' ]] || fail 'coalescing consumed the real final poll or changed r_until'
[[ $(tail -1 "$fx/defaults/poll-budgets") == '20 103000' ]] || fail 'poll call was not cut separately from r_until'
check mismatch on none 1 yes
[[ ! -e $fx/mismatch/mismatch-late ]] || fail 'mismatch was not persisted/reported before coalescing'
jq -e 'select(.seq == 3 and .match == false)' "$fx/mismatch/ws/.git/oma-recheck-outbox.jsonl" > /dev/null || fail 'unacknowledged mismatch not durable'
# The disabled feature must not introduce waits, even with nonzero default configuration.
! grep -q coalesce "$fx/off_absent/log" || fail 'absent switch changed logs'
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo 'site land coalesce: all checks passed'
