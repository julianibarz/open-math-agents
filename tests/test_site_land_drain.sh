#!/usr/bin/env bash
# Socket-free regressions for the landing drain. Real workers, local Git ancestry and the landing loop;
# only server responses, admission and time are fixtures. The HTTP integration replay remains in case 107.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
source "$here/tools/site_batch_remote.sh"
SITE_LAND_DRAIN=1   # (the unit cases below exercise the drain; the replay sets 0 or 1 itself; unset is off)
for fn in enqueue land_wait land_accepted lu_fetch accept_shadow accept_index_commit; do
  eval "$(sed -n "/^$fn() {/,/^}/p" "$here/tools/site_batch.sh")"
done
eval "$(grep '^drop_head() ' "$here/tools/site_batch.sh")"
for fn in merger_params merger_group merger_state merger_yield_for merger_push_ok; do
  eval "$(sed -n "/^$fn() {/,/^}/p" "$here/tools/batch_lib.sh")"
done
log() { :; }
time_left() { (( deadline == 0 || $(date +%s) + ${1:-0} <= deadline )); }
git init -q -b main "$fx/repo"
G=(git -C "$fx/repo")
tree=$("${G[@]}" mktree < /dev/null)
old=$("${G[@]}" commit-tree "$tree" -m old)
new=$("${G[@]}" commit-tree "$tree" -p "$old" -m new)
other=$("${G[@]}" commit-tree "$tree" -p "$old" -m other)

# An imported accept releases a sync hold immediately, and cannot regress RSRV or switch it to a sibling.
(
  BC="$fx/import"; mkdir -p "$BC"; N=3; PATHS=(a b held); r_acc=land; r_lost=300; deadline=0; land_until=0
  declare -A ENVC=() CHECKED=() HZACC=() PASSED=() PENDING=() LANDED_AT=() SMALL=() LT=() KEPT_BEFORE=()
  RB=(b); RBAT=([1]=b); ttries=0; races=0; RSRV=$old
  r_verdict() { VERDICT[$1]=accepted; ENVC[$1]=$env; r_srv_advance "$env"; }
  r_poll() { r_land_result 1 e30=; RDONE[b]=1; }
  RSYNCAT[2]=$(( $(date +%s) + 600 )); RSYNCB[2]=$new
  r_srv_has "${RSYNCB[2]}" && exit 1
  for env in "$new" "$new" "$old" "$other"; do
    VERDICT=(accepted '' ''); REASON=('' '' ''); RSTATE=([1]=sent); RDONE=(); Q=(0); S=(); PENDING=([0]=q)
    r_land_drain $(( $(date +%s) + 10 ))
    [[ ${RSTATE[1]} == got && $RSRV == "$new" && ${Q[0]} == '0 1' ]] || exit 1
  done
  (( ${RSYNCAT[2]} > $(date +%s) )) && r_srv_has "${RSYNCB[2]}"
) || fail "imported environment did not advance the sync watermark monotonically"

# The switch: unset (the workflow's default) drains nothing; =1 drains the same state (positive control).
(
  unset SITE_LAND_DRAIN
  BC="$fx/off"; mkdir -p "$BC"; N=3; PATHS=(a b held); r_acc=land; r_lost=300; deadline=0; land_until=0
  declare -A ENVC=() CHECKED=() HZACC=() PASSED=() PENDING=() LANDED_AT=() SMALL=() LT=() KEPT_BEFORE=()
  RB=(b); RBAT=([1]=b); ttries=0; races=0; RSRV=$old; env=$new
  r_verdict() { VERDICT[$1]=accepted; ENVC[$1]=$env; r_srv_advance "$env"; }
  r_poll() { echo polled >> "$BC/polled"; r_land_result 1 e30=; RDONE[b]=1; }
  VERDICT=(accepted '' ''); REASON=('' '' ''); RSTATE=([1]=sent); RDONE=(); Q=(0); S=(); PENDING=([0]=q)
  r_land_drain $(( $(date +%s) + 10 ))
  [[ ! -e $BC/polled && ${RSTATE[1]} == sent ]] || exit 1
  SITE_LAND_DRAIN=1 r_land_drain $(( $(date +%s) + 10 ))
  [[ -e $BC/polled && ${RSTATE[1]} == got ]] || exit 2
) || fail "SITE_LAND_DRAIN unset is not off (or =1 does not drain): rc=$?"

# Slow ancestry runs only in the bounded worker. Two accepts finish, the next check is killed at cut, and the
# parent imports the results before the slot with one log read, without repeating Git or reading caller stdin.
(
  BC="$fx/slow-git"; mkdir -p "$BC"; N=4; PATHS=(a b c d); r_acc=land; r_lost=300; deadline=0; land_until=0
  declare -A ENVC=() CHECKED=() HZACC=() PASSED=() PENDING=([0]=q) LANDED_AT=() SMALL=() LT=() KEPT_BEFORE=()
  VERDICT=(accepted '' '' ''); REASON=('' '' '' ''); RSTATE=([1]=sent [2]=sent [3]=sent); RB=(b); Q=(0); S=()
  RSRV=$old; r_silent=299; ttries=0; races=0; parent=$BASHPID
  slow_git() {
    printf '%s\n' "$BASHPID" >> "$BC/git-calls"
    [[ ${GIT_NO_LAZY_FETCH:-} == 1 ]] || return 1
    sleep 3 & printf '%s\n' "$!" >> "$BC/children"; wait "$!"
    command git "$@"
  }
  G=(slow_git -C "$fx/repo")
  r_verdict() {
    local ec=$new; [[ $1 != 3 ]] || ec=$other
    r_srv_advance "$ec"; VERDICT[$1]=accepted; ENVC[$1]=$ec; PASSED[$1]=1
    echo "accepted $1" >&2
  }
  r_poll() {
    if IFS= read -r input; then : > "$BC/stdin-read"; fi
    r_ok; r_land_result 1 e30=; r_land_result 2 e30=; r_land_result 3 e30=; RDONE[b]=1
  }
  cat() { [[ $BASHPID != "$parent" ]] || echo cat >> "$BC/cat-calls"; command cat "$@"; }
  slot=$(( EPOCHSECONDS + 5 )); r_land_drain "$slot" <<< caller-input
  (( EPOCHSECONDS < slot )) || exit 1
  [[ ${RSTATE[1]} == got && ${RSTATE[2]} == got && ${PASSED[1]}${PASSED[2]} == 11 ]] || exit 1
  [[ ${RSTATE[3]} == sent && -z ${VERDICT[3]} ]] || exit 1
  [[ $RSRV == "$new" && $r_silent == 0 && ${Q[0]} == '0 1 2' && ! -e $BC/stdin-read ]] || exit 1
  [[ $(wc -l < "$BC/git-calls") == 2 && $(wc -l < "$BC/cat-calls") == 1 ]] || exit 1
  while read -r owner; do [[ $owner != "$parent" ]] || exit 1; done < "$BC/git-calls"
  sleep 0.1
  while read -r child; do kill -0 "$child" 2>/dev/null && exit 1; done < "$BC/children"
  # Equal environments never need Git, even if it is slow.
  r_srv_advance "$new"
  [[ $(wc -l < "$BC/git-calls") == 2 ]]
) || fail "slow ancestry escaped the worker budget, repeated on import, or consumed caller input"

# Expire the import clock while reading the second of three completed accepts. The first is already queued;
# the rest retain their event ownership and are recovered by a normal poll. No per-file clock process is needed.
(
  BC="$fx/import-cut"; mkdir -p "$BC"; N=4; PATHS=(a b c d); r_acc=land; r_lost=300; deadline=0; land_until=0
  declare -A ENVC=() CHECKED=() HZACC=() PASSED=() PENDING=([0]=q) LANDED_AT=() SMALL=() LT=() KEPT_BEFORE=()
  VERDICT=(accepted '' '' ''); REASON=('' '' '' ''); RSTATE=([1]=sent [2]=sent [3]=sent)
  RB=(b); RAFTER=([b]=7); Q=(0); S=(); RSRV=$old; ttries=0; races=0; parent=$BASHPID; imports=0
  r_verdict() { r_srv_advance "$old"; VERDICT[$1]=accepted; ENVC[$1]=$old; }
  r_poll() {
    local i result_fn=${2:-r_result}
    r_ok
    for i in 1 2 3; do [[ ${RSTATE[$i]} != sent ]] || "$result_fn" "$i" e30=; done
    RDONE[b]=1; RAFTER[b]=99
  }
  start=$EPOCHSECONDS; slot=$(( start + 10 )); unset EPOCHSECONDS; EPOCHSECONDS=$start
  read() {
    local rc=0; builtin read "$@" || rc=$?
    if [[ $BASHPID == "$parent" && $* == '-r k ec passed srv' ]]; then
      imports=$(( imports + 1 )); (( imports != 2 )) || EPOCHSECONDS=$slot
    fi
    return "$rc"
  }
  r_land_drain "$slot"
  [[ ${Q[0]} == '0 1' && ${RSTATE[1]} == got && ${RSTATE[2]} == sent && ${RSTATE[3]} == sent ]] || exit 1
  [[ -z ${VERDICT[2]}${VERDICT[3]}${PENDING[2]:-}${PENDING[3]:-}${RDONE[b]:-} && ${RAFTER[b]} == 7 ]] || exit 1
  (( imports == 2 )) || exit 1
  r_poll
  [[ ${VERDICT[2]} == accepted && ${VERDICT[3]} == accepted && ${RAFTER[b]} == 99 ]]
) || fail "import ran past the slot or lost the remaining normal-poll results"

# Real successful polls reset the parent's liveness even when empty or interrupted during validation. The next
# transient failure starts a new silence interval, rather than losing a server that just answered.
for response in accepted empty interrupted; do
(
  BC="$fx/alive-$response"; mkdir -p "$BC"; N=2; PATHS=(a b); r_acc=land; r_lost=10; deadline=0; land_until=0
  declare -A ENVC=() CHECKED=() HZACC=() PASSED=() PENDING=([0]=q) LANDED_AT=() SMALL=() LT=() KEPT_BEFORE=()
  VERDICT=(accepted ''); REASON=('' ''); RSTATE=([1]=sent); RB=(b); RBAT=([1]=b); BYID=([s1]=1); RAFTER=([b]=0)
  Q=(0); S=(); RSRV=$old; ttries=0; races=0; r_silent=10
  r_verdict() {
    [[ $response != interrupted ]] || sleep 30
    r_srv_advance "$old"; VERDICT[$1]=accepted; ENVC[$1]=$old
  }
  lf_ok() {
    if [[ $response == empty ]]; then printf '{"status":200,"body":{"events":[],"batch_done":true}}\n'
    else printf '{"status":200,"body":{"events":[{"type":"job.done","data":{"id":"s1","result":{}}}],"batch_done":true}}\n'; fi
  }
  LF=(lf_ok); r_land_drain $(( EPOCHSECONDS + 3 ))
  (( r_silent == 0 )) && [[ -z ${RDONE[b]:-} && ${RAFTER[b]} == 0 ]] || exit 1
  if [[ $response == accepted ]]; then [[ ${RSTATE[1]} == got ]] || exit 1
  else [[ ${RSTATE[1]} == sent && -z ${VERDICT[1]} ]] || exit 1; fi
  r_lf() { printf '{"status":503}\n'; }
  sleep() { :; }
  r_poll
  (( r_silent >= 5 && r_silent <= r_lost ))
) || fail "successful $response drain poll did not reset the parent's liveness"
done

# Sampling remains owned by the normal poll, unless the hosted path has already disabled runner rechecks.
(
  BC="$fx/sampling"; mkdir -p "$BC"; N=2; PATHS=(a b); r_acc=land; r_lost=300; deadline=0; land_until=0
  declare -A ENVC=() CHECKED=() HZACC=() PASSED=() PENDING=([0]=q) LANDED_AT=() SMALL=() LT=() KEPT_BEFORE=()
  VERDICT=(accepted ''); REASON=('' ''); RSTATE=([1]=sent); RB=(b); Q=(0); S=(); RSRV=$old; ttries=0; races=0
  r_verdict() { r_srv_advance "$old"; VERDICT[$1]=accepted; ENVC[$1]=$old; }
  r_poll() { : > "$BC/polled"; r_ok; r_land_result 1 e30=; RDONE[b]=1; }
  RECHECK_ONE_IN=1; r_early=0; r_land_drain $(( EPOCHSECONDS + 10 ))
  [[ ! -e $BC/polled && ${RSTATE[1]} == sent && ${Q[0]} == 0 ]] || exit 1
  r_early=1; r_land_drain $(( EPOCHSECONDS + 10 ))
  [[ -e $BC/polled && ${RSTATE[1]} == got && ${Q[0]} == '0 1' ]]
) || fail "drain skipped sampling or blocked the hosted-only path"

# Repeated drains behind a kept/split/retried head coalesce only clean tails; no cursor is imported.
(
  BC="$fx/groups"; mkdir -p "$BC"; N=5; PATHS=(a b c d e); r_acc=land; r_lost=300; deadline=0; land_until=0
  declare -A ENVC=() CHECKED=() HZACC=() PASSED=() PENDING=() LANDED_AT=() SMALL=() LT=() KEPT_BEFORE=()
  RB=(b); RSRV=$old
  r_verdict() { VERDICT[$1]=accepted; ENVC[$1]=$old; r_srv_advance "$old"; }
  r_poll() { r_land_result "$arrival" e30=; RDONE[b]=1; RAFTER[b]=99; }
  for mode in fresh split retry race kept small_tail retry_tail kept_tail; do
    VERDICT=(accepted '' '' accepted ''); REASON=('' '' '' '' ''); RSTATE=([1]=sent [2]=sent [4]=sent)
    Q=(0); S=(); PENDING=([0]=q); SMALL=(); LT=(); KEPT_BEFORE=(); ttries=0; races=0; REFUSED=(0 0 0 0 1)
    case $mode in
      split) SMALL[0]=2 ;; retry) ttries=1 ;; race) races=1 ;; kept) KEPT_BEFORE[0]=1 ;;
      *_tail) SMALL[0]=2; Q+=(3); PENDING[3]=q
        case $mode in small_tail) SMALL[3]=2 ;; retry_tail) LT[3]=1 ;; kept_tail) KEPT_BEFORE[3]=1 ;; esac ;;
    esac
    for arrival in 1 2 4; do
      RDONE=(); RAFTER=([b]=7)
      r_land_drain $(( $(date +%s) + 10 ))
      [[ ${RAFTER[b]} == 7 && -z ${RDONE[b]:-} ]] || exit 1
    done
    [[ ${S[*]} == 4 && ${PENDING[4]} == s && ${PENDING[1]} == q && ${PENDING[2]} == q ]] || exit 1
    case $mode in
      fresh) [[ ${#Q[@]} == 1 && ${Q[0]} == '0 1 2' ]] ;;
      *_tail) [[ ${#Q[@]} == 3 && ${Q[0]} == 0 && ${Q[1]} == 3 && ${Q[2]} == '1 2' ]] ;;
      *) [[ ${#Q[@]} == 2 && ${Q[0]} == 0 && ${Q[1]} == '1 2' ]] ;;
    esac || exit 1
  done
) || fail "drains fragmented a clean tail or reunited refused groups"

# A stale normal-poll deadline cannot remove error backoff. Lost servers and RFIN at the run's tail do no work.
(
  BC="$fx/errors"; mkdir -p "$BC"; N=1; VERDICT=(''); RSTATE=([0]=sent); RB=(b); RBAT=([0]=b); RAFTER=([b]=0)
  Q=(0); r_acc=land; r_lost=10; deadline=0; land_until=0; ttries=0; races=0
  declare -A SMALL=() LT=() KEPT_BEFORE=()
  lf_error() { echo poll >> "$BC/polls"; printf '{"status":503}\n'; }
  LF=(lf_error)
  # Record the sleep without spending wall time; r_poll must still charge its backoff and stop the worker.
  sleep() { echo "$1" >> "$BC/sleeps"; }
  r_until=$(( $(date +%s) - 1 ))
  r_land_drain $(( $(date +%s) + 4 ))
  [[ $(wc -l < "$BC/polls") == 1 && $(cat "$BC/sleeps") == 5 && $r_silent == 0 ]] || exit 1
  rm "$BC/polls" "$BC/sleeps"
  mktemp() { : > "$BC/temp-created"; command mktemp "$@"; }
  for mode in lost final; do
    r_silent=0; deadline=0; RFIN=()
    if [[ $mode == lost ]]; then r_silent=11
    else deadline=$(( $(date +%s) + 2 )); RFIN[b]=1; fi
    start=$SECONDS; r_land_drain $(( $(date +%s) + 10 ))
    (( SECONDS - start < 2 )) && [[ ! -e $BC/polls && ! -e $BC/sleeps ]] || exit 1
    [[ $mode != lost || ! -e $BC/temp-created ]] || exit 1
  done
) || fail "drain spun on an error, lost server or exhausted final poll"

# Replay the landing loop itself, with real local fetches/pushes and a virtual clock. A new merger group and site
# index appear during the wait. A late shadow request costs 31 virtual seconds, enough to miss a 15 s slice's opening.
for shadow in 0 1; do
for mode in gap merger; do
for drain in 0 1; do
(
  BC="$fx/replay-$shadow-$mode-$drain"; mkdir -p "$BC"; WS="$BC/ws"
  git init -q --bare -b main "$BC/origin.git"
  "${G[@]}" push -q "$BC/origin.git" "$old:refs/heads/main"
  git clone -q "$BC/origin.git" "$WS"
  G=(git -C "$WS")
  # Two-parent commits make the real merger-turn helpers recognize the old and new groups.
  side=$(git -C "$fx/repo" commit-tree "$tree" -p "$old" -m side)
  main0=$(git -C "$fx/repo" commit-tree "$tree" -p "$old" -p "$side" -m 'group (#1)')
  git -C "$fx/repo" push -q "$BC/origin.git" "$main0:refs/heads/main"
  "${G[@]}" fetch -q origin '+refs/heads/main:refs/batch/main'
  moved=$(git -C "$fx/repo" commit-tree "$tree" -p "$main0" -p "$new" -m 'group (#2)')
  echo "$main0" > "$BC/index"
  start=$(date +%s); echo "$start" > "$BC/clock"
  date() { if [[ $* == +%s ]]; then cat "$BC/clock"; else command date "$@"; fi; }
  advance() { echo $(( $(date +%s) + $1 )) > "$BC/clock"; }
  move_main() {
    [[ -e $BC/moved ]] && return 0
    git -C "$fx/repo" push -q "$BC/origin.git" "$moved:refs/heads/main" || exit 1
    echo "$moved" > "$BC/index"; touch "$BC/moved"
  }
  sleep() { move_main; advance "$1"; }
  N=8; PATHS=(a b c d e f g h); VERDICT=(accepted accepted '' '' '' '' '' ''); REASON=('' '' '' '' '' '' '' '')
  declare -A ENVC=() CHECKED=() HZACC=([0]=1 [1]=1) ASHADOW=() PASSED=() LANDED_AT=() RMIS=()
  declare -A SMALL=() LT=() KEPT_BEFORE=() PENDING=() ONLY=() OWN_PUSH=()
  TRIED_C=(); TRIED_I=(); auth=(); REFUSED=(); SEQ=(1 2 3 4 5 6 7 8)
  for (( k=0; k<N; k++ )); do echo '{}' > "$BC/v.$k.json"; done
  RSTATE=([2]=sent [3]=sent [4]=sent [5]=sent [6]=sent [7]=sent); RB=(b); RDONE=(); RSRV=$main0
  r_verdict() { VERDICT[$1]=accepted; ENVC[$1]=$main0; r_srv_advance "$main0"; }
  r_poll() { move_main; for k in 2 3 4 5 6 7; do r_land_result "$k" e30=; done; RDONE[b]=1; }
  SITE_LAND_DRAIN=$drain; SITE_ACCEPT_SHADOW=$shadow; r_acc=land; r_lost=300
  SPLIT=''; REMOTE=1; LAND_FINAL=0; LANE_PEND_KEY=''; LANES_USED=0; land_until=0; deadline=0
  pushes=0; iters=0; lapsed=0; stop=''; CLAIM=test; BOT_NAME=t; BOT_EMAIL=t@t; SITE=fixture
  BATCH_PUSH_STAMP="$BC/stamp"; BATCH_PUSH_GAP=10; BATCH_MERGER_SLICE=15; BATCH_MERGER_YIELD=600
  [[ $mode == merger ]] || BATCH_MERGER_YIELD=0
  token() { echo fixture; }
  curl() {
    cat > /dev/null; echo request >> "$BC/http"
    if [[ -e $BC/moved ]]; then advance 31; fi
    jq -nc --arg c "$(cat "$BC/index")" '{ok:true,state:{pending:null,commit:$c}}'
  }
  accept_files() { echo '[]'; }
  recheck_outbox_pending() { return 1; }
  recheck_report() { :; }
  prev_landing() { return 1; }
  lane_restore_pending() { :; }
  land_wait_over() { return 1; }
  land_wait_reaches() { return 1; }
  lu_over() { return 1; }
  lu_cap() { echo "$1"; }
  main_tips() { MAIN_TIPS=(); }
  publisher_lanes_on() { return 1; }
  yield_capped() { (( yield_waits < 2 )); }
  yield_stamp() { :; }
  gap_wait_for() { if [[ ! -e $BC/moved ]]; then echo 10; else echo 0; fi; }
  land_hold_until() { echo 0; }
  queue_api() { echo '{"held":[1,2,3,4,5,6,7,8]}'; }
  lu_flags() { return 0; }
  plan() { LANDED=(); for i in ${Q[0]}; do [[ -n ${LANDED_AT[$i]:-} ]] || LANDED+=("$i"); done; FLAGS_UNKNOWN=0; }
  outbox_file() { return 1; }
  with_files() {
    local at=$1 idx blob; shift
    GIT_INDEX_FILE="$BC/git-index" "${G[@]}" read-tree "$at" || return 1
    for idx; do
      blob=$(printf 'file %s\n' "$idx" | "${G[@]}" hash-object -w --stdin) || return 1
      GIT_INDEX_FILE="$BC/git-index" "${G[@]}" update-index --add --cacheinfo 100644 "$blob" "${PATHS[$idx]}" || return 1
    done
    GIT_INDEX_FILE="$BC/git-index" "${G[@]}" write-tree
  }
  message() { echo "[site] ${#LANDED[@]} files"; }
  retip() { return 0; }
  path_reserve_on_commit() { return 1; }
  requeue_postponed() { :; }
  land_finish() { :; }
  land_accepted
  elapsed=$(( $(date +%s) - start ))
  slot_calls=0; [[ ! -e $BC/http ]] || slot_calls=$(wc -l < "$BC/http")
  # With draining off the normal poll supplies the six late accepts in a second wave.
  if (( ! drain )); then
    for k in 2 3 4 5 6 7; do VERDICT[$k]=accepted; HZACC[$k]=1; RSTATE[$k]=got; done
    land_accepted
  fi
  sizes=$(while read -r commit; do
    git --git-dir="$BC/origin.git" diff-tree --no-commit-id --name-only -r "$commit" | wc -l
  done < <(git --git-dir="$BC/origin.git" log --reverse --format=%H --grep='^\[site\]' "$main0..main") | xargs)
  expected='2 6'; (( ! drain )) || expected=8
  [[ $sizes == "$expected" ]] || exit 1
  [[ $(git --git-dir="$BC/origin.git" ls-tree -r --name-only main | xargs) == 'a b c d e f g h' ]] || exit 1
  ! "${G[@]}" show-ref --verify --quiet refs/batch/accept-main || exit 1
  calls=0; [[ ! -e $BC/http ]] || calls=$(wc -l < "$BC/http")
  (( slot_calls == 2 * shadow && calls == 2 * shadow * (2 - drain) )) || exit 1
  expected_wait=10; [[ $mode != merger ]] || expected_wait=15
  (( elapsed == expected_wait )) || exit 1
  echo "landing replay shadow=$shadow $mode drain=$drain: files/push [$sizes], slot ${elapsed}s, shadow reads before first push $slot_calls"
) || fail "landing replay shadow=$shadow $mode drain=$drain"
done
done
done
echo 'site land drain: all checks passed'
