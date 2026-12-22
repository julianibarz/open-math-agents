#!/usr/bin/env bash
# Replay the real site, single-batch and grouped-batch landing loops against a file:// origin. Only the checks,
# queue/API and clocks are stubbed; fetch, ls-remote, commit construction, retip and push/leases use real git.
# Count ALL landing-loop remote operations (fetch + ls-remote + push, including PR-head and refused-push reads).
# Checkout/checking setup is excluded equally with the rollback switch off and on.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fail() { echo "FAIL: $*" >&2; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
unset GH_TOKEN BATCH_MAIN_REF BATCH_PUSH_STAMP
REALGIT=${REALGIT:-$(command -v git)}; export REALGIT

landing_tree() {
  local idx tree blob
  idx=$(mktemp "$BC/index.XXXXXX") || return 1
  blob=$(printf 'accepted\n' | "$REALGIT" -C "$WS" hash-object -w --stdin)
  GIT_INDEX_FILE=$idx "$REALGIT" -C "$WS" read-tree "$1" &&
    GIT_INDEX_FILE=$idx "$REALGIT" -C "$WS" update-index --add --cacheinfo "100644,$blob,statements/new.lean" &&
    tree=$(GIT_INDEX_FILE=$idx "$REALGIT" -C "$WS" write-tree) || { rm -f "$idx"; return 1; }
  rm -f "$idx"; echo "$tree"
}
batch_commit() { git -C "$WS" commit-tree "$(landing_tree "$1")" -p "$1" -p "$HEAD_SHA" -m '[batch] fixture'; }
# --land-group invokes each checked member in a subprocess. Replace only that member's checks with a saved verdict.
if [[ -n ${BATCH_LAND_ONE:-} ]]; then
  read -r base parent paths <<< "$BATCH_LAND_ONE"
  mkdir -p "$BC"; echo statements/new.lean >> "$paths"
  batch_commit "$parent"; exit $?
fi

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
source "$here/tools/batch_lib.sh"
for f in land_accepted lu_cap lu_fetch retip enqueue refusal_kind; do
  eval "$(sed -n "/^$f() {/,/^}/p" "$here/tools/site_batch.sh")"
  declare -F "$f" >/dev/null || fail "missing $f"
done
eval "$(grep -E '^(drop_head|requeue_postponed|lu_over|lu_sleep|yield_stamp)\(\)' "$here/tools/site_batch.sh")"
eval "$(sed -n '/^yield_capped() {/,/^}/p' "$here/tools/site_batch.sh")"
# Execute the production batch loops, so their refresh invalidation and every wait/continue are under test too.
group_loop=$(sed -n '/^    members=(); merged=0;/,/^    # Through the publisher/p' "$here/tools/batch_pr.sh" | sed '$d')
single_loop=$(sed -n '/^  for (( try = 1; try <= 20 && hs == 0; try++ )); do/,/^  if (( LANES_USE )); then/p' "$here/tools/batch_pr.sh" | sed '$d')
[[ -n $group_loop && -n $single_loop ]] || fail 'batch loops not found'

mkdir -p "$T/bin"
cat > "$T/bin/git" <<'SH'
#!/usr/bin/env bash
case " $* " in
  *" fetch "*)
    echo fetch >> "$FX/reads"
    [[ " $* " == *" --negotiation-tip=HEAD "* && " $* " == *"+refs/heads/main:"* ]] || {
      echo 'unexpected fetch without main negotiation' >&2; exit 1;
    }
    if [[ -e $FX/fetch-fail ]]; then rm "$FX/fetch-fail"; exit 128; fi ;;
  *" ls-remote "*)
    echo ls >> "$FX/reads" ;;
  *" push "*)
    echo push >> "$FX/reads"
    if [[ -e $FX/refuse ]]; then
      rm "$FX/refuse"; echo 'error: rejected (stale info) (fixture)' >&2; exit 1
    fi
    if [[ -e $FX/race ]]; then
      rm "$FX/race"; "$REALGIT" --git-dir="$FX/origin.git" update-ref refs/heads/main "$RACE_TIP"
    fi ;;
esac
exec "$REALGIT" "$@"
SH
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"

# Queue/checking stubs leave one accepted file. The production loop still decides when and on which main to push it.
log() { echo "$*" >&2; }
die() { fail "$*"; }
recheck_report() { :; }; accept_shadow() { :; }; prev_landing() { return 1; }; lane_restore_pending() { :; }
time_left() { return 0; }; land_wait_over() { return 1; }; land_wait_reaches() { return 1; }
publisher_lanes_on() { return 1; }; land_hold_until() { echo 0; }; queue_api() { echo '{"held":[1]}'; }
lu_flags() { return 0; }; outbox_file() { return 1; }; path_reserve_on_commit() { return 1; }
land_finish() { :; }; with_files() { landing_tree "$1"; }; message() { echo '[site] fixture'; }
plan() { LANDED=(0); }; plan_landing() { LANDED=(0); }; head_still_checked() { return 0; }
group_open_same() { return 0; }; group_took_late() { return 1; }; reserve_before_push() { return 0; }
merger_push_ok() {
  merger_push_s=150
  if [[ $SCENARIO == opening && ! -e $FX/opened ]]; then touch "$FX/opened"; return 1; fi
  return 0
}
merger_yield_for() { if [[ $SCENARIO == yield && $WAITS -lt 2 ]]; then echo 1; else echo 0; fi; }
gap_wait_for() {
  if [[ $SCENARIO == gap || $SCENARIO == moved ]]; then
    if (( WAITS < 2 )); then echo 1; else echo 0; fi
  else echo 0; fi
}
sleep() {
  echo "$1" >> "$FX/sleeps"
  WAITS=$(( WAITS + 1 ))
  if [[ $SCENARIO == moved && $WAITS == 1 ]]; then
    "$REALGIT" --git-dir="$FX/origin.git" update-ref refs/heads/main "$MOVED"
  fi
}

setup() {
  export FX=$T/$1 WS=$T/$1/ws BC=$T/$1/bc
  mkdir -p "$BC"; : > "$FX/reads"; : > "$FX/sleeps"
  "$REALGIT" init -q -b main "$FX/src"
  echo base > "$FX/src/README"
  "$REALGIT" -C "$FX/src" add -A; "$REALGIT" -C "$FX/src" commit -qm base
  OLDER=$("$REALGIT" -C "$FX/src" rev-parse HEAD)
  echo discardable > "$FX/src/discarded"
  "$REALGIT" -C "$FX/src" add -A; "$REALGIT" -C "$FX/src" commit -qm 'before landing'
  BASE=$("$REALGIT" -C "$FX/src" rev-parse HEAD)
  echo concurrent > "$FX/src/other"
  "$REALGIT" -C "$FX/src" add -A; "$REALGIT" -C "$FX/src" commit -qm concurrent
  MOVED=$("$REALGIT" -C "$FX/src" rev-parse HEAD)
  "$REALGIT" -C "$FX/src" checkout -qb pr "$BASE"
  mkdir -p "$FX/src/statements"; echo accepted > "$FX/src/statements/new.lean"
  "$REALGIT" -C "$FX/src" add -A; "$REALGIT" -C "$FX/src" commit -qm pr
  HEAD_SHA=$("$REALGIT" -C "$FX/src" rev-parse HEAD); export HEAD_SHA
  "$REALGIT" clone -q --bare "$FX/src" "$FX/origin.git"
  "$REALGIT" --git-dir="$FX/origin.git" update-ref refs/pull/7/head "$HEAD_SHA"
  "$REALGIT" --git-dir="$FX/origin.git" update-ref refs/heads/main "$BASE"
  "$REALGIT" clone -q -b main "file://$FX/origin.git" "$WS"
  G=(git -C "$WS"); BOT_NAME=t; BOT_EMAIL=t@t
}
run_fixture() (
  local landing_kind=$1 scenario=$2 mode=$3
  setup "$landing_kind-$scenario-$mode"
  export LANE_MAIN_REFRESH_ONCE=$mode
  SCENARIO=$scenario; WAITS=0
  [[ $scenario != refused ]] || touch "$FX/refuse"
  if [[ $scenario == rewind || $scenario == race ]]; then
    touch "$FX/race"; export RACE_TIP=$MOVED
    [[ $scenario != rewind ]] || RACE_TIP=$OLDER
  fi
  land_until=0; yield_waits=0; gap_waits=0; land_yield_t0=0
  FLAGS_UNKNOWN=0; LANDED=(); PATHS=(statements/new.lean); auth=(); MERGED=""; C=""
  if [[ $landing_kind == site ]]; then
    SPLIT=""; N=1; VERDICT=(accepted); LANDED_AT=(); REFUSED=(0); CLAIM=fixture; SEQ=(1)
    LAND_FINAL=1; LANES_USED=0; LANE_PEND_KEY=""; pushes=0; iters=0; lapsed=0; stop=""
    any_landed=0; github_up=0; probes=0; TRIED_C=(); TRIED_I=(); POSTPONED=(); POSTPONE_S=0
    proof_rules=(); LAND_STOP_FILE=.github/land-audit-stop
    declare -A ENVC=() OWN_PUSH=() ONLY=() PENDING=() KEPT_BEFORE=()
    land_accepted
    [[ ${LANDED_AT[0]:-} ]] || fail "$landing_kind/$scenario/$mode did not land"
  elif [[ $landing_kind == batch ]]; then
    hs=0; PR=7; LANES_USE=0; HEAD_MOVED=0
    eval "$single_loop"
    [[ -n $MERGED ]] || fail "$landing_kind/$scenario/$mode did not land"
  else
    set -- 7
    eval "$group_loop"
    (( merged )) || fail "$landing_kind/$scenario/$mode did not land"
  fi
  [[ $("$REALGIT" --git-dir="$FX/origin.git" show main:statements/new.lean) == accepted ]] || fail 'landing tree'
  local expected=$BASE
  [[ $scenario != moved && $scenario != race ]] || expected=$MOVED
  [[ $scenario != rewind ]] || expected=$OLDER
  [[ $("$REALGIT" --git-dir="$FX/origin.git" rev-parse main^1) == "$expected" ]] || fail "$landing_kind/$scenario/$mode stale parent"
  local fetches reads attempts total
  fetches=$(grep -c '^fetch$' "$FX/reads"); reads=$(grep -c '^ls$' "$FX/reads"); attempts=$(grep -c '^push$' "$FX/reads")
  total=$(( fetches + reads + attempts ))
  local want_fetch=1 want_ls=0 want_push=1
  if (( mode == 0 )); then
    [[ $landing_kind != site && $landing_kind != group ]] || want_fetch=2
  fi
  [[ $scenario != gap && $scenario != moved && $scenario != yield ]] || want_fetch=$(( want_fetch + 2 ))
  if [[ $scenario == opening ]]; then
    want_fetch=$(( want_fetch + 1 ))
    [[ $landing_kind != site || $mode != 0 ]] || want_fetch=$(( want_fetch + 1 ))
  fi
  if [[ $scenario == refused || $scenario == race || $scenario == rewind ]]; then
    want_push=2; want_ls=1; want_fetch=$(( want_fetch + 1 ))
    [[ $landing_kind != site || $mode != 0 ]] || want_fetch=$(( want_fetch + 1 ))
    if [[ $landing_kind != site ]]; then
      [[ $WAITS == 1 && $(cat "$FX/sleeps") =~ ^[123]$ ]] ||
        fail "$landing_kind/$scenario/$mode: lease race did not use short backoff: $(cat "$FX/sleeps")"
    fi
  fi
  # Single-batch attempts also read the PR head, once per iteration (including waits/retries).
  [[ $landing_kind != batch ]] || want_ls=$(( want_ls + want_fetch ))
  [[ $fetches == "$want_fetch" && $reads == "$want_ls" && $attempts == "$want_push" ]] ||
    fail "$landing_kind/$scenario/$mode: total=$total (fetch=$fetches ls=$reads push=$attempts); want $want_fetch/$want_ls/$want_push"
  [[ $scenario != gap && $scenario != moved && $scenario != yield ]] || [[ $WAITS == 2 ]] || fail 'not two waits'
  printf '%s %s %s %s\n' "$total" "$fetches" "$reads" "$attempts" > "$FX/count"
)

FAILS=0
printf 'landing scenario total[fetch/ls-remote/push]: switch=0 -> switch=1\n'
for kind in site batch group; do
  for scenario in clean gap moved refused yield opening race; do
    for mode in 0 1; do
      run_fixture "$kind" "$scenario" "$mode" > "$T/$kind-$scenario-$mode.log" 2>&1 || {
        cat "$T/$kind-$scenario-$mode.log" >&2; FAILS=$(( FAILS + 1 ));
      }
    done
    if [[ -s $T/$kind-$scenario-0/count && -s $T/$kind-$scenario-1/count ]]; then
      read -r before bf bl bp < "$T/$kind-$scenario-0/count"
      read -r after af al ap < "$T/$kind-$scenario-1/count"
      (( after <= before )) || fail "$kind/$scenario: total remote operations increased: $before -> $after"
      printf '%-5s %-8s %s[%s/%s/%s] -> %s[%s/%s/%s]\n' "$kind" "$scenario" "$before" "$bf" "$bl" "$bp" "$after" "$af" "$al" "$ap"
    fi
  done
  # Rewinds additionally check the enabled lease's safety. The original batch push had no lease and could restore
  # discarded commits, so rollback is not an equivalent successful landing for this safety-only fixture.
  run_fixture "$kind" rewind 1 > "$T/$kind-rewind.log" 2>&1 || {
    cat "$T/$kind-rewind.log" >&2; FAILS=$(( FAILS + 1 ));
  }
done
(( FAILS == 0 )) || fail "$FAILS replay failures"

# Required refreshes fetch directly, even when unchanged; failed fetches retry, and the observation clock starts at
# the fetch. Custom refs and the site's wave deadline retain their original behavior.
(
  setup helpers; unset LANE_MAIN_REFRESH_ONCE
  land_until=0
  lu_fetch || fail 'initial fetch'
  merger_t0=1
  lu_fetch || fail 'unchanged wait fetch'
  [[ $(grep -c '^fetch$' "$FX/reads") == 2 && $merger_t0 -gt 1 ]] || fail 'wait fetch/observation time'
  touch "$FX/fetch-fail"
  lu_fetch && fail 'failed fetch accepted'
  lu_fetch || fail 'fetch retry'
  [[ $(grep -c '^fetch$' "$FX/reads") == 4 && $(grep -c '^ls$' "$FX/reads") == 0 ]] || fail 'retry must fetch directly'
  BATCH_MAIN_REF=refs/batch/fixture-main
  lu_fetch || fail 'custom main ref'
  [[ $("$REALGIT" -C "$WS" rev-parse "$BATCH_MAIN_REF") == "$BASE" ]] || fail 'custom ref was not fetched'
  LIVE=$BASE; C=none
  retip || fail 'custom ref retip'
  [[ $(wc -l < "$FX/reads") == 5 ]] || fail 'retip added a remote operation'
  n=$(wc -l < "$FX/reads"); land_until=$(( $(date +%s) - 1 ))
  lu_fetch && fail 'expired wave refreshed main'
  [[ $(wc -l < "$FX/reads") == "$n" ]] || fail 'expired wave made a git request'
) || fail 'helper checks'

# Retip reuses the fetched main without contacting origin, even when origin has moved since planning. The lease
# rejects that move (replayed above). An explicitly refreshed tip can still rebuild/replan; rollback fetches again.
(
  setup retip; unset LANE_MAIN_REFRESH_ONCE
  land_until=0; SPLIT=""; SCENARIO=clean; WAITS=0; gap_waits=0
  proof_rules=(); LAND_STOP_FILE=.github/land-audit-stop; LANDED=(0); PATHS=(statements/new.lean); declare -A ENVC=()
  lu_fetch || fail 'retip initial fetch'
  LIVE=$BASE; C=none
  retip || fail 'unchanged retip'
  [[ $(wc -l < "$FX/reads") == 1 ]] || fail 'retip contacted unchanged main'
  "$REALGIT" --git-dir="$FX/origin.git" update-ref refs/heads/main "$MOVED"
  retip || fail 'retip did not reuse fetched main'
  [[ $LIVE == "$BASE" && $(wc -l < "$FX/reads") == 1 ]] || fail 'retip contacted moved main'
  lu_fetch || fail 'next attempt fetch'
  retip || fail 'retip did not take the fetched advance'
  [[ $LIVE == "$MOVED" && $("$REALGIT" -C "$WS" rev-parse "$C^") == "$MOVED" && $(grep -c '^fetch$' "$FX/reads") == 2 ]] || fail 'retip not on true tip'
  watched=$C
  "$REALGIT" -C "$WS" push -q origin "$watched:refs/heads/main"
  lu_fetch || fail 'watched path fetch'
  rc=0; retip || rc=$?
  [[ $rc == 2 && $LIVE == "$MOVED" ]] || fail 'retip ignored a watched path'
  "$REALGIT" --git-dir="$FX/origin.git" update-ref refs/heads/main "$BASE"
  lu_fetch || fail 'rewind fetch'
  rc=0; retip || rc=$?
  [[ $rc == 2 && $LIVE == "$MOVED" ]] || fail 'retip ignored a rewind'
  [[ $(wc -l < "$FX/reads") == 4 ]] || fail 'retip added remote operations'
  LIVE=$BASE
  LANE_MAIN_REFRESH_ONCE=0 retip || fail 'rollback retip fetch'
  [[ $(wc -l < "$FX/reads") == 5 ]] || fail 'rollback did not fetch'
  touch "$FX/fetch-fail"
  rc=0; LANE_MAIN_REFRESH_ONCE=0 retip || rc=$?
  [[ $rc == 1 ]] || fail 'rollback accepted a failed fetch'
  # A lease is never permission to push a non-descendant; rollback keeps the original argument list.
  land_main_lease "$MOVED" "$BASE" 2>/dev/null && fail 'non-fast-forward plan allowed'
  LANE_MAIN_REFRESH_ONCE=0 land_main_lease "$MOVED" "$BASE" || fail 'rollback lease helper'
  (( ${#MAIN_LEASE[@]} == 0 )) || fail 'rollback added a lease'
) || fail 'retip checks'
[[ $(grep -cF "LANE_MAIN_REFRESH_ONCE: \${{ vars.LANE_MAIN_REFRESH_ONCE || '1' }}" "$here/.github/workflows/batch-pr.yml") == 2 ]] || fail 'workflow switch missing'
[[ $(grep -cF "LANE_MAIN_REFRESH_ONCE: \${{ vars.LANE_MAIN_REFRESH_ONCE || '1' }}" "$here/.github/workflows/site-gate.yml") == 1 ]] || fail 'site-gate workflow switch missing'
echo 'lane main refresh: all checks passed'
