#!/usr/bin/env bash
# tools/merger_loop.sh start-up restore of the dedicated writer's reviews (tools/writer_admission.py restore), run as the
# loop runs it. 18 Dec, 15:07Z: restarted in place (MERGER_RESUME=1) after new tools on main, the new version found a
# review-rows/<run>.<attempt> file the dispatcher had rewritten with a later queue form of a review the store holds (same
# run, head and attempt; another url, updated time and mode field) and exited on "writer admission deferred
# (ValueError)": no merger for 80 minutes. A restart in place now restores that row from the store; a cold start keeps
# refusing any difference, and a warm one any file that is not the same review. The store is a stand-in psql that
# answers the restore's three reads (completed, replay, waiting) from fixed rows.
# Round 2 (Codex/Neon): a store failure (transient) is retried with bounded backoff, a refusal (exit 3) is not; either
# way a restart in place saves the state before it exits. Run with the loop's own restore_durable_writer and its start
# block; sleep, the clock and state_save are stand-ins.
# Round 3 (Codex/Neon): the budget is checked before each attempt and each attempt runs under timeout with what is left
# (a slow or hung restore cannot pass the cap); a configuration or usage error is final (exit 3); line counts compare
# as numbers (BSD wc pads them).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/bin" "$T/root/base"
ln -s "$repo/tools" "$T/root/base/tools"
HEAD_SHA=$(printf '%040d' 7)
STORED=$'b19-000000000000\t'"$HEAD_SHA"$'\t3\thttps://github.com/o/r/actions/runs/101#pr-19-000000000000\t2026-12-18T14:00:00Z\tsuccess\tbatch #19\tbatch'
LATER=$'b19-000000000000\t'"$HEAD_SHA"$'\t3\thttps://github.com/o/r/actions/runs/202#pr-19-000000000000\t2026-12-18T14:40:00Z\tsuccess\tbatch #19\tbatch'
OTHER_HEAD=$'b19-000000000000\t'"$(printf '%040d' 8)"$'\t3\turl\t2026-12-18T14:40:00Z\tsuccess\tbatch #19\tbatch'
KEY=b19-000000000000.3
# the stand-in store: one PR review of #19 returned to the ordinary journal (disposition retry), so in replay() only
python3 - "$T/bin/psql" "$STORED" "$HEAD_SHA" <<'PY'
import json, sys
path, queue_row, head = sys.argv[1:]
row = dict(id=1, lane='pr', pr=19, head=head, path='proofs/x.lean', disposition='retry', queue_row=queue_row)
with open(path, 'w') as out:
    out.write(f'#!{sys.executable}\nimport sys\nquery = sys.stdin.read()\n'
              f'if "replay()" in query:\n    print({json.dumps(json.dumps(row))})\n')
PY
chmod +x "$T/bin/psql"
export PATH="$T/bin:$PATH"
# a dedicated-store run, as tools/merger_loop.sh configure_durable_writer exports it (the URL is never dialled here)
unset OMA_WRITER_PG_CA_FILE
export OMA_WRITER_PG_URL='postgresql://merger:pw@store.invalid/handoff' OMA_DEDICATED_WRITER_STORE=1
# the restore as tools/merger_loop.sh runs it at start-up: its restore_durable_writer and the start's own block (from
# the condition to its fi), not copies
loop="$repo/tools/merger_loop.sh"
source <(sed -n '/^restore_durable_writer() {$/,/^}$/p' "$loop")
declare -F restore_durable_writer > /dev/null
block=$(awk '/^if \[\[ \$\{OMA_DEDICATED_WRITER_STORE:-\} == 1 \]\]; then$/ { on = 1 } on { print } on && /^fi$/ { exit }' "$loop")
[[ $block == *restore_durable_writer* && $block == *state_save* ]]
load_durable_writer_hints() { :; }
state_save() { echo saved >> "$T/saves"; }
echo 1000000 > "$T/clock"
date() { if [[ $* == '-u +%s' ]]; then cat "$T/clock"; else command date "$@"; fi; }
sleep() { echo "$1" >> "$T/sleeps"; echo $(( $(cat "$T/clock") + $1 )) > "$T/clock"; }
# every attempt's budget (the real timeout runs it; with $T/short it fires after 2 real seconds whatever the budget)
timeout() {
  [[ $1 == -k && $2 == 5 ]] || { echo "timeout called as: $1 $2" >&2; return 99; }
  echo "$3" >> "$T/budgets"
  if [[ -e $T/short ]]; then command timeout -k 1 2 "${@:4}"; else command timeout "$@"; fi
}
lines() { echo $(( $(wc -l < "$1") )); }
# a process the timeout killed is gone (given a moment to be reaped: kill -0 still finds a zombie)
gone() {
  local n stat
  for n in $(seq 50); do
    stat=$(ps -o stat= -p "$1" 2> /dev/null) || stat=
    [[ -n $stat && $stat != Z* ]] || return 0
    command sleep 0.1
  done
  echo "process $1 outlived its timeout" >&2; return 1
}
END=$(( 1000000 + 19500 ))
startup() { : > "$T/saves"; : > "$T/sleeps"; : > "$T/budgets"; ( cd "$ROOT" && OMA_DEDICATED_WRITER_STORE=1 && eval "$block" ) 2> "$T/err"; }
fresh() {  # $1 the live review row's content (empty: no file)
  rm -rf "$T/root/review-rows" "$T/root/writer-turns" "$T/root/done"
  mkdir -p "$T/root/review-rows" "$T/root/done"
  [[ -z $1 ]] || printf '%s\n' "$1" > "$T/root/review-rows/$KEY"
}
ROOT="$T/root"

# cold start (a new job): no live file, the row comes from the store
fresh ""; ( unset MERGER_RESUME; startup )
[[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" && $(cat "$ROOT/writer-turns/$KEY") == $'19\tproofs/x.lean' ]]

# the incident: restarted in place with the dispatcher's later form of the row. Before the fix this exited 1.
fresh "$LATER"; MERGER_RESUME=1 startup
[[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" && $(cat "$ROOT/writer-turns/$KEY") == $'19\tproofs/x.lean' ]]
grep -qx "writer admission: review row $KEY restored from the store over a later queue form of it" "$T/err"
[[ -e "$ROOT/writer-pending.tsv" ]]

# the same live file on a cold start is still refused, and the message now names the refusal (fixed text only)
fresh "$LATER"; if ( unset MERGER_RESUME; startup ); then echo "a cold start accepted a differing row"; exit 1; fi
grep -qx 'writer admission deferred (ValueError): durable request and saved queue row disagree' "$T/err"
[[ $(cat "$ROOT/review-rows/$KEY") == "$LATER" ]]

# warm, but not the same review (another head under this run key, or not one queue row): refused, file kept
for bad in "$OTHER_HEAD" "$LATER"$'\n'"$LATER" "garbage"; do
  fresh "$bad"; if MERGER_RESUME=1 startup; then echo "a warm start accepted a different review"; exit 1; fi
  grep -qx 'writer admission deferred (ValueError): durable request and saved queue row disagree' "$T/err"
  [[ $(cat "$ROOT/review-rows/$KEY") == "$bad" && ! -e "$ROOT/writer-turns/$KEY" ]]
done

# the identical row, warm or cold: kept as it is
for resume in "" 1; do fresh "$STORED"; MERGER_RESUME=$resume startup; [[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" ]]; done

# a refusal is final: one try, no sleep, and a restart in place saves the state before it exits (a cold start does not)
for resume in "" 1; do
  fresh "$OTHER_HEAD"; rc=0; MERGER_RESUME=$resume startup || rc=$?
  [[ $rc == 1 && ! -s "$T/sleeps" ]]
  [[ $(grep -c '^writer admission deferred' "$T/err") == 1 ]]
  grep -qx 'merger: durable writer restore refused' "$T/err"
  [[ $(lines "$T/saves") == "${resume:-0}" ]] || { echo "restart in place: state saved $(lines "$T/saves") times" >&2; exit 1; }
done
python3 -I "$repo/tools/writer_admission.py" restore "$ROOT" 2> /dev/null && exit 1 || [[ $? == 3 ]]

# a store blip: the first two reads fail (exit 1, not 3), then the store answers. Retried with backoff, then restored.
mv "$T/bin/psql" "$T/bin/psql.real"
printf '#!/bin/sh\nn=$(cat "%s/fails" 2>/dev/null || echo 0)\nif [ "$n" -lt 2 ]; then echo $((n + 1)) > "%s/fails"; echo "FATAL: password authentication failed for user secret" >&2; exit 2; fi\nexec "%s/bin/psql.real" "$@"\n' "$T" "$T" "$T" > "$T/bin/psql"
chmod +x "$T/bin/psql"
fresh "$LATER"; MERGER_RESUME=1 startup
[[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" && $(cat "$ROOT/writer-turns/$KEY") == $'19\tproofs/x.lean' ]]
[[ $(cat "$T/sleeps") == $'5\n10' && ! -s "$T/saves" ]]
[[ $(grep -c '^merger: durable writer restore failed (exit 1); retrying in' "$T/err") == 2 ]]
# a store failure stays unnamed beyond its type (no psql output on the log)
[[ $(grep -c '^writer admission deferred (RuntimeError)$' "$T/err") == 2 ]] && ! grep -q secret "$T/err"

# a store that stays down: bounded backoff (5, 10, 20, 40, then 60 s) for at most 300 s, then the exit, with the state
# saved on a restart in place
printf '#!/bin/sh\nexit 2\n' > "$T/bin/psql"
fresh ""; rc=0; MERGER_RESUME=1 startup || rc=$?
[[ $rc == 1 && $(paste -sd' ' "$T/sleeps") == '5 10 20 40 60 60 60' && $(lines "$T/saves") == 1 ]]
# each attempt had what was left of the 300 s: 300, then less by each sleep before it
[[ $(paste -sd' ' "$T/budgets") == '300 295 285 265 225 165 105 45' ]]
grep -qx 'merger: durable writer restore still failing (exit 1), giving up' "$T/err"
# ... and never past 10 minutes before the job's end
END=$(( $(cat "$T/clock") + 700 ))
fresh ""; rc=0; ( unset MERGER_RESUME; startup ) || rc=$?
[[ $rc == 1 && $(paste -sd' ' "$T/sleeps") == '5 10 20 40' && ! -s "$T/saves" ]]
END=$(( $(cat "$T/clock") + 500 ))
fresh ""; rc=0; MERGER_RESUME=1 startup || rc=$?
# (round 3: no budget at all, so no attempt either: one could run past the cap)
[[ $rc == 1 && ! -s "$T/sleeps" && ! -s "$T/budgets" && $(lines "$T/saves") == 1 ]]
grep -qx 'merger: durable writer restore: no time left before the deadline, giving up' "$T/err"
# and an unknown flag is refused (a refusal: exit 3)
rc=0; python3 -I "$repo/tools/writer_admission.py" restore "$ROOT" --warm 2> "$T/err" || rc=$?
[[ $rc == 3 ]]
grep -qx 'writer admission deferred (ValueError): invalid admission command' "$T/err"
if python3 -I "$repo/tools/writer_admission.py" snapshot "$ROOT" --resume 2> "$T/err"; then exit 1; fi

# Round 3. A slow store: each attempt itself takes time (the stand-in psql moves the clock 100 s on, then fails). The
# budget is checked before each attempt, not only after a failure: 300 s, then 195, then 85; the third ends past the
# window (t+315), so no fourth attempt and no sleep after it.
END=$(( $(cat "$T/clock") + 19500 ))
printf '#!/bin/sh\necho $(( $(cat "%s/clock") + 100 )) > "%s/clock"\nexit 2\n' "$T" "$T" > "$T/bin/psql"
fresh ""; t0=$(cat "$T/clock"); rc=0; MERGER_RESUME=1 startup || rc=$?
[[ $rc == 1 && $(paste -sd' ' "$T/budgets") == '300 195 85' && $(paste -sd' ' "$T/sleeps") == '5 10' ]]
[[ $(( $(cat "$T/clock") - t0 )) == 315 && $(lines "$T/saves") == 1 ]]
grep -qx 'merger: durable writer restore still failing (exit 1), giving up' "$T/err"
# one attempt that takes longer than the whole window: no second attempt
printf '#!/bin/sh\necho $(( $(cat "%s/clock") + 400 )) > "%s/clock"\nexit 2\n' "$T" "$T" > "$T/bin/psql"
fresh ""; rc=0; ( unset MERGER_RESUME; startup ) || rc=$?
[[ $rc == 1 && $(paste -sd' ' "$T/budgets") == 300 && ! -s "$T/sleeps" && ! -s "$T/saves" ]]

# A hung restore (psql never answers). With budget left the timeout is a transient failure: here the first attempt is
# cut off (after 2 real seconds) and retried, and the second, with the store back, restores the row.
printf '#!/bin/sh\nif [ ! -e "%s/hung" ]; then : > "%s/hung"; echo $$ > "%s/hung.pid"; exec sleep 600; fi\nexec "%s/bin/psql.real" "$@"\n' \
  "$T" "$T" "$T" "$T" > "$T/bin/psql"
: > "$T/short"; rm -f "$T/hung"
fresh "$LATER"; MERGER_RESUME=1 startup
rm -f "$T/short"
[[ $(cat "$ROOT/review-rows/$KEY") == "$STORED" && $(cat "$T/sleeps") == 5 && $(lines "$T/budgets") == 2 ]]
grep -qx 'merger: durable writer restore timed out after 300s' "$T/err"
grep -qx 'merger: durable writer restore failed (exit 124); retrying in 5s' "$T/err"
gone "$(cat "$T/hung.pid")"
# With no budget left after it, the timeout is final, and a restart in place still saves the state: the whole window is
# 2 s here (MERGER_RESTORE_RETRY), and the real timeout ends the hung attempt.
printf '#!/bin/sh\necho $$ > "%s/hung.pid"\nexec sleep 600\n' "$T" > "$T/bin/psql"
fresh ""; rc=0; started=$SECONDS; MERGER_RESTORE_RETRY=2 MERGER_RESUME=1 startup || rc=$?
[[ $rc == 1 && $(paste -sd' ' "$T/budgets") == 2 && ! -s "$T/sleeps" && $(lines "$T/saves") == 1 ]]
(( SECONDS - started < 30 ))
grep -qx 'merger: durable writer restore timed out after 2s' "$T/err"
grep -qx 'merger: durable writer restore still failing (exit 124), giving up' "$T/err"
gone "$(cat "$T/hung.pid")"

# A configuration or usage error is final (exit 3): one try, no sleep, the store never asked. No store URL in a
# dedicated-store run, a URL that does not parse, a CA file with no PEM certificate, no root.
printf '#!/bin/sh\necho asked >> "%s/asked"\nexit 2\n' "$T" > "$T/bin/psql"
ca="$T/ca.pem"
for case in no-url bad-url empty-ca bad-ca; do
  printf 'not a certificate\n' > "$ca"
  rm -f "$T/asked"; fresh ""; rc=0
  case $case in
    no-url) ( unset OMA_WRITER_PG_URL; MERGER_RESUME=1 startup ) || rc=$?; why='no dedicated writer database configured';;
    bad-url) ( OMA_WRITER_PG_URL='postgresql://merger:pw@store.invalid:notaport/handoff' MERGER_RESUME=1 startup ) || rc=$?
             why='invalid dedicated writer database URL';;
    empty-ca) : > "$ca"; ( export OMA_WRITER_PG_CA_FILE="$ca"; MERGER_RESUME=1 startup ) || rc=$?; why='invalid dedicated writer CA file';;
    bad-ca) printf -- '-----BEGIN CERTIFICATE-----\nnot*base64\n-----END CERTIFICATE-----\n' > "$ca"
            ( export OMA_WRITER_PG_CA_FILE="$ca"; MERGER_RESUME=1 startup ) || rc=$?; why='invalid dedicated writer CA file';;
  esac
  [[ $rc == 1 && $(lines "$T/budgets") == 1 && ! -s "$T/sleeps" && $(lines "$T/saves") == 1 && ! -e "$T/asked" ]] \
    || { echo "$case: rc $rc, $(lines "$T/budgets") attempts" >&2; exit 1; }
  grep -qx "writer admission deferred (ValueError): $why" "$T/err" && grep -qx 'merger: durable writer restore refused' "$T/err"
  ! grep -q notaport "$T/err"
done
# a well-formed CA file passes (the store is then asked: a transient failure)
python3 -I -c 'import ssl, sys; open(sys.argv[1], "w").write(ssl.DER_cert_to_PEM_cert(bytes.fromhex("3003020101")))' "$ca"
rm -f "$T/asked"; rc=0; OMA_WRITER_PG_CA_FILE="$ca" python3 -I "$repo/tools/writer_admission.py" restore "$ROOT" 2> "$T/err" || rc=$?
[[ $rc == 1 && -e "$T/asked" ]] && grep -qx 'writer admission deferred (RuntimeError)' "$T/err"
rc=0; python3 -I "$repo/tools/writer_admission.py" restore 2> "$T/err" || rc=$?
[[ $rc == 3 ]] && grep -qx 'writer admission deferred (ValueError): invalid admission command' "$T/err"
echo "warm restore: a restart in place restores a later queue form of a stored review, cold and foreign rows refused,"\
  "store failures retried within 300 s, each attempt under the budget left (slow and hung restores cut off), a refusal"\
  "or configuration error final, the state saved on a restart in place: passed."
