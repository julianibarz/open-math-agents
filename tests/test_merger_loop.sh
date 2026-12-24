#!/usr/bin/env bash
# Execute the merger's startup blocks without starting workers or contacting services.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d)
trap 'rm -rf "$ROOT"' EXIT
loop="$repo/tools/merger_loop.sh"
settings=$(sed -n '/^MERGER_READER_FILES=(/,/^fi$/p' "$loop")
clear_deadline=$(sed -n '/^if \[\[ ${OMA_PUBLISHER_MIRROR:-0} != 1 \]\]/,/^fi$/p' "$loop")
clear_barrier=$(sed -n '/^if \[\[ ${OMA_DEDICATED_WRITER_STORE:-} != 1 /,/^fi$/p' "$loop")
startup=$(awk '/^if \[\[ -n \$\{OMA_WRITER_PG_URL:-\}/ {on=1} on {print} on && /^fi$/ {exit}' "$loop")
[[ $settings == *OMA_LANE_OBJECT_DIR* && $startup == *writer-block-main* &&
   $clear_barrier == *publisher_requested* && $clear_deadline == *publisher-handoff-until* ]]
start_writer() { eval "$clear_deadline"; eval "$clear_barrier"; eval "$startup"; }
export OMA_WRITER_PG_URL=fixture OMA_DEDICATED_WRITER_STORE=1 MERGER_RESUME=1
psql() { return 99; }  # Presence check only; startup must never call it.
source "$repo/tools/merger_spacing.sh"
publisher_requested() { merger_publisher_use; }
export GITHUB_WORKSPACE=$ROOT OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$ROOT/clock" OMA_PUSH_GAP=0
mkdir -p "$ROOT/base/.github" "$ROOT/base/tools"
touch "$ROOT/base/tools/merge_by_git"
printf '0\n' > "$ROOT/base/.github/merger-push-gap"
unset EPOCHSECONDS
fixture_now=1800000000
date() { printf '%s\n' "$fixture_now"; }
grace=$(sed -n 's/^HANDOFF_SECONDS = \([0-9]*\).*/\1/p' "$repo/tools/writer_publish.py")
[[ $grace == 330 ]]

# Dedicated-store startup blocks ordinary pushes until inspection, with any mirror switch.
# Only mirror startup supplies a non-renewing, bounded handoff.
for switch in unset 0 1; do
  if [[ $switch == unset ]]; then unset OMA_PUBLISHER_MIRROR; else OMA_PUBLISHER_MIRROR=$switch; fi
  OMA_DEDICATED_WRITER_STORE=1
  rm -f "$ROOT/writer-block-main" "$ROOT/writer-has-claims" "$ROOT/publisher-handoff-until" "$ROOT/base/.github/merger-publisher"
  printf '0\n' > "$OMA_WRITER_CLOCK"
  start_writer
  [[ -e $ROOT/writer-block-main ]]
  if [[ $switch == 1 ]]; then
    [[ $(cat "$ROOT/publisher-handoff-until") == "$((fixture_now + grace))" ]]
  else
    [[ ! -e $ROOT/publisher-handoff-until ]]
  fi
  if writer_transport touch "$ROOT/pushed"; then exit 1; fi
  [[ ! -e $ROOT/pushed ]]
  rm "$ROOT/writer-block-main"  # The store inspector releases an empty attempt.
  writer_transport touch "$ROOT/pushed"
  rm -f "$ROOT/pushed" "$ROOT/publisher-handoff-until"

  touch "$ROOT/writer-block-main"
  start_writer > "$ROOT/log"
  [[ -e $ROOT/writer-block-main && ! -s $ROOT/log ]]
  if [[ $switch == 1 ]]; then
    read -r until < "$ROOT/publisher-handoff-until"
    (( until == fixture_now + grace ))
    fixture_now=$((until + 1))
    start_writer
    [[ $(cat "$ROOT/publisher-handoff-until") == "$until" ]]
    if merger_publisher_use; then exit 1; fi
    [[ ! -e $ROOT/writer-block-main ]]
    printf '0\n' > "$OMA_WRITER_CLOCK"
    writer_transport true
  else
    # Neon B: a live legacy Publisher keeps its files past 330 s with control OFF.
    touch "$ROOT/writer-has-claims" "$ROOT/writer-next-push" "$ROOT/writer-publisher-ready"
    fixture_now=$((fixture_now + grace + 1))
    if merger_publisher_use; then exit 1; fi
    [[ -e $ROOT/writer-block-main && -e $ROOT/writer-has-claims &&
       -e $ROOT/writer-next-push && -e $ROOT/writer-publisher-ready && ! -e $ROOT/publisher-handoff-until ]]
    if writer_transport touch "$ROOT/pushed"; then exit 1; fi
    [[ ! -e $ROOT/pushed ]]
  fi

  # With no durable store, control-off startup clears a stale deadline-less barrier.
  OMA_DEDICATED_WRITER_STORE=0
  rm -f "$ROOT/publisher-handoff-until"
  if [[ $switch != 1 ]]; then printf '%s\n' "$((fixture_now - 1))" > "$ROOT/publisher-handoff-until"; fi
  touch "$ROOT/writer-block-main"
  start_writer > "$ROOT/log"
  [[ ! -e $ROOT/writer-block-main ]]
  grep -qx 'merger: publisher control off and no durable store; cleared stale writer-block-main' "$ROOT/log"
  [[ ! -e $ROOT/writer-block-main && ! -e $ROOT/publisher-handoff-until ]]

  # Live control never clears a barrier, even after its deadline or without a store.
  printf 'use %s 60\n' "$((fixture_now + 3600))" > "$ROOT/base/.github/merger-publisher"
  printf '%s\n' "$((fixture_now - 1))" > "$ROOT/publisher-handoff-until"
  for store in 0 1; do
    OMA_DEDICATED_WRITER_STORE=$store
    touch "$ROOT/writer-block-main"
    start_writer > "$ROOT/log"
    merger_publisher_use
    [[ -e $ROOT/writer-block-main && ! -s $ROOT/log ]]
    if [[ $switch != 1 ]]; then [[ ! -e $ROOT/publisher-handoff-until ]]; fi
  done
  if [[ $switch != 1 ]]; then
    # Neon A: control was ON for an hour; a staged SolePublisher handoff stays fenced after expiry.
    touch "$ROOT/writer-has-claims" "$ROOT/writer-next-push" "$ROOT/writer-publisher-ready"
    fixture_now=$((fixture_now + 3601))
    if merger_publisher_use; then exit 1; fi
    [[ -e $ROOT/writer-block-main && -e $ROOT/writer-has-claims &&
       -e $ROOT/writer-next-push && -e $ROOT/writer-publisher-ready && ! -e $ROOT/publisher-handoff-until ]]
    if writer_transport touch "$ROOT/pushed"; then exit 1; fi
    [[ ! -e $ROOT/pushed ]]

    # Neon C: in-place restart removes an earlier mirror deadline before store inspection.
    rm "$ROOT/writer-block-main"
    printf '%s\n' "$((fixture_now - 3600))" > "$ROOT/publisher-handoff-until"
    start_writer
    if merger_publisher_use; then exit 1; fi
    [[ -e $ROOT/writer-block-main && -e $ROOT/writer-has-claims && ! -e $ROOT/publisher-handoff-until ]]
    if writer_transport touch "$ROOT/pushed"; then exit 1; fi
    [[ ! -e $ROOT/pushed ]]
  fi
done

# Settings must reach actual child processes, without printing their values.
unset OMA_PUBLISHER_FETCH_HEADS
eval "$settings" > "$ROOT/log"
[[ ! -s $ROOT/log ]]
bash -c '[[ ! ${OMA_PUBLISHER_FETCH_HEADS+x} ]]'  # Exporting an unset knob must not opt in.
OMA_LANE_OBJECT_ENDPOINT=fixture-endpoint
OMA_LANE_OBJECT_BUCKET=fixture-bucket
OMA_LANE_OBJECT_PREFIX=fixture-prefix
OMA_PUBLISHER_FETCH_HEADS=200
export -n OMA_LANE_OBJECT_ENDPOINT OMA_LANE_OBJECT_BUCKET OMA_LANE_OBJECT_PREFIX OMA_PUBLISHER_FETCH_HEADS
eval "$settings" > "$ROOT/log"
[[ ! -s $ROOT/log ]]
bash -c '[[ $OMA_LANE_OBJECT_ENDPOINT == fixture-endpoint &&
            $OMA_LANE_OBJECT_BUCKET == fixture-bucket &&
            $OMA_LANE_OBJECT_PREFIX == fixture-prefix &&
            $OMA_PUBLISHER_FETCH_HEADS == 200 ]]'
echo 'merger loop startup: 21 cases passed (19 barrier cases plus unset knob and child exports)'

# Carry the fully finalized prefix to replacement runners only in mirror mode.
save_cursor=$(sed -n '/^  local FINAL_CURSOR=()/,/^  fi$/p' "$loop")
load_cursor=$(sed -n '/^  if \[\[ ${OMA_PUBLISHER_MIRROR:-0} == 1 \]\] \&\& grep -Fqx publisher-finalized.cursor/,/^  fi$/p' "$loop")
checkpoint_fixture() {
  local D="$ROOT/checkpoint" G=checkpoint_git ref=fixture files=publisher-finalized.cursor
  mkdir -p "$D"
  eval "$save_cursor"
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 ]]; then
    [[ ${FINAL_CURSOR[*]} == publisher-finalized.cursor ]]
    [[ $(cat "$D/publisher-finalized.cursor") == "$cursor" ]]
  else
    [[ ${#FINAL_CURSOR[@]} == 0 && ! -e $D/publisher-finalized.cursor ]]
  fi
  rm "$ROOT/publisher-finalized.cursor"
  eval "$load_cursor"
  if [[ ${OMA_PUBLISHER_MIRROR:-0} == 1 ]]; then
    [[ $(cat "$ROOT/publisher-finalized.cursor") == "$cursor" ]]
  else
    [[ ! -e $ROOT/publisher-finalized.cursor ]]
  fi
}
cursor=1234567890123456789012345678901234567890
checkpoint_git() { [[ $1 == show && $2 == fixture:publisher-finalized.cursor ]]; printf '%s\n' "$cursor"; }
for switch in unset 0 1; do
  if [[ $switch == unset ]]; then unset OMA_PUBLISHER_MIRROR; else OMA_PUBLISHER_MIRROR=$switch; fi
  printf '%s\n' "$cursor" > "$ROOT/publisher-finalized.cursor"
  checkpoint_fixture
done
echo 'publisher finalization checkpoint: 3 cases passed'

# Exercise state_save's actual local Git writes under the retry deadline. No
# repository or service is contacted: the slow Git child must be killed before
# it can finish its write, push a checkpoint, or permit the dependent POST.
python3 - "$repo" "$ROOT" <<'PY'
import json, os, pathlib, signal, subprocess, sys, time
repo, parent = map(pathlib.Path, sys.argv[1:])
root = parent / 'retry-save'
for directory in ('bin', 'base/.github', 'base/tools', 'done', 'remerge', 'review-rows'):
    (root / directory).mkdir(parents=True, exist_ok=True)
for name in ('merger_retry.py', 'merger_retry.sh', 'credit_retries.py', 'merger_turn.py'):
    (root / 'base/tools' / name).write_bytes((repo / 'tools' / name).read_bytes())
for name in ('queue.tsv', 'publications.tsv', 'vlog.txt', 'merger_out.txt', 'credit_retry.txt'):
    (root / name).touch()
switch = root / 'base/.github/merger-retry'
switch.touch()
git = root / 'bin/git'
git.write_text('''#!/usr/bin/env python3
import os, pathlib, subprocess, sys
root = pathlib.Path(os.environ['ROOT'])
args = sys.argv[1:]
op = next(x for x in args if x in ('hash-object', 'mktree', 'commit-tree', 'push'))
with (root / 'git.log').open('a') as f: f.write(op + '\\n')
if op == os.environ.get('SLOW_GIT'):
    subprocess.run(['sleep', '30'])
    (root / 'late-write').touch()
if op == 'mktree': sys.stdin.read()
if op != 'push':
    count = len(args) - args.index('-w') - 1 if op == 'hash-object' else 1
    if '--' in args: count -= 1
    print(('a' * 40 + '\\n') * count, end='')
''')
git.chmod(0o755)
gh = root / 'bin/gh'
gh.write_text('#!/bin/sh\necho "$*" >> "$ROOT/api-calls"\nexit 99\n')
gh.chmod(0o755)
source = (repo / 'tools/merger_loop.sh').read_text()
start = source.index('\nstate_save() {') + 1
save = source[start:source.index('\n}', start) + 2]
prefix = 'set -euo pipefail\nrestart_log() { echo "$*"; }\n' + save + '\n'
env = dict(os.environ, ROOT=str(root), OMA_RETRY_ROOT=str(root),
           ORDER_ROWS=str(root / 'review-rows'), CREDIT_RETRY_FILE=str(root / 'credit_retry.txt'),
           PATH=str(root / 'bin') + ':' + os.environ['PATH'])
env.pop('OMA_RETRY_DEADLINE', None)

def run(script, **changes):
    (root / 'git.log').write_text('')
    began = time.monotonic()
    with subprocess.Popen(['bash', '-c', prefix + script], env=dict(env, **changes),
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True) as p:
        try:
            out, err = p.communicate(timeout=3)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
            raise AssertionError('local checkpoint Git writes exceeded the retry deadline')
    assert time.monotonic() - began < 2.5, (out, err)
    return p.returncode, (root / 'git.log').read_text().splitlines(), out + err

for op in ('hash-object', 'mktree', 'commit-tree'):
    code, calls, output = run('state_save && touch "$ROOT/post"', SLOW_GIT=op,
                              OMA_RETRY_DEADLINE=str(time.monotonic() + 0.7))
    assert code != 0 and op in calls and 'push' not in calls, (op, code, calls, output)
    assert not (root / 'post').exists() and not (root / 'late-write').exists()

code, calls, output = run('state_save', OMA_RETRY_DEADLINE=str(time.monotonic() - 1))
assert code != 0 and calls == [], (code, calls, output)
# With no tick deadline, and also with retry disabled, retain the original path.
for retry_on in (True, False):
    if not retry_on: switch.unlink()
    kwargs = {} if retry_on else {'OMA_RETRY_DEADLINE': str(time.monotonic() - 1)}
    code, calls, output = run('state_save', **kwargs)
    assert code == 0 and calls[-1] == 'push' and calls.count('hash-object') == (19 if retry_on else 17), (calls, output)
switch.touch()
# A real tick may not advance to submit when the local checkpoint times out.
sys.path.insert(0, str(root / 'base/tools'))
import merger_retry as retry
q = retry.Retry(root)
r = q.add(12, 'a' * 40, 'proofs/example.lean', '91', 1, 'fault', 'download HTTP 503')
r.update(status='pending', intent='rerun', pending_at=q.now, due=0, poll_after=0)
q.path.write_text(retry.encoded(q.rows))
tick = (root / 'base/tools/merger_retry.sh').read_text().replace('time.monotonic() + 8', 'time.monotonic() + 0.7')
script = tick + '''
merger_retry_tick
'''
code, calls, output = run(script, SLOW_GIT='hash-object')
assert code != 0 and 'hash-object' in calls and 'push' not in calls, (code, calls, output)
saved = retry.read_rows(q.path)[r['key']]
assert saved['intent'] == 'rerun' and not saved.get('checkpointed'), saved
assert saved['attempts'] == 1 and not (root / 'late-write').exists()
assert not (root / 'api-calls').exists()
print('retry checkpoint deadline: slow blob/tree/commit writes, expired deadline, ordinary saves, real tick passed')
PY
