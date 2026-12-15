#!/usr/bin/env python3
"""tools/land_audit.py (Phase C, C1a) against scratch git repositories, a fake tools/check.sh and a fake gh:
plan (the [site] Land-audit lines, the [batch] remote accepts from the census matched to their landings, late accepts,
the cursor, the caps), audit (the stock check at the landing commit: accepted, rejected, a timeout, no verdict, a marker
naming a file its commit did not change), record (MISMATCH -> mismatch.json; a timeout retried once, then reported,
never a MISMATCH; the cursor kept), stop (one commit on main, idempotent, a race tried again), save-state (an orphan
first, then a child), and the workflow's wiring (the switch, permissions, no secret on a command line).
Run: python3 tests/test_land_audit.py"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
TOOL = ROOT / 'tools/land_audit.py'
spec = importlib.util.spec_from_file_location('land_audit', TOOL)
la = importlib.util.module_from_spec(spec)
spec.loader.exec_module(la)
FAILS = []
BOT = la.BOT_EMAIL


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print('FAIL:', msg, file=sys.stderr)


def sh(*args, cwd=None, env=None, data=None, ok=True):
    r = subprocess.run(args, cwd=cwd, env=env, input=data, capture_output=True, text=True, timeout=300)
    if ok and r.returncode:
        raise RuntimeError(f'{args}: {r.stderr}')
    return r


def run_tool(*args, env=None):
    return subprocess.run([sys.executable, '-I', str(TOOL), *args], capture_output=True, text=True, timeout=600,
                          env=env or os.environ.copy())


fx = Path(tempfile.mkdtemp())
try:
    base_env = dict(os.environ, GIT_AUTHOR_NAME='t', GIT_AUTHOR_EMAIL='t@t', GIT_COMMITTER_NAME='t',
                    GIT_COMMITTER_EMAIL='t@t', GIT_CONFIG_NOSYSTEM='1', LAND_AUDIT_STOP_SLEEP='0')
    # the sandbox, stubbed: bubblewrap's options logged and skipped (the test binds every path to itself), the command
    # run with the environment it sets (and CHECK_LOG, for the fake check.sh)
    bwrap = fx / 'bwrap'
    bwrap.write_text('''#!/usr/bin/env bash
printf '%s\\n' "$*" >> "$BWRAP_LOG"
e=(); d=.
while (( $# )); do
  case $1 in
    --unshare-all|--die-with-parent|--new-session|--clearenv) shift ;;
    --bind|--ro-bind|--symlink) shift 3 ;;
    --proc|--dev|--tmpfs) shift 2 ;;
    --chdir) d=$2; shift 2 ;;
    --setenv) e+=("$2=$3"); shift 3 ;;
    *) break ;;
  esac
done
cd "$d" && exec env -i "${e[@]}" CHECK_LOG="$CHECK_LOG" "$@"
''')
    os.chmod(bwrap, 0o755)
    os.environ.update(base_env)
    origin = fx / 'origin.git'
    sh('git', 'init', '-q', '--bare', '-b', 'main', str(origin))
    for k, v in (('uploadpack.allowFilter', 'true'), ('uploadpack.allowAnySHA1InWant', 'true')):
        sh('git', '-C', str(origin), 'config', k, v)
    seed = fx / 'seed'
    sh('git', 'init', '-q', '-b', 'main', str(seed))
    (seed / 'tools').mkdir()
    (seed / 'data').mkdir()
    (seed / 'statements').mkdir()
    (seed / 'proofs').mkdir()
    shutil.copy(ROOT / 'tools/proof_checkout.py', seed / 'tools/proof_checkout.py')
    (seed / 'data/catalog.json').write_text(json.dumps({'meta': {'upstreamCommit': 'a' * 40}}))
    # the fake stock checker: the verdict from the file's own words (ACCEPT, REJECT, SLOW: sleeps, NOVERDICT: none,
    # TIMEOUT: check.sh's own "timeout: over 30 minutes"); the prerequisite must be there (lint prerequisites written)
    (seed / 'tools/check.sh').write_text('''#!/usr/bin/env bash
f=$1; out=$2; echo "$f ${OMA_CHECK_GIT_SOURCE:-} $PWD" >> "$CHECK_LOG"
[ -f "$f" ] || { echo '{"verdict":"fault","reason":"no file"}' > "$out"; exit 2; }
case "$f" in proofs/*) s=statements/$(basename "$f"); [ -f "$s" ] || { echo '{"verdict":"rejected","reason":"lint: no statement"}' > "$out"; exit 1; } ;; esac
if grep -q SLOW "$f"; then sleep 30; fi
if grep -q NOVERDICT "$f"; then exit 2; fi
if grep -q TIMEOUT "$f"; then echo '{"verdict":"rejected","reason":"timeout: over 30 minutes"}' > "$out"; exit 1; fi
if grep -q REJECT "$f"; then echo '{"verdict":"rejected","reason":"does not compile"}' > "$out"; exit 1; fi
echo '{"verdict":"accepted","reason":"kernel accepted"}' > "$out"
''')
    os.chmod(seed / 'tools/check.sh', 0o755)
    (seed / 'statements/s1.lean').write_text('s1\n')
    sh('git', 'add', '-A', cwd=seed)
    sh('git', 'commit', '-qm', 'main', cwd=seed)
    sh('git', 'push', '-q', f'file://{origin}', 'main', cwd=seed)
    c0 = sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip()
    bot = dict(base_env, GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=BOT,
               GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=BOT)

    def land(files, message, env=bot, second=None):
        for p, text in files.items():
            (seed / p).parent.mkdir(parents=True, exist_ok=True)
            (seed / p).write_text(text)
        sh('git', 'add', '-A', cwd=seed)
        tree = sh('git', 'write-tree', cwd=seed).stdout.strip()
        parents = ['-p', 'HEAD'] + (['-p', second] if second else [])
        c = sh('git', 'commit-tree', tree, *parents, '-m', message, cwd=seed, env=env).stdout.strip()
        sh('git', 'reset', '-q', '--soft', c, cwd=seed)
        sh('git', 'push', '-q', f'file://{origin}', 'main', cwd=seed)
        return c

    def head_commit(text):   # a pull request's head: a commit off main
        h = sh('git', 'commit-tree', sh('git', 'write-tree', cwd=seed).stdout.strip(), '-p', 'HEAD', '-m', text,
               cwd=seed).stdout.strip()
        sh('git', 'push', '-q', f'file://{origin}', f'{h}:refs/heads/pr-{text}', cwd=seed)
        return h

    # landings: [site] with two marked files (one marked file not in the commit: a forged line), a [site] landing by
    # another committer (not believed), a check-mode [site] landing (no line), and [batch] landings
    c1 = land({'statements/s2.lean': 's2 ACCEPT\n', 'proofs/s1.lean': 'p1 REJECT\n', 'statements/s3.lean': 's3\n'},
              '[site] 3 files (claim c1)\n\nReceipt: 1 statements/s2.lean a\nReceipt: 2 proofs/s1.lean b\n'
              'Receipt: 3 statements/s3.lean c\nLand-audit: leanfast statements/s2.lean\n'
              'Land-audit: leanfast proofs/s1.lean\nLand-audit: leanfast statements/zz.lean\nSubmitted-by: a\n')
    c2 = land({'statements/s4.lean': 's4\n'}, '[site] 1 files (claim c2)\n\nReceipt: 4 statements/s4.lean x\n'
              'Land-audit: leanfast statements/s4.lean\n', env=base_env)
    c3 = land({'statements/s5.lean': 's5\n'}, '[site] 1 files (claim c3)\n\nReceipt: 5 statements/s5.lean y\n')
    h7 = head_commit('h7')
    c4 = land({'statements/s7.lean': 's7 TIMEOUT\n'}, 'statements/s7.lean (#7)', second=h7)
    h8 = head_commit('h8')
    c5 = land({'statements/s8.lean': 's8 ACCEPT\n'}, 'statements/s8.lean (#8)', second=h8)   # (checked by check-proof)
    c6 = land({'statements/s9.lean': 's9 NOVERDICT\n'}, 'statements/s9.lean (#9)')            # (one parent: the API)
    main1 = c6
    hx = head_commit('hx')   # (never merged: off main)

    mirror = fx / 'mirror.git'
    sh('git', 'clone', '-q', '--bare', f'file://{origin}', str(mirror))
    census = fx / 'census.jsonl'
    census.write_text(''.join(json.dumps(r) + '\n' for r in [
        dict(pr=7, head=h7, verdict='accepted', checker='remote', t=1000),
        dict(pr=8, head=h8, verdict='accepted', t=1000),                         # (stock: not audited)
        dict(pr=9, head='b' * 40, verdict='accepted', checker='remote', t=1000),  # (one-parent landing: by number)
        dict(pr=10, head='c' * 40, verdict='rejected', checker='remote', t=1000),
        'junk']))

    # ---- plan ----
    st0, p1 = fx / 'st0', fx / 'p1'
    st0.mkdir()
    r = run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1), '--main', main1,
                 '--census', str(census), '--start-at', c0, '--max-items', '10', '--per-job', '2', '--now', '2000')
    check(r.returncode == 0, f'plan: {r.stderr}')
    plan1 = la.jsonl(p1 / 'plan.jsonl')
    got = sorted((x['source'], x['commit'], x.get('path') or '', x.get('pr') or 0) for x in plan1)
    want = sorted([('site', c1, 'statements/s2.lean', 0), ('site', c1, 'proofs/s1.lean', 0),
                   ('site', c1, 'statements/zz.lean', 0), ('batch-remote', c4, '', 7), ('batch-remote', c6, '', 9)])
    check(got == want, f'plan items: {got}')
    check((p1 / 'cursor').read_text().strip() == main1, 'plan: the cursor moves to main')
    check(json.loads((p1 / 'shards.json').read_text()) == [0, 1, 2], f"shards: {(p1 / 'shards.json').read_text()}")
    check(not any(x['commit'] in (c2, c3, c5) for x in plan1), 'plan: another committer, a check-mode landing or a stock PR audited')
    # (the cap: 2 items planned, 3 left: backlog)
    p1b = fx / 'p1b'
    run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1b), '--main', main1, '--census',
             str(census), '--start-at', c0, '--max-items', '2', '--per-job', '4', '--now', '2000')
    check(len(la.jsonl(p1b / 'plan.jsonl')) == 2 and (p1b / 'backlog').read_text().strip() == '3', 'plan: the cap')
    # (the scan cap: the OLDEST commits first, the cursor at the last one read; the next plan reads on from there)
    p1s, p1t = fx / 'p1s', fx / 'p1t'
    run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1s), '--main', main1, '--census',
             str(census), '--start-at', c0, '--scan-max', '1', '--now', '2000')
    check((p1s / 'cursor').read_text().strip() == c1 and len(la.jsonl(p1s / 'queue.jsonl')) == 3, 'plan: the scan cap reads the oldest first')
    run_tool('plan', '--repo', str(mirror), '--state', str(p1s), '--out', str(p1t), '--main', main1, '--census',
             str(census), '--now', '2000')
    check((p1t / 'cursor').read_text().strip() == main1 and len(la.jsonl(p1t / 'queue.jsonl')) == 5, 'plan: the scan resumes at the cursor')
    # (a first run with no start_at begins at main: nothing old is audited)
    p1c = fx / 'p1c'
    run_tool('plan', '--repo', str(mirror), '--state', str(st0), '--out', str(p1c), '--main', main1, '--now', '2000')
    check(la.jsonl(p1c / 'plan.jsonl') == [] and (p1c / 'cursor').read_text().strip() == main1, 'plan: first run at main')
    # (a cursor not on main: FATAL, nothing scanned, the state kept)
    stx, pxx = fx / 'stx', fx / 'pxx'
    stx.mkdir()
    (stx / 'cursor').write_text(hx + '\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(stx), '--out', str(pxx), '--main', main1, '--now', '2000')
    check((pxx / 'FATAL').exists() and (pxx / 'cursor').read_text().strip() == hx and la.jsonl(pxx / 'plan.jsonl') == [],
          'plan: a cursor off main is FATAL and kept')

    # ---- audit ----
    ws = fx / 'ws'
    sh('git', 'clone', '-q', '--filter=blob:none', '--no-checkout', f'file://{origin}', str(ws))
    sh('git', '-C', str(ws), 'sparse-checkout', 'set', 'tools', 'data', 'statements', 'reductions')
    sh('git', '-C', str(ws), 'checkout', '-q', 'main')
    (fx / 'pin').write_text('a' * 40 + '\n')
    (fx / 'work').mkdir()
    env = dict(base_env, CHECK_LOG=str(fx / 'check.log'), BWRAP_LOG=str(fx / 'bwrap.log'))
    rej_shard = str(next(x['shard'] for x in plan1 if x.get('path') == 'proofs/s1.lean'))
    for shard in ('0', '1', '2'):
        r = run_tool('audit', '--ws', str(ws), '--plan', str(p1 / 'plan.jsonl'), '--shard', shard, '--results',
                     str(fx / f'results-{shard}.jsonl'), '--work', str(fx / 'work'), '--pin', str(fx / 'pin'),
                     '--check-timeout', '20', '--bwrap', str(bwrap), env=env)
        # (the shard with the rejection ends there, exit 3, so the matrix stops; its file after it is not run)
        check(r.returncode == (3 if shard == rej_shard else 0), f'audit {shard}: {r.returncode} {r.stderr}')
    res = {}
    for shard in ('0', '1', '2'):
        for x in la.jsonl(fx / f'results-{shard}.jsonl'):
            res[(x['commit'], x.get('path'))] = x
    # (the file after the rejection in its job is not run; elsewhere it is checked)
    order = [(x['shard'], k) for k, x in enumerate(plan1)]
    s1k = next(k for k, x in enumerate(plan1) if x.get('path') == 'proofs/s1.lean')
    s2k = next(k for k, x in enumerate(plan1) if x.get('path') == 'statements/s2.lean')
    s2_notrun = plan1[s2k]['shard'] == plan1[s1k]['shard'] and s2k > s1k
    check(res.get((c1, 'statements/s2.lean'), {}).get('cls') == ('notrun' if s2_notrun else 'accepted'),
          f"audit after a rejection: {res.get((c1, 'statements/s2.lean'))} {order}")
    check(res.get((c1, 'proofs/s1.lean'), {}).get('cls') == 'rejected', f"audit reject: {res.get((c1, 'proofs/s1.lean'))}")
    check(res.get((c1, 'statements/zz.lean'), {}).get('cls') == 'skip', f"audit forged line: {res.get((c1, 'statements/zz.lean'))}")
    check(res.get((c4, 'statements/s7.lean'), {}).get('cls') == 'timeout', f"audit timeout: {res}")
    check(res.get((c6, 'statements/s9.lean'), {}).get('cls') == 'fault', f"audit no verdict: {res}")
    log = (fx / 'check.log').read_text().split('\n')
    check(f'proofs/s1.lean  {ws}' in log, f'check.sh run in the checkout, in the sandbox: {log}')
    bw = (fx / 'bwrap.log').read_text()
    check('--unshare-all' in bw and '--clearenv' in bw and f'--ro-bind {ws} {ws}' in bw and f'--bind {ws} ' not in bw
          and str(fx / 'results-') not in bw, f'audit: bubblewrap, the checkout read-only, the results outside: {bw[:600]}')
    leftover = sh('git', '-C', str(ws), 'status', '--porcelain', '--untracked-files=all').stdout.strip()
    check(not leftover and not (ws / 'proofs/s1.lean').exists(), f'audit: files left in the checkout: {leftover}')
    # (a pin that differs: a fault, no check)
    (fx / 'pin2').write_text('d' * 40 + '\n')
    run_tool('audit', '--ws', str(ws), '--plan', str(p1 / 'plan.jsonl'), '--shard', '0', '--results',
             str(fx / 'res-pin.jsonl'), '--work', str(fx / 'work'), '--pin', str(fx / 'pin2'), '--bwrap', str(bwrap), env=env)
    check(all(x['cls'] in ('fault', 'skip') for x in la.jsonl(fx / 'res-pin.jsonl')), 'audit: a different pin is a fault')
    # (the classification)
    check(la.classify({'verdict': 'rejected', 'reason': 'does not compile (exit 137: killed)'}, 1) == 'timeout', 'kill')
    check(la.classify(None, 124) == 'timeout' and la.classify(None, 2) == 'fault', 'no verdict')
    check(la.classify({'verdict': 'fault'}, 2) == 'fault' and la.classify({'verdict': 'rejected', 'reason': 'lint: x'}, 1) == 'rejected', 'cls')

    # ---- record ----
    o1 = fx / 'o1'
    results = [str(fx / f'results-{s}.jsonl') for s in '012']
    r = run_tool('record', '--state', str(p1), '--plan', str(p1 / 'plan.jsonl'), '--out', str(o1), '--run-url', 'R1',
                 '--now', '3000', *results)
    check(r.returncode == 0, f'record: {r.stderr}')
    mm = json.loads((o1 / 'mismatch.json').read_text()) if (o1 / 'mismatch.json').exists() else {}
    check(mm.get('path') == 'proofs/s1.lean' and mm.get('commit') == c1 and mm.get('leanfast') == 'accepted'
          and mm.get('stock') == 'rejected', f'record: the MISMATCH {mm}')
    q = la.jsonl(o1 / 'queue.jsonl')
    check(sorted((x['commit'], x['tries']) for x in q) == sorted([(c4, 1), (c6, 1)] + ([(c1, 0)] if s2_notrun else [])),
          f'record: retries, not run {q}')
    check(json.loads((o1 / 'stop-pending.json').read_text()).get('path') == 'proofs/s1.lean', 'record: the stop pending')
    check((o1 / 'cursor').read_text().strip() == main1, 'record: the cursor kept')
    logt = (o1 / 'log.tsv').read_text()
    check('\tMISMATCH\tsite\t' + c1 + '\tproofs/s1.lean' in logt and 'notrun' not in logt and 'retry-timeout' in logt
          and 'retry-fault' in logt and '\tskip\t' in logt, f'record: log {logt}')
    check(len((o1 / 'mismatch.tsv').read_text().splitlines()) == 1, 'record: mismatch.tsv')
    # (second run: the timeout and the fault tried once more, still bad: reported, dropped, never a MISMATCH)
    p2 = fx / 'p2'
    run_tool('plan', '--repo', str(mirror), '--state', str(o1), '--out', str(p2), '--main', main1, '--census',
             str(census), '--now', '4000')
    plan2 = [x for x in la.jsonl(p2 / 'plan.jsonl') if x['commit'] != c1]
    check(sorted(x['commit'] for x in plan2) == sorted([c4, c6]), f'plan 2: the retries {plan2}')
    for x in plan2:
        x.pop('shard')
    (fx / 'r2').mkdir()
    write = fx / 'r2' / 'results-0.jsonl'
    write.write_text(''.join(json.dumps(dict(id=x['id'], cls='timeout', reason='timeout: over 30 minutes')) + '\n' for x in plan2))
    o2 = fx / 'o2'
    for f in ('log.tsv', 'mismatch.tsv'):
        shutil.copy(o1 / f, p2 / f)
    run_tool('record', '--state', str(p2), '--plan', str(p2 / 'plan.jsonl'), '--out', str(o2), '--now', '5000', str(write))
    q2 = la.jsonl(o2 / 'queue.jsonl')
    check(not (o2 / 'mismatch.json').exists() and sorted(x['commit'] for x in q2 if x.get('unresolved') == 'timeout') == sorted([c4, c6])
          and all(x['not_before'] == 5000 + la.UNRESOLVED_RETRY_S for x in q2 if x.get('unresolved')),
          f'record 2: no trip; kept unresolved until the stock check accepts: {q2}')
    check((o2 / 'log.tsv').read_text().count('unresolved-timeout') == 2, 'record 2: reported unresolved')
    al = (o2 / 'alerts.md').read_text() if (o2 / 'alerts.md').exists() else ''
    check(al.count('timed out again') == 2, f'record 2: a double timeout alerts: {al}')
    check(len((o2 / 'mismatch.tsv').read_text().splitlines()) == 1, 'record 2: mismatch.tsv kept')
    # (an audit job lost: no result is a fault, retried)
    o3 = fx / 'o3'
    run_tool('record', '--state', str(p1), '--plan', str(p1 / 'plan.jsonl'), '--out', str(o3), '--now', '3000')
    check(len(la.jsonl(o3 / 'queue.jsonl')) == 5 and not (o3 / 'mismatch.json').exists(), 'record: no results, all retried')

    # ---- an accept learnt late, a landing scanned before: still matched (and once only) ----
    h11 = head_commit('h11')
    c11 = land({'statements/s11.lean': 's11\n'}, 'statements/s11.lean (#11)', second=h11)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    p3 = fx / 'p3'
    run_tool('plan', '--repo', str(mirror), '--state', str(o2), '--out', str(p3), '--main', c11, '--now', '6000')
    check(not [x for x in la.jsonl(p3 / 'plan.jsonl') if x['commit'] == c11], 'late: nothing before the accept is known')
    census2 = fx / 'census2.jsonl'
    census2.write_text(json.dumps(dict(pr=11, head=h11, verdict='accepted', checker='remote', t=5900)) + '\n')
    p4 = fx / 'p4'
    run_tool('plan', '--repo', str(mirror), '--state', str(p3), '--out', str(p4), '--main', c11, '--census', str(census2), '--now', '6100')
    check([(x['commit'], x['pr']) for x in la.jsonl(p4 / 'plan.jsonl') if x['commit'] == c11] == [(c11, 11)], f"late accept: {la.jsonl(p4 / 'plan.jsonl')}")
    p5 = fx / 'p5'
    run_tool('plan', '--repo', str(mirror), '--state', str(p4), '--out', str(p5), '--main', c11, '--census', str(census2), '--now', '6200')
    check(len([x for x in la.jsonl(p5 / 'queue.jsonl') if x['commit'] == c11]) == 1, 'late accept: queued once')
    # (72 hours on: the indexes forget)
    p6 = fx / 'p6'
    import time
    run_tool('plan', '--repo', str(mirror), '--state', str(p5), '--out', str(p6), '--main', c11, '--now', str(int(time.time()) + 73 * 3600))
    check(la.jsonl(p6 / 'remote.jsonl') == [] and la.jsonl(p6 / 'prs.jsonl') == [], 'the indexes expire')

    # ---- stop ----
    rec = fx / 'rec'
    sh('git', 'clone', '-q', '--filter=blob:none', '--depth', '1', '--no-checkout', f'file://{origin}', str(rec))
    (fx / 'stop.txt').write_text(la.stop_text(mm, 'R1'))
    (fx / 'sw').mkdir()
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'))
    check(r.returncode == 0 and 'written on main' in r.stdout, f'stop: {r.stdout} {r.stderr}')
    top = sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip()
    stop_txt = sh('git', '--git-dir', str(origin), 'show', f'{top}:.github/land-audit-stop').stdout
    check(stop_txt.startswith('stop ') and 'proofs/s1.lean' in stop_txt and c1 in stop_txt, f'stop text: {stop_txt}')
    changed = sh('git', '--git-dir', str(origin), 'diff-tree', '--no-commit-id', '-r', '--name-only', top).stdout.split()
    check(changed == ['.github/land-audit-stop'] and sh('git', '--git-dir', str(origin), 'rev-parse', f'{top}^').stdout.strip() == c11,
          f'stop: one commit, one file: {changed}')
    check(sh('git', '--git-dir', str(origin), 'log', '-1', '--format=%ce', top).stdout.strip() == BOT, 'stop: the bot identity')
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'))
    check(r.returncode == 0 and 'already on main' in r.stdout and
          sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip() == top, 'stop: idempotent')
    # (a race: main moves between the fetch and the push once; tried again on the new main)
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', c11)
    hook = origin / 'hooks/pre-receive'
    hook.write_text(f'''#!/usr/bin/env bash
[ -e "{fx}/raced" ] && exit 0
touch "{fx}/raced"; echo "! [rejected] main -> main (fetch first)" >&2; exit 1
''')
    os.chmod(hook, 0o755)
    # (another date: not the very commit written above, which this shallow clone holds with no parent)
    later = dict(os.environ, GIT_COMMITTER_DATE='@2000000000 +0000')
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'), env=later)
    check(r.returncode == 0 and 'try 1' in r.stderr, f'stop: a race tried again: {r.stdout} {r.stderr}')
    hook.write_text('#!/usr/bin/env bash\necho "protected branch hook declined" >&2; exit 1\n')
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', c11)
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'), env=later)
    check(r.returncode == 3, f'stop: a refusal (not a race) is exit 3 (another token): {r.returncode}')
    hook.unlink()

    # ---- save-state ----
    r = run_tool('save-state', '--repo', str(rec), '--dir', str(o2), '--message', 'land audit (run 1)')
    check(r.returncode == 0, f'save-state: {r.stderr}')
    s1 = sh('git', '--git-dir', str(origin), 'rev-parse', 'land-audit-state').stdout.strip()
    check(sh('git', '--git-dir', str(origin), 'show', f'{s1}:cursor').stdout.strip() == main1, 'save-state: the cursor')
    r = run_tool('save-state', '--repo', str(rec), '--dir', str(p5), '--message', 'land audit (run 2)')
    s2 = sh('git', '--git-dir', str(origin), 'rev-parse', 'land-audit-state').stdout.strip()
    check(r.returncode == 0 and sh('git', '--git-dir', str(origin), 'rev-parse', f'{s2}^').stdout.strip() == s1,
          'save-state: a child of the last state')
    check(sh('git', '--git-dir', str(origin), 'rev-parse', 'main').stdout.strip() == c11, 'save-state: main untouched')

    # ==== round 1 (review blockers) =================================================================================
    later2 = dict(os.environ, GIT_COMMITTER_DATE='@2000000100 +0000')
    # (3) a stop push that fails for a reason that may pass (a 5xx) is tried again, with pauses; still failing: exit 1
    # (kept pending, the run red), never 3 (which is for a refusal for good)
    hook.write_text(f'#!/usr/bin/env bash\n[ -e "{fx}/fivexx" ] && exit 0\ntouch "{fx}/fivexx"\n'
                    'echo "error: RPC failed; HTTP 500 curl 22 The requested URL returned error: 500" >&2; exit 1\n')
    os.chmod(hook, 0o755)
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'), env=later2)
    check(r.returncode == 0 and 'try 1' in r.stderr, f'stop: a 5xx tried again: {r.returncode} {r.stderr[-300:]}')
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', c11)
    hook.write_text('#!/usr/bin/env bash\necho "remote: Internal Server Error (HTTP 502)" >&2; exit 1\n')
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'),
                 env=dict(later2, LAND_AUDIT_STOP_TRIES='3'))
    check(r.returncode == 1 and 'try 3' in r.stderr, f'stop: 5xx every time: pending (1), not 3: {r.returncode}')
    hook.unlink()
    # (a stop pending in the state is carried by every record until the workflow has it on main; shadow: none owed)
    stp, outp = fx / 'stp', fx / 'outp'
    stp.mkdir()
    (stp / 'stop-pending.json').write_text(json.dumps(mm) + '\n')
    write_jsonl_ = la.write_jsonl
    write_jsonl_(stp / 'plan.jsonl', [])
    r = run_tool('record', '--state', str(stp), '--plan', str(stp / 'plan.jsonl'), '--out', str(outp), '--now', '1')
    check(r.returncode == 0 and json.loads((outp / 'stop-pending.json').read_text()).get('commit') == c1, 'record: a pending stop is kept')
    osh = fx / 'osh'
    run_tool('record', '--state', str(p1), '--plan', str(p1 / 'plan.jsonl'), '--out', str(osh), '--now', '3000',
             '--mode', 'shadow', *results)
    check((osh / 'mismatch.json').exists() and not (osh / 'stop-pending.json').exists(), 'record: shadow owes no stop')

    # (4) the merger's own landing of a checking server's accept names it on a "Land-audit: leanfast <path> <env>" line:
    # queued from the commit alone, with no census; a line in a landing by anyone but the bot is not believed. The census
    # (several artifacts' files) still covers the landings that cannot carry the line.
    e12 = sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip()
    h12, h13 = head_commit('h12'), head_commit('h13')
    c12 = land({'statements/s12.lean': 's12\n'}, f'statements/s12.lean (#12)\n\nLand-audit: leanfast statements/s12.lean {e12}', second=h12)
    c13 = land({'statements/s13.lean': 's13\n'}, 'statements/s13.lean (#13)\n\nLand-audit: leanfast statements/s13.lean',
               env=base_env, second=h13)
    h14, h15 = head_commit('h14'), head_commit('h15')
    c14 = land({'statements/s14.lean': 's14\n'}, 'statements/s14.lean (#14)', second=h14)
    c15 = land({'statements/s15.lean': 's15\n'}, 'statements/s15.lean (#15)')
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    st4 = fx / 'st4'
    st4.mkdir()
    (st4 / 'cursor').write_text(c11 + '\n')
    cz1, cz2 = fx / 'census-1.jsonl', fx / 'census-2.jsonl'
    cz1.write_text(json.dumps(dict(pr=14, head=h14, verdict='accepted', checker='remote', t=9000, env_commit=e12)) + '\n')
    cz2.write_text(json.dumps(dict(pr=15, head='e' * 40, verdict='accepted', checker='remote', t=9000)) + '\n')
    p40 = fx / 'p40'
    r = run_tool('plan', '--repo', str(mirror), '--state', str(st4), '--out', str(p40), '--main', c15, '--now', '9100',
                 '--census', str(cz1), str(cz2))
    got = sorted((x['commit'], x['pr'], x.get('env', '')) for x in la.jsonl(p40 / 'plan.jsonl'))
    check(r.returncode == 0 and got == sorted([(c12, 12, e12), (c14, 14, e12), (c15, 15, '')]),
          f'plan: the commit line, and every census file: {got} {r.stderr}')
    check(not any(x['commit'] == c13 for x in la.jsonl(p40 / 'queue.jsonl')), 'plan: a line not by the bot is not believed')
    # (git_merge.sh writes that line: tools/git_merge.sh's message, set by tools/verdict_one.sh from the verdict)
    gm = (ROOT / 'tools/git_merge.sh').read_text()
    check('Land-audit: leanfast $FPATH $LAND_AUDIT_REMOTE' in gm, 'git_merge.sh names a remote accept')
    # (the census artifacts: every one not read yet, oldest first, from a trusted batch-check run on main only; a fork's
    # newer artifact does not hide them; read once)
    ghd = fx / 'gh'
    ghd.mkdir()
    (ghd / 'gh').write_text('''#!/usr/bin/env python3
import io, json, os, sys, zipfile
d = os.path.dirname(os.path.abspath(sys.argv[0])); a = sys.argv[1:]
open(os.path.join(d, 'log'), 'a').write(' '.join(a) + '\\n')
url = a[2] if a[1] == '--paginate' else a[1]
if 'artifacts?name=bcensus' in url:
    sys.stdout.write(open(os.path.join(d, 'list.tsv')).read())
elif '/actions/runs/' in url:
    rid = url.rsplit('/', 1)[1]
    if rid in open(os.path.join(d, 'trusted')).read().split():
        print(rid)
elif url.endswith('/zip'):
    aid = url.split('/')[-2]
    p = os.path.join(d, aid + '.jsonl')
    if not os.path.exists(p):
        sys.exit(1)
    b = io.BytesIO()
    with zipfile.ZipFile(b, 'w') as z:
        z.writestr('verdicts.jsonl', open(p).read())
    sys.stdout.buffer.write(b.getvalue())
''')
    os.chmod(ghd / 'gh', 0o755)
    (ghd / 'trusted').write_text('101\n')
    (ghd / 'list.tsv').write_text('1\t2026-01-01T00:00:00Z\t101\tmain\n2\t2026-01-01T00:30:00Z\t102\tmain\n'
                                  '3\t2026-01-01T00:40:00Z\t103\tfeature\n4\t2026-01-01T01:00:00Z\t101\tmain\n'
                                  '5\t2026-01-01T01:10:00Z\t102\tmain\n')
    for aid in ('1', '2', '4', '5'):
        (ghd / f'{aid}.jsonl').write_text(json.dumps(dict(pr=int(aid), head='f' * 40, verdict='accepted', checker='remote', t=1)) + '\n')
    stc, cso = fx / 'stc', fx / 'cso'
    stc.mkdir()
    (stc / 'census-seen.json').write_text('{}\n')
    r = run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stc), '--out', str(cso), '--gh', str(ghd / 'gh'),
                 '--now', '100000')
    check(r.returncode == 0 and sorted(f.name for f in cso.iterdir()) == ['census-1.jsonl', 'census-4.jsonl'],
          f'census: every trusted artifact since the last read, not just the newest: {sorted(f.name for f in cso.iterdir())} {r.stdout}')
    (stc / 'census-seen.json').write_text((stc / 'census-seen.next.json').read_text())
    cso2 = fx / 'cso2'
    run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stc), '--out', str(cso2), '--gh', str(ghd / 'gh'), '--now', '100000')
    check(not cso2.exists() or not list(cso2.iterdir()), 'census: read once')
    stc1, cso3 = fx / 'stc1', fx / 'cso3'
    stc1.mkdir()
    run_tool('census-fetch', '--repo-name', 'o/r', '--state', str(stc1), '--out', str(cso3), '--gh', str(ghd / 'gh'), '--now', '100000')
    check(sorted(f.name for f in cso3.iterdir()) == [] and 'census-seen.next.json' in os.listdir(stc1),
          'census: a first run reads the newest only (here a fork\'s: none)')

    # (5) results: a line is believed only in its own shard's file; two lines for one file are a fault; any other file
    # name is ignored
    st5, o5 = fx / 'st5', fx / 'o5'
    st5.mkdir()
    ia = dict(id='site:a:proofs/a.lean::', source='site', commit='a' * 40, path='proofs/a.lean', tries=0)
    ib = dict(id='site:b:proofs/b.lean::', source='site', commit='b' * 40, path='proofs/b.lean', tries=0)
    la.write_jsonl(st5 / 'queue.jsonl', [ia, ib])
    la.write_jsonl(st5 / 'plan.jsonl', [dict(ia, shard=0), dict(ib, shard=1)])
    rs = fx / 'rs5'
    rs.mkdir()
    la.write_jsonl(rs / 'results-0.jsonl', [dict(id=ia['id'], cls='accepted', verdict='accepted')])
    la.write_jsonl(rs / 'results-1.jsonl', [dict(id=ia['id'], cls='rejected', verdict='rejected'),
                                            dict(id=ib['id'], cls='accepted'), dict(id=ib['id'], cls='accepted')])
    la.write_jsonl(rs / 'other.jsonl', [dict(id=ib['id'], cls='rejected')])
    run_tool('record', '--state', str(st5), '--plan', str(st5 / 'plan.jsonl'), '--out', str(o5), '--now', '1',
             *sorted(str(f) for f in rs.iterdir()))
    lg = (o5 / 'log.tsv').read_text()
    check(not (o5 / 'mismatch.json').exists() and '\tok\tsite\t' + 'a' * 40 in lg and '\tretry-fault\tsite\t' + 'b' * 40 in lg,
          f'record: a line from another shard, duplicates, another file: {lg}')

    # (6) recovery: a cursor off main resumes at start_at; a lost state (its birth tag there) is FATAL (and LOST: the
    # workflow saves nothing over it) unless start_at is given
    p6a = fx / 'p6a'
    r = run_tool('plan', '--repo', str(mirror), '--state', str(stx), '--out', str(p6a), '--main', main1, '--start-at', c0, '--now', '2000')
    check(not (p6a / 'FATAL').exists() and (p6a / 'cursor').read_text().strip() == main1 and len(la.jsonl(p6a / 'queue.jsonl')) == 3,
          f'plan: a cursor off main resumes at start_at: {r.stdout}')
    st6, p6b, p6c = fx / 'st6', fx / 'p6b', fx / 'p6c'
    st6.mkdir()
    run_tool('plan', '--repo', str(mirror), '--state', str(st6), '--out', str(p6b), '--main', main1, '--state-lost', '--now', '2000')
    check((p6b / 'FATAL').exists() and (p6b / 'LOST').exists() and la.jsonl(p6b / 'plan.jsonl') == [] and not (p6b / 'cursor').exists(),
          'plan: a lost state is FATAL, not a new start at main')
    run_tool('plan', '--repo', str(mirror), '--state', str(st6), '--out', str(p6c), '--main', main1, '--state-lost',
             '--start-at', c0, '--now', '2000')
    check(not (p6c / 'FATAL').exists() and (p6c / 'cursor').read_text().strip() == main1, 'plan: a lost state resumes at start_at')
    check(sh('git', '--git-dir', str(origin), 'rev-parse', '-q', '--verify', la.BORN_TAG, ok=False).returncode == 0,
          'save-state: the birth tag')

    # (7) false mismatches: an exit check.sh does not give with its verdict is a fault; a prerequisite lookup that
    # fails is a fault (not a missing statement); rejected at the landing's own prerequisites when one changed on main
    # since the server's check: "prereq changed", no MISMATCH
    check(la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 2) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 127) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 126) == 'fault'
          and la.classify({'verdict': 'accepted'}, 1) == 'fault'
          and la.classify({'verdict': 'rejected', 'reason': 'does not compile'}, 1) == 'rejected', 'classify: exits')
    land({'statements/q1.lean': 'q1\n', 'statements/q2.lean': 'q2\n'}, 'statements q (test)', env=base_env)
    eq = sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip()
    land({'statements/q1.lean': 'q1 changed\n'}, 'statements q1 changed (test)', env=base_env)
    hq1, hq2 = head_commit('hq1'), head_commit('hq2')
    cq1 = land({'proofs/q1.lean': 'REJECT\n'}, f'proofs/q1.lean (#21)\n\nLand-audit: leanfast proofs/q1.lean {eq}', second=hq1)
    cq2 = land({'proofs/q2.lean': 'REJECT\n'}, f'proofs/q2.lean (#22)\n\nLand-audit: leanfast proofs/q2.lean {eq}', second=hq2)
    pc_src = (seed / 'tools/proof_checkout.py').read_text()
    (seed / 'tools/proof_checkout.py').write_text('import sys\nsys.exit(1)\n')
    hq3 = head_commit('hq3')
    cq3 = land({'proofs/q2b.lean': 'REJECT\n'}, 'proofs/q2b.lean (#23)\n\nLand-audit: leanfast proofs/q2b.lean', second=hq3)
    (seed / 'tools/proof_checkout.py').write_text(pc_src)
    land({}, 'tools back (test)', env=base_env)
    sh('git', '-C', str(mirror), 'fetch', '-q', 'origin', '+main:main')
    st7, p7 = fx / 'st7', fx / 'p7'
    st7.mkdir()
    (st7 / 'cursor').write_text(eq + '\n')
    run_tool('plan', '--repo', str(mirror), '--state', str(st7), '--out', str(p7), '--main',
             sh('git', 'rev-parse', 'HEAD', cwd=seed).stdout.strip(), '--per-job', '1', '--now', '9000')
    res7 = {}
    for x in la.jsonl(p7 / 'plan.jsonl'):
        run_tool('audit', '--ws', str(ws), '--plan', str(p7 / 'plan.jsonl'), '--shard', str(x['shard']), '--results',
                 str(fx / f"r7-{x['shard']}.jsonl"), '--work', str(fx / 'work'), '--bwrap', str(bwrap), env=env)
        for y in la.jsonl(fx / f"r7-{x['shard']}.jsonl"):
            res7[y['commit']] = y
    check(res7.get(cq1, {}).get('cls') == 'prereq-changed', f'audit: a prerequisite changed since the check: {res7.get(cq1)}')
    check(res7.get(cq2, {}).get('cls') == 'rejected', f'audit: the same, its prerequisite unchanged: {res7.get(cq2)}')
    check(res7.get(cq3, {}).get('cls') == 'fault' and 'prerequisites could not be listed' in res7.get(cq3, {}).get('reason', ''),
          f'audit: a failed prerequisite lookup: {res7.get(cq3)}')

    # (8) a MISMATCH ends its job at once (exit 3, above) and the matrix stops (fail-fast); the files of the jobs that
    # were cancelled cost no try
    st8, o8 = fx / 'st8', fx / 'o8'
    st8.mkdir()
    la.write_jsonl(st8 / 'queue.jsonl', [ia, ib])
    la.write_jsonl(st8 / 'plan.jsonl', [dict(ia, shard=0), dict(ib, shard=1)])
    (fx / 'r8').mkdir()
    la.write_jsonl(fx / 'r8' / 'results-0.jsonl', [dict(id=ia['id'], cls='rejected', verdict='rejected', reason='does not compile')])
    run_tool('record', '--state', str(st8), '--plan', str(st8 / 'plan.jsonl'), '--out', str(o8), '--now', '1', str(fx / 'r8' / 'results-0.jsonl'))
    q8 = la.jsonl(o8 / 'queue.jsonl')
    check((o8 / 'mismatch.json').exists() and [(x['id'], x['tries']) for x in q8] == [(ib['id'], 0)], f'record: cancelled, no try: {q8}')

    # (10) an unresolved timeout is checked again after UNRESOLVED_RETRY_S, and leaves the list once the stock check
    # accepts it
    p10 = fx / 'p10'
    run_tool('plan', '--repo', str(mirror), '--state', str(o2), '--out', str(p10), '--main', main1,
             '--now', str(5000 + la.UNRESOLVED_RETRY_S + 1))
    plan10 = [x for x in la.jsonl(p10 / 'plan.jsonl') if x['commit'] in (c4, c6)]
    check(len(plan10) == 2, f'plan: unresolved files due again: {plan10}')
    (fx / 'r10').mkdir()
    la.write_jsonl(fx / 'r10' / 'results-0.jsonl', [dict(id=x['id'], cls='accepted', verdict='accepted') for x in la.jsonl(p10 / 'plan.jsonl')])
    o10 = fx / 'o10'
    run_tool('record', '--state', str(p10), '--plan', str(p10 / 'plan.jsonl'), '--out', str(o10), '--now', '99999', str(fx / 'r10' / 'results-0.jsonl'))
    check((o10 / 'log.tsv').read_text().count('ok-resolved') == 2 and la.jsonl(o10 / 'unresolved.jsonl') == [],
          'record: an unresolved file accepted leaves the list')

    # ---- the switch and the workflow ----
    check(la.mode_of('on\n# x') == 'on' and la.mode_of('shadow') == 'shadow' and la.mode_of('') == 'off'
          and la.mode_of('yes') == 'off' and la.mode_of(' off\n') == 'off', 'mode_of')
    check(la.mode_of((ROOT / '.github/land-audit').read_text()) in ('on', 'shadow', 'off'), 'the switch file reads')
    wf = (ROOT / '.github/workflows/land-audit.yml').read_text()
    check("github.repository == 'lefttosolve2/open-math-agents'" in wf, 'workflow: upstream only')
    check('runs-on: ubuntu-latest' in wf and 'self-hosted' not in wf, 'workflow: hosted runners only')
    check('x-access-token:${' not in wf and 'Bearer $J"' not in wf, 'workflow: no token on a command line')
    audit_job = wf.split('\n  audit:')[1].split('\n  record:')[0]
    check('secrets.' not in audit_job and 'contents: read' in audit_job and 'contents: write' not in audit_job,
          'workflow: the Lean job has no secret and a read-only token')
    check('cancel-in-progress: false' in wf and 'group: land-audit' in wf, 'workflow: one run at a time')
    check('tools/check.sh' in (ROOT / 'tools/land_audit.py').read_text(), 'the stock check.sh is what runs')
    check('$(ls' not in wf and 'results-${{ matrix.shard }}.jsonl' in audit_job and 'fail-fast: true' in audit_job,
          'workflow: the results file only, the list quoted, the matrix stops at a MISMATCH')
    rec_job = wf.split('\n  record:')[1]
    check('stop-pending.json' in rec_job and 'Red while a stop is pending' in rec_job and 'plan/LOST' in rec_job,
          'workflow: a pending stop retried and red; a lost state not saved over')
    check("LAND_AUDIT_PER_JOB || '5'" in wf, 'workflow: 5 files a job')
finally:
    shutil.rmtree(fx, ignore_errors=True)

if FAILS:
    print(f'land audit: {len(FAILS)} FAILED')
    sys.exit(1)
print('land audit: all checks passed')
