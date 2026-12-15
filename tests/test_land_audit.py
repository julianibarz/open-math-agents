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
                    GIT_COMMITTER_EMAIL='t@t', GIT_CONFIG_NOSYSTEM='1')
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
f=$1; out=$2; echo "$f $OMA_CHECK_GIT_SOURCE" >> "$CHECK_LOG"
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
    sh('git', '-C', str(ws), 'sparse-checkout', 'set', 'tools', 'data')
    sh('git', '-C', str(ws), 'checkout', '-q', 'main')
    (fx / 'pin').write_text('a' * 40 + '\n')
    (fx / 'work').mkdir()
    env = dict(base_env, CHECK_LOG=str(fx / 'check.log'))
    for shard in ('0', '1', '2'):
        r = run_tool('audit', '--ws', str(ws), '--plan', str(p1 / 'plan.jsonl'), '--shard', shard, '--results',
                     str(fx / f'res-{shard}.jsonl'), '--work', str(fx / 'work'), '--pin', str(fx / 'pin'),
                     '--check-timeout', '20', env=env)
        check(r.returncode == 0, f'audit {shard}: {r.stderr}')
    res = {}
    for shard in ('0', '1', '2'):
        for x in la.jsonl(fx / f'res-{shard}.jsonl'):
            res[(x['commit'], x.get('path'))] = x
    check(res.get((c1, 'statements/s2.lean'), {}).get('cls') == 'accepted', f"audit accept: {res.get((c1, 'statements/s2.lean'))}")
    check(res.get((c1, 'proofs/s1.lean'), {}).get('cls') == 'rejected', f"audit reject: {res.get((c1, 'proofs/s1.lean'))}")
    check(res.get((c1, 'statements/zz.lean'), {}).get('cls') == 'skip', f"audit forged line: {res.get((c1, 'statements/zz.lean'))}")
    check(res.get((c4, 'statements/s7.lean'), {}).get('cls') == 'timeout', f"audit timeout: {res}")
    check(res.get((c6, 'statements/s9.lean'), {}).get('cls') == 'fault', f"audit no verdict: {res}")
    log = (fx / 'check.log').read_text().split('\n')
    check('proofs/s1.lean 1' in log and 'statements/s2.lean 1' in log, f'check.sh called with OMA_CHECK_GIT_SOURCE=1: {log}')
    leftover = [p for p in ('proofs/s1.lean', 'statements/s1.lean', 'statements/s2.lean') if (ws / p).exists()]
    check(not leftover, f'audit: files left in the checkout: {leftover}')
    # (a pin that differs: a fault, no check)
    (fx / 'pin2').write_text('d' * 40 + '\n')
    run_tool('audit', '--ws', str(ws), '--plan', str(p1 / 'plan.jsonl'), '--shard', '0', '--results',
             str(fx / 'res-pin.jsonl'), '--work', str(fx / 'work'), '--pin', str(fx / 'pin2'), env=env)
    check(all(x['cls'] in ('fault', 'skip') for x in la.jsonl(fx / 'res-pin.jsonl')), 'audit: a different pin is a fault')
    # (the classification)
    check(la.classify({'verdict': 'rejected', 'reason': 'does not compile (exit 137: killed)'}, 1) == 'timeout', 'kill')
    check(la.classify(None, 124) == 'timeout' and la.classify(None, 2) == 'fault', 'no verdict')
    check(la.classify({'verdict': 'fault'}, 2) == 'fault' and la.classify({'verdict': 'rejected', 'reason': 'lint: x'}, 1) == 'rejected', 'cls')

    # ---- record ----
    o1 = fx / 'o1'
    results = [str(fx / f'res-{s}.jsonl') for s in '012']
    r = run_tool('record', '--state', str(p1), '--plan', str(p1 / 'plan.jsonl'), '--out', str(o1), '--run-url', 'R1',
                 '--now', '3000', *results)
    check(r.returncode == 0, f'record: {r.stderr}')
    mm = json.loads((o1 / 'mismatch.json').read_text()) if (o1 / 'mismatch.json').exists() else {}
    check(mm.get('path') == 'proofs/s1.lean' and mm.get('commit') == c1 and mm.get('leanfast') == 'accepted'
          and mm.get('stock') == 'rejected', f'record: the MISMATCH {mm}')
    q = la.jsonl(o1 / 'queue.jsonl')
    check(sorted(x['commit'] for x in q) == sorted([c4, c6]) and all(x['tries'] == 1 for x in q), f'record: retries {q}')
    check((o1 / 'cursor').read_text().strip() == main1, 'record: the cursor kept')
    logt = (o1 / 'log.tsv').read_text()
    check('\tMISMATCH\tsite\t' + c1 + '\tproofs/s1.lean' in logt and '\tok\tsite\t' in logt and 'retry-timeout' in logt
          and 'retry-fault' in logt and '\tskip\t' in logt, f'record: log {logt}')
    check(len((o1 / 'mismatch.tsv').read_text().splitlines()) == 1, 'record: mismatch.tsv')
    # (second run: the timeout and the fault tried once more, still bad: reported, dropped, never a MISMATCH)
    p2 = fx / 'p2'
    run_tool('plan', '--repo', str(mirror), '--state', str(o1), '--out', str(p2), '--main', main1, '--census',
             str(census), '--now', '4000')
    plan2 = la.jsonl(p2 / 'plan.jsonl')
    check(sorted(x['commit'] for x in plan2) == sorted([c4, c6]), f'plan 2: only the retries {plan2}')
    for x in plan2:
        x.pop('shard')
    write = fx / 'res2.jsonl'
    write.write_text(''.join(json.dumps(dict(id=x['id'], cls='timeout', reason='timeout: over 30 minutes')) + '\n' for x in plan2))
    o2 = fx / 'o2'
    for f in ('log.tsv', 'mismatch.tsv'):
        shutil.copy(o1 / f, p2 / f)
    run_tool('record', '--state', str(p2), '--plan', str(p2 / 'plan.jsonl'), '--out', str(o2), '--now', '5000', str(write))
    check(not (o2 / 'mismatch.json').exists() and la.jsonl(o2 / 'queue.jsonl') == [], 'record 2: no trip, dropped')
    check((o2 / 'log.tsv').read_text().count('unresolved-timeout') == 2, 'record 2: reported unresolved')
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
    check(la.jsonl(p3 / 'plan.jsonl') == [], 'late: nothing before the accept is known')
    census2 = fx / 'census2.jsonl'
    census2.write_text(json.dumps(dict(pr=11, head=h11, verdict='accepted', checker='remote', t=5900)) + '\n')
    p4 = fx / 'p4'
    run_tool('plan', '--repo', str(mirror), '--state', str(p3), '--out', str(p4), '--main', c11, '--census', str(census2), '--now', '6100')
    check([(x['commit'], x['pr']) for x in la.jsonl(p4 / 'plan.jsonl')] == [(c11, 11)], f"late accept: {la.jsonl(p4 / 'plan.jsonl')}")
    p5 = fx / 'p5'
    run_tool('plan', '--repo', str(mirror), '--state', str(p4), '--out', str(p5), '--main', c11, '--census', str(census2), '--now', '6200')
    check(len(la.jsonl(p5 / 'queue.jsonl')) == 1, 'late accept: queued once')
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
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'))
    check(r.returncode == 0 and 'try 1' in r.stderr, f'stop: a race tried again: {r.stdout} {r.stderr}')
    hook.write_text('#!/usr/bin/env bash\necho "protected branch hook declined" >&2; exit 1\n')
    sh('git', '--git-dir', str(origin), 'update-ref', 'refs/heads/main', c11)
    r = run_tool('stop', '--repo', str(rec), '--text', str(fx / 'stop.txt'), '--work', str(fx / 'sw'))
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
finally:
    shutil.rmtree(fx, ignore_errors=True)

if FAILS:
    print(f'land audit: {len(FAILS)} FAILED')
    sys.exit(1)
print('land audit: all checks passed')
