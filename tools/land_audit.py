#!/usr/bin/env python3
"""Land audit (Phase C, C1a): the stock tools/check.sh, again, on every file that landed on the checking server's word.

Two lanes land a file without the stock check:
  [site]   tools/site_batch.sh in land mode (SITE_REMOTE_ACCEPT=land, forced by the site lane split and by
           OMA_NO_LOCAL_CHECKS=1): its landing commit names each such file on a "Land-audit: leanfast <path>" line;
  [batch]  tools/batch_check.sh with BATCH_REMOTE=1: the checking server's accept is the verdict the merger lands; the
           batch checker's census (the artifact bcensus of .github/workflows/batch-check.yml) keeps each such verdict of
           the last 3 hours with "checker": "remote", and its landing is the commit on main titled "... (#<pr>)" (with
           the pull request's head as second parent when it has two).
.github/workflows/land-audit.yml runs this in three steps, the state on the branch land-audit-state (never main):
  plan    (no Lean) main's first-parent commits after the cursor read; the [site] files named, the [batch] landings of
          remote accepts (from the census, and from an index of the pull request landings of the last 72 hours, so an
          accept learnt late still finds its landing) queued; the cursor moved to main; at most LAND_AUDIT_MAX items
          (oldest first) planned, in shards.
  audit   (Lean, the CI environment of check-proof.yml; read-only token, no secret) each planned file checked by the
          landing commit's own, unmodified tools/check.sh, at that commit (tools/check.sh <file> verdict.json, as
          check-proof.yml runs it), one result line each.
  record  (no Lean) every result classified: accepted (fine), rejected (MISMATCH: leanfast accepted, stock rejected),
          a timeout, a kill, a fault or no result (tried once more; still so: reported, never a MISMATCH). The first
          MISMATCH: mismatch.json, which the workflow turns into the stop (.github/land-audit-stop on main, one commit,
          stop below) and an alert; every outcome in log.tsv, each MISMATCH in mismatch.tsv, on the state branch.
Subcommands: plan, audit, record, stop (the commit of the stop), stop-text.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

SUB_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
SITE_SUBJECT = re.compile(r"\[site\] [0-9]+ files \(claim [A-Za-z0-9_-]{1,80}\)")
PR_SUBJECT = re.compile(r".* \(#([1-9][0-9]{0,9})\)")
MARK = re.compile(r"Land-audit: leanfast (\S+)")
OID = re.compile(r"[0-9a-f]{40}")
BOT_EMAIL = '41898282+github-actions[bot]@users.noreply.github.com'
STOP_FILE = '.github/land-audit-stop'
KEEP_S = 72 * 3600          # remote accepts and pull request landings kept this long (the census holds 3 hours)
SCAN_MAX = 20000            # main commits read in one plan at most (the rest: the next run)
TRIES = 2                   # a timeout, a kill, a fault: tried once more, then reported


def git(repo, *args, data=None, check=True):
    out = subprocess.run(['git', '-C', str(repo), *args], input=data, capture_output=True, timeout=300)
    if check and out.returncode:
        raise RuntimeError(f"git {args[0]}: {out.stderr.decode(errors='replace')[-300:]}")
    return out.stdout.decode('utf-8', errors='replace')


def jsonl(path):
    rows = []
    try:
        for line in Path(path).read_text(encoding='utf-8').splitlines():
            try:
                row = json.loads(line)
            except ValueError:
                continue
            if isinstance(row, dict):
                rows.append(row)
    except OSError:
        pass
    return rows


def write_jsonl(path, rows):
    Path(path).write_text(''.join(json.dumps(r, sort_keys=True) + '\n' for r in rows), encoding='utf-8')


def read_text(path, default=''):
    try:
        return Path(path).read_text(encoding='utf-8')
    except OSError:
        return default


def mode_of(text):
    """.github/land-audit: its first word, on|shadow|off; anything else (or no file): off."""
    words = text.split()
    return words[0] if words and words[0] in ('on', 'shadow', 'off') else 'off'


def item_id(source, commit, path, pr):
    return f"{source}:{commit}:{path or ''}:{pr or ''}"


def commits(repo, cursor, main, limit=None):
    """main's first-parent commits after cursor, oldest first, the oldest `limit` (SCAN_MAX) of them: (sha, parents,
    committer email, time, message). (Not log --reverse --max-count: that keeps the newest and skips the oldest.)"""
    limit = limit or SCAN_MAX
    shas = git(repo, 'rev-list', '--first-parent', '--reverse', f'{cursor}..{main}').split()
    if not shas:
        return []
    end = shas[min(limit, len(shas)) - 1]
    raw = git(repo, 'log', '--first-parent', '--reverse', '--format=%H%x00%P%x00%ce%x00%ct%x00%B%x1e', f'{cursor}..{end}')
    out = []
    for rec in raw.split('\x1e'):
        rec = rec.lstrip('\n')
        if not rec:
            continue
        sha, parents, email, when, body = rec.split('\x00', 4)
        out.append((sha, parents.split(), email, int(when), body))
    return out


def census_remote(path):
    """(pr, head) -> time of the remote accepts in a census verdicts.jsonl."""
    found = {}
    for row in jsonl(path):
        try:
            pr, head, t = int(row['pr']), str(row['head']), int(row.get('t', 0))
        except (KeyError, TypeError, ValueError):
            continue
        if row.get('checker') == 'remote' and row.get('verdict') == 'accepted' and OID.fullmatch(head) and pr > 0:
            found[(pr, head)] = max(t, found.get((pr, head), 0))
    return found


def plan(args):
    state, out = Path(args.state), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    now = int(args.now or time.time())
    main = args.main
    if not OID.fullmatch(main):
        raise SystemExit('plan: main is not a commit id')
    cursor = read_text(state / 'cursor').strip()
    queue = jsonl(state / 'queue.jsonl')
    remote = jsonl(state / 'remote.jsonl')
    prs = jsonl(state / 'prs.jsonl')
    notes = []
    if not OID.fullmatch(cursor):
        cursor = args.start_at if args.start_at and OID.fullmatch(args.start_at) else main
        notes.append(f'first run: from {cursor[:12]}')
    elif args.start_at and OID.fullmatch(args.start_at) and args.start_at != cursor:
        notes.append(f'start_at {args.start_at[:12]} ignored: the cursor is {cursor[:12]}')
    if subprocess.run(['git', '-C', args.repo, 'merge-base', '--is-ancestor', cursor, main],
                      capture_output=True, timeout=300).returncode:
        # (main rewritten, or the cursor's commit not fetched: nothing is guessed; an operator sets start_at)
        (out / 'FATAL').write_text(f'the cursor {cursor} is not on main {main} (rewritten, or not fetched deep enough): '
                                   'nothing scanned; run the workflow with start_at to resume\n')
        for name in ('cursor', 'queue.jsonl', 'remote.jsonl', 'prs.jsonl'):
            if (state / name).exists():
                (out / name).write_bytes((state / name).read_bytes())
        write_jsonl(out / 'plan.jsonl', [])
        (out / 'shards.json').write_text('[]')
        return 0
    known = {r['id'] for r in queue if 'id' in r}

    def enqueue(item):
        item['id'] = item_id(item['source'], item['commit'], item.get('path'), item.get('pr'))
        if item['id'] not in known:
            known.add(item['id'])
            item.update(tries=0, queued=now)
            queue.append(item)

    # remote accepts: the census's, added to those kept (72 hours)
    acc = {(r['pr'], r['head']): r['t'] for r in remote if isinstance(r.get('pr'), int) and isinstance(r.get('head'), str)}
    for k, t in census_remote(args.census).items() if args.census else ():
        acc[k] = max(t, acc.get(k, 0))
    scanned = commits(args.repo, cursor, main, args.scan_max)
    for sha, parents, email, when, body in scanned:
        subject, _, rest = body.partition('\n')
        if SITE_SUBJECT.fullmatch(subject) and email == BOT_EMAIL and len(parents) == 1:
            for line in rest.splitlines():
                m = MARK.fullmatch(line.strip())
                if m and SUB_RE.fullmatch(m.group(1)):
                    enqueue(dict(source='site', commit=sha, path=m.group(1), landed=when))
            continue
        m = PR_SUBJECT.fullmatch(subject)
        if m and len(parents) in (1, 2):
            prs.append(dict(pr=int(m.group(1)), head=parents[1] if len(parents) == 2 else '', commit=sha, t=when))
    # every pull request landing kept matched against every remote accept kept: an accept learnt after its landing
    # was scanned still finds it (a two-parent landing: its head must be the accept's; a one-parent one: its number)
    heads = {}
    for pr, head in acc:
        heads.setdefault(pr, set()).add(head)
    for row in prs:
        hs = heads.get(row['pr'])
        if not hs or row.get('queued'):
            continue
        if row['head'] and row['head'] not in hs:
            continue
        head = row['head'] or sorted(hs)[0]
        enqueue(dict(source='batch-remote', commit=row['commit'], path=None, pr=row['pr'], head=head, landed=row['t']))
        row['queued'] = True
    cut = now - KEEP_S
    prs = [r for r in prs if r.get('t', 0) >= cut]
    remote = [dict(pr=pr, head=head, t=t) for (pr, head), t in sorted(acc.items()) if t >= cut]
    new_cursor = scanned[-1][0] if scanned else main
    # the plan: the oldest first, at most max_items, in shards of per_job
    todo = sorted(queue, key=lambda r: (r.get('landed', 0), r['id']))[:max(0, args.max_items)]
    per = max(1, args.per_job)
    shards = []
    for k, item in enumerate(todo):
        item = dict(item, shard=k // per)
        shards.append(item)
    write_jsonl(out / 'plan.jsonl', shards)
    (out / 'shards.json').write_text(json.dumps(sorted({r['shard'] for r in shards})))
    (out / 'cursor').write_text(new_cursor + '\n')
    write_jsonl(out / 'queue.jsonl', queue)
    write_jsonl(out / 'remote.jsonl', remote)
    write_jsonl(out / 'prs.jsonl', prs)
    summary = (f'land audit plan: {len(scanned)} commits of main read ({cursor[:12]}..{new_cursor[:12]}), '
               f'{len(queue)} files queued, {len(todo)} planned in {len({r["shard"] for r in shards})} jobs, '
               f'{len(remote)} remote accepts and {len(prs)} pull request landings kept')
    for n in notes:
        print(n)
    print(summary)
    (out / 'summary.txt').write_text('\n'.join(notes + [summary]) + '\n')
    (out / 'backlog').write_text(str(max(0, len(queue) - len(todo))) + '\n')
    return 0


# ---- audit (the Lean job) -------------------------------------------------------------------------------------------
def changed_paths(repo, commit):
    raw = git(repo, 'diff-tree', '--no-commit-id', '-r', '--no-renames', '--name-only', '-z', f'{commit}^1', commit)
    return [p for p in raw.split('\0') if p]


def classify(verdict, rc):
    """accepted | rejected (the stock check's own rejection) | timeout | fault (anything else: retried, never a trip)."""
    if not isinstance(verdict, dict):
        return 'timeout' if rc in (124, 137) else 'fault'
    v, reason = verdict.get('verdict'), str(verdict.get('reason') or '')
    if v == 'accepted':
        return 'accepted'
    if v == 'rejected':
        # (check.sh's "timeout: over 30 minutes" and a kill (OOM, a signal) are the runner's as much as the file's)
        if reason.startswith('timeout:') or re.match(r'does not compile \(exit [0-9]+: killed\)', reason):
            return 'timeout'
        return 'rejected'
    return 'fault'


def audit(args):
    """Each planned item of this shard: main at its commit checked out (sparse: tools data), the file and its lint
    prerequisites written from that commit, then tools/check.sh <file> verdict.json with OMA_CHECK_GIT_SOURCE=1, as
    check-proof.yml. One line of results.jsonl per item, written before the next item starts."""
    ws = Path(args.ws)
    res = Path(args.results)
    pin = read_text(args.pin).strip() if args.pin else ''
    items = [r for r in jsonl(args.plan) if str(r.get('shard')) == str(args.shard)]
    deadline = time.time() + args.budget
    for item in items:
        out = dict(id=item['id'], source=item['source'], commit=item['commit'], pr=item.get('pr'), path=item.get('path'))
        t0 = time.time()
        present = []
        try:
            if time.time() + 60 > deadline:
                out.update(cls='fault', reason='no time left in this job')
                continue
            commit = item['commit']
            if not OID.fullmatch(commit):
                out.update(cls='skip', reason='not a commit id')
                continue
            fetch = subprocess.run(['git', '-C', str(ws), 'fetch', '-q', '--no-tags', '--filter=blob:none',
                                    '--depth', '2', 'origin', commit], capture_output=True, timeout=600)
            if fetch.returncode:
                out.update(cls='fault', reason='the landing commit could not be fetched')
                continue
            paths = [p for p in changed_paths(ws, commit) if SUB_RE.fullmatch(p)]
            path = item.get('path')
            if item['source'] == 'batch-remote':
                if len(paths) != 1:
                    out.update(cls='skip', reason=f'the landing changes {len(paths)} Lean files, not one')
                    continue
                path = paths[0]
            elif path not in paths:
                # (a marker naming a file its commit did not change: not believed, nothing to audit)
                out.update(cls='skip', reason='the commit does not change the file it names')
                continue
            out['path'] = path
            subprocess.run(['git', '-C', str(ws), 'checkout', '-q', '-f', '--detach', commit], check=True,
                           capture_output=True, timeout=600)
            if pin:
                want = json.loads(git(ws, 'show', f'{commit}:data/catalog.json'))['meta']['upstreamCommit']
                if want != pin:
                    out.update(cls='fault', reason=f'formal-conjectures pin {want[:12]} at the commit, {pin[:12]} here')
                    continue
            target = ws / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(subprocess.run(['git', '-C', str(ws), 'cat-file', 'blob', f'{commit}:{path}'],
                                              check=True, capture_output=True, timeout=300).stdout)
            pre = subprocess.run([sys.executable, '-I', 'tools/proof_checkout.py', '--prerequisites', path], cwd=ws,
                                 capture_output=True, text=True, timeout=60)
            wanted = [p for p in pre.stdout.split('\n') if p] if pre.returncode == 0 else []
            if wanted:
                listed = git(ws, '--literal-pathspecs', 'ls-tree', '-z', '--name-only', commit, '--', *wanted)
                present = [p for p in listed.split('\0') if p]
                if present:
                    subprocess.run(['git', '--literal-pathspecs', '-C', str(ws), 'restore', '--ignore-skip-worktree-bits',
                                    f'--source={commit}', '--worktree', '--', *present], check=True,
                                   capture_output=True, timeout=300)
            vfile = Path(args.work) / 'verdict.json'
            vfile.unlink(missing_ok=True)
            env = dict(os.environ, OMA_CHECK_GIT_SOURCE='1')
            limit = int(min(args.check_timeout, max(60, deadline - time.time())))
            rc = subprocess.run(['timeout', '-k', '30', str(limit), 'tools/check.sh', path, str(vfile)], cwd=ws,
                                env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
            try:
                verdict = json.loads(vfile.read_text(encoding='utf-8'))
            except (OSError, ValueError):
                verdict = None
            out.update(cls=classify(verdict, rc), rc=rc,
                       verdict=(verdict or {}).get('verdict') if isinstance(verdict, dict) else None,
                       reason=str((verdict or {}).get('reason') or '')[:300] if isinstance(verdict, dict) else 'no verdict')
        except (subprocess.SubprocessError, OSError, ValueError, KeyError, RuntimeError) as error:
            out.update(cls='fault', reason=f'the audit could not run: {str(error)[:200]}')
        finally:
            # (the file and its prerequisites written for this check: gone before the next commit is checked out)
            for p in [out.get('path')] + present:
                if p and (SUB_RE.fullmatch(p) or p.startswith('content/proposals/')):
                    (ws / p).unlink(missing_ok=True)
            out['seconds'] = round(time.time() - t0, 1)
            with res.open('a', encoding='utf-8') as f:
                f.write(json.dumps(out, sort_keys=True) + '\n')
            print(f"{out.get('path') or item['id']}: {out.get('cls')} {out.get('reason', '')}", flush=True)
    return 0


# ---- record (no Lean) -----------------------------------------------------------------------------------------------
def record(args):
    """The plan's state (args.state, as plan wrote it) updated with the results; out: the new state, mismatch.json for
    the first MISMATCH of this run (none: no file), report.md for the run's summary."""
    state, out = Path(args.state), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    now = int(args.now or time.time())
    queue = jsonl(state / 'queue.jsonl')
    planned = {r['id']: r for r in jsonl(args.plan)}
    results = {}
    for f in args.results:
        for r in jsonl(f):
            if r.get('id') in planned:
                results[r['id']] = r   # (the last line of an item wins)
    log = []
    mismatches = []
    unresolved = []
    keep = []
    for item in queue:
        if item['id'] not in planned:
            keep.append(item)
            continue
        r = results.get(item['id']) or dict(cls='fault', reason='no result (the audit job failed or was cancelled)')
        cls = r.get('cls')
        path = r.get('path') or item.get('path') or ''
        row = dict(t=now, cls=cls, source=item['source'], commit=item['commit'], path=path, pr=item.get('pr'),
                   leanfast='accepted', stock=r.get('verdict') or '', reason=r.get('reason', ''), run=args.run_url)
        if cls == 'accepted':
            row['cls'] = 'ok'
        elif cls == 'rejected':
            row['cls'] = 'MISMATCH'
            mismatches.append(row)
        elif cls == 'skip':
            pass
        else:
            item['tries'] = item.get('tries', 0) + 1
            if item['tries'] < TRIES:
                row['cls'] = f'retry-{cls}'
                keep.append(item)
            else:
                row['cls'] = f'unresolved-{cls}'
                unresolved.append(row)
        log.append(row)
    for name in ('cursor', 'remote.jsonl', 'prs.jsonl'):
        if (state / name).exists():
            (out / name).write_bytes((state / name).read_bytes())
    write_jsonl(out / 'queue.jsonl', keep)
    old_log = read_text(state / 'log.tsv')
    old_mm = read_text(state / 'mismatch.tsv')

    def tsv(r):
        return '\t'.join(str(r.get(k) if r.get(k) is not None else '').replace('\t', ' ').replace('\n', ' ')
                         for k in ('t', 'cls', 'source', 'commit', 'path', 'pr', 'leanfast', 'stock', 'reason', 'run')) + '\n'
    (out / 'log.tsv').write_text(old_log + ''.join(tsv(r) for r in log), encoding='utf-8')
    (out / 'mismatch.tsv').write_text(old_mm + ''.join(tsv(r) for r in mismatches), encoding='utf-8')
    if mismatches:
        (out / 'mismatch.json').write_text(json.dumps(mismatches[0], sort_keys=True) + '\n')
    counts = {}
    for r in log:
        counts[r['cls']] = counts.get(r['cls'], 0) + 1
    lines = ['## Land audit', '', 'Results: ' + (', '.join(f'{k} {v}' for k, v in sorted(counts.items())) or 'none'),
             f'Queued after this run: {len(keep)}']
    for r in mismatches:
        lines.append(f"- **MISMATCH** `{r['path']}` at {r['commit']} ({r['source']}{', #' + str(r['pr']) if r['pr'] else ''}): "
                     f"leanfast accepted, stock check.sh {r['stock'] or 'rejected'}: {r['reason'][:200]}")
    for r in unresolved:
        lines.append(f"- unresolved ({r['cls']}) `{r['path']}` at {r['commit']}: {r['reason'][:200]}")
    (out / 'report.md').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    return 0


def stop_text(row, run_url):
    return (f"stop {int(time.time())} {row['commit']} {row['path']} {row['source']}\n"
            "\n"
            "Land audit stop (tools/land_audit.py, .github/workflows/land-audit.yml). While this file is on main, nothing\n"
            "lands on the checking server's word: tools/site_batch.sh runs as SITE_REMOTE_ACCEPT=check (a runner with no\n"
            "Lean claims nothing) and tools/batch_check.sh as BATCH_REMOTE=0.\n"
            f"The file {row['path']} landed at {row['commit']} ({row['source']}): leanfast accepted it, the stock\n"
            f"tools/check.sh {row.get('stock') or 'rejected'} it: {row.get('reason', '')[:300]}\n"
            f"Audit run: {run_url}\n"
            "Clearing it is a manual step (an operator removes this file on main once the cause is understood).\n")


def stop(args):
    """One commit on main adding .github/land-audit-stop (the text from args.text), on main as fetched now, pushed
    without force; a race (main moved) tried again, LAND_AUDIT_STOP_TRIES times. Already on main: nothing done.
    The push's credentials come from git's configuration (the environment), never from an argument."""
    repo = args.repo
    blob = git(repo, 'hash-object', '-w', '--stdin', data=Path(args.text).read_bytes()).strip()
    for attempt in range(1, args.tries + 1):
        f = subprocess.run(['git', '-C', repo, 'fetch', '-q', '--no-tags', '--filter=blob:none', '--depth', '1',
                            'origin', '+refs/heads/main:refs/land-audit/main'], capture_output=True, timeout=300)
        if f.returncode:
            print(f'stop: main could not be fetched (try {attempt})', file=sys.stderr)
            time.sleep(min(30, 5 * attempt))
            continue
        main = git(repo, 'rev-parse', 'refs/land-audit/main').strip()
        if git(repo, 'ls-tree', main, '--', STOP_FILE).strip():
            print(f'stop: already on main ({main[:12]})')
            return 0
        index = Path(args.work) / f'stop-index.{attempt}'
        env = dict(os.environ, GIT_INDEX_FILE=str(index))
        for cmd in (['read-tree', main], ['update-index', '--add', '--cacheinfo', f'100644,{blob},{STOP_FILE}']):
            subprocess.run(['git', '-C', repo, *cmd], env=env, check=True, capture_output=True, timeout=300)
        tree = subprocess.run(['git', '-C', repo, 'write-tree'], env=env, check=True, capture_output=True,
                              timeout=300).stdout.decode().strip()
        ident = dict(os.environ, GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=BOT_EMAIL,
                     GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=BOT_EMAIL)
        commit = subprocess.run(['git', '-C', repo, 'commit-tree', tree, '-p', main, '-m',
                                 'Land audit stop: leanfast accepted a file the stock check.sh rejected\n\n'
                                 'See .github/land-audit-stop.'], env=ident, check=True, capture_output=True,
                                timeout=300).stdout.decode().strip()
        p = subprocess.run(['git', '-C', repo, 'push', '-q', 'origin', f'{commit}:refs/heads/main'],
                           capture_output=True, timeout=300)
        if p.returncode == 0:
            print(f'stop: written on main ({commit})')
            Path(args.work, 'stop-commit').write_text(commit + '\n')
            return 0
        err = p.stderr.decode(errors='replace')
        print(f'stop: push refused (try {attempt}): {err.strip()[-200:]}', file=sys.stderr)
        if not re.search(r'fetch first|non-fast-forward|failed to update ref|cannot lock|incorrect old value', err):
            return 3   # (not a race: the caller may try another token)
        time.sleep(min(30, 2 * attempt))
    return 1


def save_state(args):
    """The files of args.dir as the tree of a new commit on the branch args.branch (its parent: the branch's tip as
    fetched now; none: the first), pushed without force. 0: saved; 1: not (the next run starts from the old state)."""
    repo = args.repo
    f = subprocess.run(['git', '-C', repo, 'fetch', '-q', '--no-tags', '--depth', '1', 'origin',
                        f'+refs/heads/{args.branch}:refs/land-audit/state'], capture_output=True, timeout=300)
    parent = []
    if f.returncode == 0:
        parent = ['-p', git(repo, 'rev-parse', 'refs/land-audit/state').strip()]
    elif subprocess.run(['git', '-C', repo, 'ls-remote', '--exit-code', '--heads', 'origin', args.branch],
                        capture_output=True, timeout=120).returncode != 2:
        print('state: the state branch could not be read: not saved', file=sys.stderr)
        return 1
    entries = []
    for name in sorted(os.listdir(args.dir)):
        path = Path(args.dir, name)
        if path.is_file() and re.fullmatch(r'[A-Za-z0-9_.-]+', name):
            blob = git(repo, 'hash-object', '-w', '--', str(path)).strip()
            entries.append(f'100644 blob {blob}\t{name}\n')
    tree = git(repo, 'mktree', data=''.join(entries).encode()).strip()
    ident = dict(os.environ, GIT_AUTHOR_NAME='github-actions[bot]', GIT_AUTHOR_EMAIL=BOT_EMAIL,
                 GIT_COMMITTER_NAME='github-actions[bot]', GIT_COMMITTER_EMAIL=BOT_EMAIL)
    commit = subprocess.run(['git', '-C', repo, 'commit-tree', tree, *parent, '-m', args.message], env=ident,
                            check=True, capture_output=True, timeout=120).stdout.decode().strip()
    p = subprocess.run(['git', '-C', repo, 'push', '-q', 'origin', f'{commit}:refs/heads/{args.branch}'],
                       capture_output=True, timeout=300)
    if p.returncode:
        print(f"state: push refused: {p.stderr.decode(errors='replace').strip()[-200:]}", file=sys.stderr)
        return 1
    print(f'state: saved ({commit[:12]})')
    return 0


def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('plan')
    p.add_argument('--repo', required=True)
    p.add_argument('--state', required=True)
    p.add_argument('--out', required=True)
    p.add_argument('--main', required=True)
    p.add_argument('--census', default='')
    p.add_argument('--start-at', default='')
    p.add_argument('--max-items', type=int, default=12)
    p.add_argument('--per-job', type=int, default=4)
    p.add_argument('--now', type=int, default=0)
    p.add_argument('--scan-max', type=int, default=SCAN_MAX)
    a = sub.add_parser('audit')
    a.add_argument('--ws', required=True)
    a.add_argument('--plan', required=True)
    a.add_argument('--shard', required=True)
    a.add_argument('--results', required=True)
    a.add_argument('--work', required=True)
    a.add_argument('--pin', default='')
    a.add_argument('--check-timeout', type=int, default=3300)
    a.add_argument('--budget', type=int, default=4 * 3600)
    r = sub.add_parser('record')
    r.add_argument('--state', required=True)
    r.add_argument('--plan', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--run-url', default='')
    r.add_argument('--now', type=int, default=0)
    r.add_argument('results', nargs='*')
    s = sub.add_parser('stop')
    s.add_argument('--repo', required=True)
    s.add_argument('--text', required=True)
    s.add_argument('--work', required=True)
    s.add_argument('--tries', type=int, default=int(os.environ.get('LAND_AUDIT_STOP_TRIES', '6')))
    t = sub.add_parser('stop-text')
    t.add_argument('--mismatch', required=True)
    t.add_argument('--run-url', default='')
    v = sub.add_parser('save-state')
    v.add_argument('--repo', required=True)
    v.add_argument('--dir', required=True)
    v.add_argument('--branch', default='land-audit-state')
    v.add_argument('--message', default='land audit state')
    m = sub.add_parser('mode')
    m.add_argument('file')
    args = ap.parse_args(argv)
    if args.cmd == 'plan':
        return plan(args)
    if args.cmd == 'audit':
        return audit(args)
    if args.cmd == 'record':
        return record(args)
    if args.cmd == 'stop':
        return stop(args)
    if args.cmd == 'stop-text':
        sys.stdout.write(stop_text(json.loads(read_text(args.mismatch)), args.run_url))
        return 0
    if args.cmd == 'save-state':
        return save_state(args)
    if args.cmd == 'mode':
        print(mode_of(read_text(args.file)))
        return 0
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
