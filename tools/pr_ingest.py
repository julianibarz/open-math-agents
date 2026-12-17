#!/usr/bin/env python3
"""Durable PR-file intake (038). Run one resumable page, from a trusted main checkout.

    python3 -I tools/pr_ingest.py ROOT OWNER/REPO [--pages N]

The dispatcher supplies ROOT/base and its gh token wrapper. Only names from the
listing are read; no PR code is executed. A reservation is not a checked offer.
"""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from writer_admission import OID, PATH, literal, store
from current_revisions import query_for

QUERY = '''query($owner:String!,$name:String!,$cursor:String) {
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequests(states:OPEN,baseRefName:"main",first:100,after:$cursor,
                 orderBy:{field:CREATED_AT,direction:ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes { number headRefOid baseRefName createdAt isDraft
        files(first:100) { totalCount pageInfo { hasNextPage endCursor }
          nodes { path changeType } }
      }
    }
  }
}'''
FILE_QUERY = '''query($owner:String!,$name:String!,$number:Int!,$cursor:String) {
  repository(owner:$owner,name:$name) { nameWithOwner
    pullRequest(number:$number) { number headRefOid baseRefName state createdAt isDraft
      files(first:100,after:$cursor) { totalCount pageInfo { hasNextPage endCursor }
        nodes { path changeType } }
    }
  }
}'''
MARKER = 'pr-ingest-used'


def mode(root):
    """A whole, single-word switch. Extra fields, invalid UTF-8 and absent = off."""
    try:
        fields = (Path(root) / 'base/.github/pr-ingest').read_text().split()
    except (OSError, UnicodeError):
        return 'off'
    return fields[0] if len(fields) == 1 and fields[0] in ('off', 'shadow', 'use') else 'off'


def timestamp(value):
    if not isinstance(value, str):
        raise ValueError('missing timestamp')
    value = datetime.fromisoformat(value.replace('Z', '+00:00'))
    if value.tzinfo is None:
        raise ValueError('timestamp without timezone')
    return value.astimezone(timezone.utc)


def graphql(repo, query, variables, root):
    owner, name = repo.split('/')
    payload = json.dumps(dict(query=query, variables=dict(owner=owner, name=name, **variables)))
    # Like gh_get/intake_graphql: Bash preserves the dispatcher's exported gh
    # wrapper (installation-token rotation), and only transport errors pace it.
    run = subprocess.run(['bash', '-c', 'gh api graphql --input -'], input=payload,
                         capture_output=True, text=True, timeout=30)
    try:
        reply = json.loads(run.stdout)
    except ValueError:
        reply = {}
    if not isinstance(reply, dict) or not isinstance(reply.get('errors', []), list):
        raise ValueError('invalid GraphQL response')
    limited = (re.search(r'HTTP 429|gitmon|secondary rate limit|API rate limit exceeded', run.stderr)
               or any(isinstance(e, dict) and e.get('type') == 'RATE_LIMITED' for e in reply.get('errors', [])))
    if limited:
        with (Path(root) / 'intake-429').open('a') as f:
            print(int(datetime.now(timezone.utc).timestamp()), file=f)
    if run.returncode or reply.get('errors'):
        raise RuntimeError('PR intake GraphQL read failed')
    envelope = reply.get('data')
    data = envelope.get('repository') if isinstance(envelope, dict) else None
    if not isinstance(data, dict) or str(data.get('nameWithOwner', '')).casefold() != repo.casefold():
        raise ValueError('PR intake repository mismatch')
    return data


def connection(value):
    if not isinstance(value, dict) or not isinstance(value.get('nodes'), list) or len(value['nodes']) > 100:
        raise ValueError('incomplete connection')
    page = value.get('pageInfo')
    if (not isinstance(page, dict) or type(page.get('hasNextPage')) is not bool
            or page['hasNextPage'] and (not isinstance(page.get('endCursor'), str) or not page['endCursor'])
            or page.get('endCursor') is not None and not isinstance(page['endCursor'], str)
            or page['hasNextPage'] and not value['nodes']):
        raise ValueError('incomplete page info')
    return value['nodes'], page


def identity(pr):
    if (not isinstance(pr, dict) or type(pr.get('number')) is not int or not 0 < pr['number'] < 10**9
            or not isinstance(pr.get('headRefOid'), str) or not OID.fullmatch(pr['headRefOid'])
            or pr.get('baseRefName') != 'main' or type(pr.get('isDraft')) is not bool):
        raise ValueError('invalid PR identity')
    timestamp(pr.get('createdAt'))
    return tuple(pr[k] for k in ('number', 'headRefOid', 'baseRefName', 'createdAt', 'isDraft'))


def all_files(repo, pr, root, read=graphql):
    """Overflow file pages are read separately; never certify a truncated PR."""
    original = identity(pr)
    files, cursors, value, total = [], set(), pr.get('files'), None
    while True:
        nodes, page = connection(value)
        count = value.get('totalCount')
        if type(count) is not int or count < 0 or count > 10000 or total is not None and total != count:
            raise ValueError('file count changed or unsupported')
        total = count
        for item in nodes:
            if (not isinstance(item, dict) or not isinstance(item.get('path'), str) or not item['path']
                    or item.get('changeType') not in ('ADDED', 'MODIFIED', 'DELETED', 'RENAMED', 'COPIED', 'CHANGED')):
                raise ValueError('invalid changed file')
        files.extend(nodes)
        if len({f['path'] for f in files}) != len(files) or len(files) > total:
            raise ValueError('duplicate or excess changed file')
        if not page['hasNextPage']:
            if len(files) != total:
                raise ValueError('truncated changed files')
            return files
        cursor = page['endCursor']
        if cursor in cursors:
            raise ValueError('repeated file cursor')
        cursors.add(cursor)
        other = read(repo, FILE_QUERY, dict(number=pr['number'], cursor=cursor), root).get('pullRequest')
        if identity(other) != original or other.get('state') != 'OPEN':
            raise ValueError('PR changed during file pagination')
        value = other.get('files')


def git(repo, *args, binary=False):
    # A sparse/partial clone must fail closed, never implicitly fetch a file.
    result = subprocess.check_output(['git', '-C', str(repo), *args],
                                     env=dict(os.environ, GIT_NO_LAZY_FETCH='1'), text=not binary, timeout=30)
    return result if binary else result.strip()


def local_heads(repo, prs):
    """Fetch only immutable heads missing locally, in one transport for the page."""
    if not prs:
        return
    heads = list(dict.fromkeys(p['headRefOid'] for p in prs))
    answer = subprocess.run(['git', '-C', str(repo), 'cat-file', '--batch-check=%(objectname) %(objecttype)'],
                            input=''.join(h + '\n' for h in heads), text=True, capture_output=True, check=True,
                            env=dict(os.environ, GIT_NO_LAZY_FETCH='1'), timeout=30)
    held = {line.split()[0] for line in answer.stdout.splitlines() if line.endswith(' commit')}
    missing = [p for p in prs if p['headRefOid'] not in held]
    if missing:
        subprocess.run(['git', '-C', str(repo), 'fetch', '--quiet', '--no-tags', '--depth=1', 'origin',
                        *(f"refs/pull/{p['number']}/head" for p in missing)], check=True, timeout=90,
                       stdout=subprocess.DEVNULL)
    # A force-push racing the fetch cannot turn another head into this listing's.
    for head in heads:
        if git(repo, 'cat-file', '-t', head) != 'commit':
            raise ValueError('listed head unavailable')


def prepare_file(repo, main, head, item):
    path, change = item['path'], item['changeType']
    result = dict(path=path, change=change)
    if not PATH.fullmatch(path):
        return dict(result, reason='unsupported-path')
    if change != 'ADDED' and not (change == 'MODIFIED' and path.startswith('proofs/')):
        return dict(result, reason='unsupported-change')
    entry = git(repo, 'ls-tree', head, '--', path)
    match = re.fullmatch(r'100(?:644|755) blob ([0-9a-f]{40})\t(.+)', entry)
    if not match or match[2] != path:
        raise ValueError('listed file missing from immutable head')
    result.update(blob=match[1], mode='new' if change == 'ADDED' else 'replace')
    # Use the publisher's exact new-file, prooflen and Credit/Source rules.
    from writer_publish import file_problem
    reason = file_problem(repo, main, result)
    return dict(result, reason=reason) if reason else result


def sync_mode(root, db=store, force=False):
    """Also called by the publisher before selection: use cannot race bootstrap.

    Off on a never-enabled installation has no DB dependency. The local marker
    only remembers to clear a previously active durable barrier; it is not state.
    """
    root = Path(root)
    current = mode(root)
    marker = root / MARKER
    if current == 'off' and not marker.exists():
        # A new runner has no local marker. The publisher already has a store;
        # clear a former runner's barrier too, while still supporting pre-038.
        if not force or db("SELECT to_regprocedure('merger_handoff.pr_ingest_mode(text)') IS NOT NULL;") != 't':
            return None
    if current != 'off':
        marker.touch()
    state = json.loads(db('SET synchronous_commit = on;\n'
                         f'SELECT merger_handoff.pr_ingest_mode({literal(current)});'))
    if state['mode'] != current:
        raise RuntimeError('PR intake mode transition is waiting for a staged publication')
    return state


def missing_prs(root, repo, state, present, read, db):
    """An OPEN listing can shrink between pages. Absence never proves closure."""
    unseen = [json.loads(line) for line in db(
        'SELECT row_to_json(p) FROM (SELECT pr, head FROM merger_handoff.pr_ingest_pr p '
        f"WHERE sweep <> {int(state['sweep'])} AND EXISTS (SELECT FROM merger_handoff.pr_ingest_file i "
        'JOIN merger_handoff.review r ON r.id = i.review_id WHERE i.pr = p.pr '
        'AND r.intake_pending AND r.disposition IS NULL)) p;').splitlines()]
    unseen = [p for p in unseen if p['pr'] not in present]
    closed = []
    for start in range(0, len(unseen), 32):
        part = unseen[start:start + 32]
        reply = read(repo, query_for(p['pr'] for p in part), {}, root)
        for old in part:
            node = reply.get(f"p{old['pr']}")
            if (not isinstance(node, dict) or node.get('number') != old['pr']
                    or node.get('state') not in ('OPEN', 'CLOSED', 'MERGED')
                    or not isinstance(node.get('baseRefName'), str)):
                raise ValueError('unconfirmed absent PR')
            if node['state'] == 'OPEN' and node['baseRefName'] == 'main':
                db('SET synchronous_commit = on;\n'
                   f"SELECT merger_handoff.pr_ingest_restart({int(state['generation'])});")
                raise RuntimeError('open PR omitted by changing listing; restart scan')
            closed.append(old)
    return closed


def run_page(root, repo_name, read=graphql, db=store, fetch=local_heads):
    root = Path(root)
    state = sync_mode(root, db)
    if state is None or state['mode'] == 'off':
        return 'off'
    checkout = root / 'base'
    main = git(checkout, 'rev-parse', '--verify', 'HEAD^{commit}')
    # The database starts the sweep BEFORE its first read; a final page can only
    # cover that instant, never the later response time (new PRs can race it).
    if state.get('scan_started') is None:
        state = json.loads(db('SET synchronous_commit = on;\n'
                              f"SELECT merger_handoff.pr_ingest_begin({state['generation']});"))
    response = read(repo_name, QUERY, dict(cursor=state.get('cursor')), root)
    prs, page = connection(response.get('pullRequests'))
    last = timestamp(state['last_created']) if state.get('last_created') else None
    numbers = set()
    snapshots = []
    for pr in prs:
        identity(pr)
        created = timestamp(pr['createdAt'])
        if pr['number'] in numbers or last is not None and created < last:
            raise ValueError('PR listing is not in creation order')
        numbers.add(pr['number'])
        last = created
        snapshots.append((pr, all_files(repo_name, pr, root, read)))
    if page['hasNextPage'] and page['endCursor'] == state.get('cursor'):
        raise ValueError('PR cursor did not advance')
    fetch(checkout, [pr for pr, files in snapshots if any(PATH.fullmatch(f['path']) and
                   (f['changeType'] == 'ADDED' or f['changeType'] == 'MODIFIED' and f['path'].startswith('proofs/'))
                   for f in files)])
    rows = [dict(pr=pr['number'], head=pr['headRefOid'], created_at=pr['createdAt'], draft=pr['isDraft'],
                 files=[prepare_file(checkout, main, pr['headRefOid'], f) for f in files]) for pr, files in snapshots]
    closed = [] if page['hasNextPage'] else missing_prs(root, repo_name, state, numbers, read, db)
    # No cursor/first-seen/watermark moves on a partial read, failed dedupe,
    # lost CAS or SQL failure. A lost successful reply replays idempotently.
    payload = dict(generation=state['generation'], cursor=state.get('cursor'), main=main, prs=rows,
                   next_cursor=page['endCursor'] if page['hasNextPage'] else None, complete=not page['hasNextPage'],
                   closed=closed)
    return db('SET synchronous_commit = on;\n'
              f'SELECT merger_handoff.pr_ingest_page({literal(json.dumps(payload))}::jsonb);', timeout=60)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('repository')
    parser.add_argument('--pages', type=int, default=1)
    parser.add_argument('--reject', nargs=4, metavar=('PR', 'HEAD', 'PATH', 'REASON'),
                        help='trusted checker: persist one exact-head rejection instead of scanning')
    args = parser.parse_args()
    if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', args.repository) or not 1 <= args.pages <= 100:
        parser.error('invalid repository or page bound')
    try:
        if args.reject:
            pr, head, path, reason = args.reject
            if (not re.fullmatch(r'[1-9][0-9]{0,8}', pr) or not OID.fullmatch(head) or not PATH.fullmatch(path)
                    or not re.fullmatch(r'[a-z][a-z0-9-]{0,39}', reason)):
                raise ValueError('invalid rejection')
            state = sync_mode(args.root)
            if state is None or state['mode'] == 'off':
                print('PR intake: off')
                return 0
            answer = store('SET synchronous_commit = on;\n'
                           f'SELECT merger_handoff.pr_ingest_reject({int(pr)}, {literal(head)}, '
                           f'{literal(path)}, {literal(reason)});')
            print('PR intake: rejected' if answer == 't' else 'PR intake: rejection not acknowledged')
            return 0 if answer == 't' else 1
        for _ in range(args.pages):
            answer = run_page(args.root, args.repository)
            print(f'PR intake: {answer}', flush=True)
            if answer in ('off', 'complete'):
                break
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        # Neither psql connection details nor a subprocess's untrusted output.
        print(f'PR intake: page not acknowledged ({type(error).__name__})', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
