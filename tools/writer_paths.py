"""Determine whether an unresolved review's immutable Git head contains a candidate file."""
import json
import os
import re
import subprocess
from merger_turn import different_problem


# A large repository can take seconds to resolve each group of tree lookups.
MAX_LOOKUPS = 24


def local_files(repo, pairs):
    """Unknown commits stay unknown; an absent path is evidence only in a local commit."""
    pairs = [(head, path) for head, path in pairs
             if re.fullmatch(r'[0-9a-f]{40}', head) and '\n' not in path and '\r' not in path]
    if not pairs:
        return {}
    heads = list(dict.fromkeys(head for head, _ in pairs))
    expressions = heads + [head + ':' + path for head, path in pairs]
    result = subprocess.run(['git', '--no-lazy-fetch', '-C', str(repo), 'cat-file',
                             '--batch-check=%(objectname) %(objecttype)'],
                            input='\n'.join(expressions) + '\n', capture_output=True, text=True,
                            check=True, timeout=30).stdout.splitlines()
    if len(result) != len(expressions):
        return {}
    commits = {head for head, answer in zip(heads, result) if answer == head + ' commit'}
    return {pair: not answer.endswith(' missing') for pair, answer in zip(pairs, result[len(heads):])
            if pair[0] in commits}


def github_files(repo, pairs):
    owner, name = repo.split('/')
    heads = list(dict.fromkeys(head for head, _ in pairs))
    head_keys = {head: f'h{i}' for i, head in enumerate(heads)}
    fields = [f'{alias}:object(oid:{json.dumps(head)}){{__typename oid}}' for head, alias in head_keys.items()]
    for i, (head, path) in enumerate(pairs):
        fields.append(f'f{i}:object(expression:{json.dumps(head + ":" + path)}){{oid}}')
    query = ('query($owner:String!,$name:String!){repository(owner:$owner,name:$name){nameWithOwner ' +
             ' '.join(fields) + '}}')
    payload = json.dumps({'query': query, 'variables': {'owner': owner, 'name': name}})
    reply = subprocess.run(['bash', '-c', 'gh api graphql --input -'], input=payload, text=True,
                           capture_output=True, timeout=8, check=True)
    return parse_files(repo, pairs, head_keys, json.loads(reply.stdout))


def parse_files(repo, pairs, head_keys, reply):
    # A null path is evidence only in a complete, error-free answer for a
    # positively identified commit in the requested repository.
    data = (reply.get('data') or {}).get('repository') or {}
    if reply.get('errors') or (data.get('nameWithOwner') or '').casefold() != repo.casefold():
        return {}
    result = {}
    for i, (head, path) in enumerate(pairs):
        alias = f'f{i}'
        if data.get(head_keys[head]) != {'__typename': 'Commit', 'oid': head} or alias not in data:
            continue
        entry = data[alias]
        if entry is None:
            result[head, path] = False
        elif isinstance(entry, dict) and re.fullmatch(r'[0-9a-f]{40}', entry.get('oid') or ''):
            result[head, path] = True
    return result


def refresh(repo, turns, rows, presence, read=github_files):
    if os.environ.get('OMA_PROOFS_SHARDED') == '1':
        return _refresh_sharded(repo, turns, rows, presence, read)
    # At most one bounded request per tick, outside both publication locks.
    # Retain positive as well as negative answers so an existing file doesn't
    # consume the read allowance on every pass.
    unresolved = sorted({turn for turn in turns if not turn.path and turn.head})
    active_heads = {turn.head for turn in unresolved}
    active_paths = {row['path'] for row in rows}
    for pair in list(presence):
        if pair[0] not in active_heads or pair[1] not in active_paths:
            del presence[pair]
    limit = 8192 if read is local_files else MAX_LOOKUPS
    requested = {}
    for row in rows:
        for turn in unresolved:
            if different_problem(turn.problem, row['path']):
                continue
            pair = (turn.head, row['path'])
            if (not turn.number or turn.number < row['pr']) and pair not in presence:
                requested[pair] = None
            if len(requested) >= limit:
                break
        if len(requested) >= limit:
            break
    if requested:
        try:
            presence.update(read(repo, list(requested)))
        except (OSError, ValueError, subprocess.SubprocessError):
            pass  # Unknown paths retain their place in the filing order.


def _refresh_sharded(repo, turns, rows, presence, read):
    """Keep filing-order keys logical; absence requires both physical answers.

    The allowance counts actual GitHub object lookups, not logical files. A
    partial response stays unknown unless at least one layout is present.
    Duplicate layouts also reserve the logical path until admission holds them.
    """
    import writer_layout

    unresolved = sorted({turn for turn in turns if not turn.path and turn.head})
    active_heads = {turn.head for turn in unresolved}
    active_paths = {row['path'] for row in rows}
    for pair in list(presence):
        if pair[0] not in active_heads or pair[1] not in active_paths:
            del presence[pair]
    limit = 8192 if read is local_files else MAX_LOOKUPS
    requested, physical = {}, {}
    full = False
    for row in rows:
        for turn in unresolved:
            pair = (turn.head, row['path'])
            if (different_problem(turn.problem, row['path']) or pair in presence
                    or turn.number and turn.number >= row['pr']):
                continue
            candidates = tuple((turn.head, path) for path in writer_layout.candidates(row['path']))
            if len(physical.keys() | set(candidates)) > limit:
                full = True
                break
            requested[pair] = candidates
            physical.update(dict.fromkeys(candidates))
        if full:
            break
    if requested:
        try:
            answers = read(repo, list(physical))
            for pair, candidates in requested.items():
                if any(answers.get(candidate) is True for candidate in candidates):
                    presence[pair] = True
                elif all(answers.get(candidate) is False for candidate in candidates):
                    presence[pair] = False
        except (OSError, ValueError, subprocess.SubprocessError):
            pass
