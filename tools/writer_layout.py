"""Logical Lean names and Git storage paths for the publisher.

Receipts, queues and credit keep the flat logical name. Only proof storage
opts in, with OMA_PROOFS_SHARDED=1. The mapping itself is generic so other
kinds can be enabled separately later. No Git or filesystem access is hidden
here: callers supply their existing, bounded tree lookup.
"""
import hashlib
import os
import re


KINDS = frozenset(('proofs', 'statements', 'reductions'))
STEM = re.compile(r"[A-Za-z0-9_.'-]+")
SHARD = re.compile(r'[0-9a-f]{2}')


class LayoutConflict(ValueError):
    """An invalid storage path or two entries claiming the same logical name."""


def enabled():
    return os.environ.get('OMA_PROOFS_SHARDED') == '1'


def _parts(path):
    parts = path.split('/')
    if parts[0] not in KINDS or not path.endswith('.lean'):
        return None
    stem = parts[-1][:-5]
    if len(parts) not in (2, 3) or not STEM.fullmatch(stem):
        raise LayoutConflict('invalid Lean storage path')
    shard = hashlib.sha256(stem.encode('ascii')).hexdigest()[:2]
    if len(parts) == 3 and (not SHARD.fullmatch(parts[1]) or parts[1] != shard):
        raise LayoutConflict('invalid Lean storage shard')
    return parts[0], stem, shard


def logical_path(path):
    """Return the flat name; validate an explicit shard against the full stem."""
    parsed = _parts(path)
    return f'{parsed[0]}/{parsed[1]}.lean' if parsed else path


def storage_path(path):
    """Return the canonical sharded name for any kind, leaving metadata alone."""
    parsed = _parts(path)
    return f'{parsed[0]}/{parsed[2]}/{parsed[1]}.lean' if parsed else path


def candidates(path):
    """Preferred storage then legacy storage, only for enabled proof reads."""
    if not enabled() or not path.startswith('proofs/') or not path.endswith('.lean'):
        return (path,)
    return storage_path(path), logical_path(path)


def resolve(path, read):
    """Return (storage path, entry), holding even identical duplicate entries.

    Probe both locations, including nonregular entries. A failed read must
    propagate; it is never evidence that the other layout is absent.
    """
    choices = candidates(path)
    values = [read(choice) for choice in choices]
    found = [(choice, value) for choice, value in zip(choices, values) if value]
    if len(found) > 1:
        raise LayoutConflict(f'conflicting Lean layouts: {logical_path(path)}')
    return found[0] if found else (choices[0], values[0])


def write_path(path, read):
    """New proofs use shards; pre-move flat replacements stay in place."""
    if len(candidates(path)) == 1:
        return path
    return resolve(path, read)[0]
