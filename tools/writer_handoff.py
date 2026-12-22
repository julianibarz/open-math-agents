"""Bounded, local-only lane object handoff for the opt-in publisher mirror.

The producer and reader use the same pack admission rules. Capacity exhaustion
holds new work; cleanup never guesses whether an offered digest is still live.
"""
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import signal
import shutil
import struct
import subprocess
from tempfile import NamedTemporaryFile, TemporaryDirectory
import time

from writer_mirror import Hold, download, enabled, source

OID = re.compile(r'[0-9a-f]{40}')
DIGEST = re.compile(r'[0-9a-f]{64}')
MAX_PACK_BYTES = 500_000_000
MAX_PACK_OBJECTS = 100_000
MAX_EXPANDED_BYTES = 2_000_000_000
MAX_SPOOL_BYTES = 4_000_000_000
MAX_SPOOL_FILES = 4096
MAX_REPO_BYTES = 40_000_000_000
MAX_REPO_FILES = 200_000
MAX_REPO_PACKS = 2048
SPOOL_GRACE = 3600


@contextmanager
def locked(path):
    with open(path, 'a+b') as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def _command(repo, *args):
    return ['git', '--no-lazy-fetch', '-c', 'core.bigFileThreshold=16m', '-C', str(repo), *map(str, args)]


def _stream(repo, args, consume, *, stdin=None, timeout=180):
    """Drain bounded chunks without retaining stdout/stderr or remote diagnostics."""
    env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    process = subprocess.Popen(_command(repo, *args), stdin=stdin or subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                               env=env, start_new_session=True)
    deadline = time.monotonic() + timeout
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise Hold('lane object operation timed out')
                if not selector.select(min(remaining, 1)):
                    continue
                chunk = os.read(process.stdout.fileno(), 65536)
                if not chunk:
                    break
                consume(chunk)
        if process.wait(timeout=max(.01, deadline - time.monotonic())):
            raise Hold('lane objects are not locally available')
    except BaseException:
        if process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except PermissionError:
                process.kill()
        process.wait()
        raise
    finally:
        process.stdout.close()


def _lines(repo, args, consume, *, stdin=None):
    remainder = b''

    def chunk(data):
        nonlocal remainder
        lines = (remainder + data).split(b'\n')
        remainder = lines.pop()
        for line in lines:
            if len(line) > 4096:
                raise Hold('invalid lane object record')
            consume(line.decode('ascii'))
        if len(remainder) > 4096:
            raise Hold('invalid lane object record')

    _stream(repo, args, chunk, stdin=stdin)
    if remainder:
        consume(remainder.decode('ascii'))


def _inventory(directory, *, recursive=False, file_limit=MAX_REPO_FILES):
    total = count = packs = 0
    if not directory.exists():
        return total, count, packs
    pending, directories = [directory], 1
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in entries:
                if entry.is_symlink():
                    raise Hold('unsafe object storage entry')
                if entry.is_dir(follow_symlinks=False):
                    if recursive:
                        pending.append(Path(entry.path))
                        directories += 1
                        if directories > 512:
                            raise Hold('object storage directory capacity reached')
                    continue
                if not entry.is_file(follow_symlinks=False):
                    continue
                total += entry.stat(follow_symlinks=False).st_size
                count += 1
                packs += entry.name.endswith('.pack')
                if count > file_limit:
                    raise Hold('object storage file capacity reached')
    return total, count, packs


def _clean_orphans(directory):
    # Only our private temporary names; caller holds the directory handoff lock.
    for path in Path(directory).glob('oma-handoff-*-tmp*'):
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path)
        else:
            path.unlink()


def check_repo_capacity(repo, extra_bytes=0, extra_files=0, extra_packs=0):
    """No deletion of reachable, pending, or recovery objects on capacity pressure."""
    total, count, packs = _inventory(Path(repo) / '.git' / 'objects', recursive=True)
    if (total + extra_bytes > MAX_REPO_BYTES or count + extra_files > MAX_REPO_FILES
            or packs + extra_packs > MAX_REPO_PACKS):
        raise Hold('publisher object storage capacity reached')


def validate_pack(repo, path):
    """Identical structural, compressed, expanded and object-count limits at both ends."""
    path = Path(path)
    size = path.stat().st_size
    with path.open('rb') as handle:
        header = handle.read(12)
    if len(header) != 12:
        raise Hold('invalid offered pack header')
    magic, version, count = struct.unpack('>4sII', header)
    if (magic != b'PACK' or version not in (2, 3) or not 0 < count <= MAX_PACK_OBJECTS
            or not 32 <= size <= MAX_PACK_BYTES):
        raise Hold('offered pack exceeds admission bounds')
    with TemporaryDirectory(dir=path.parent, prefix='oma-handoff-verify-tmp') as directory:
        index = Path(directory) / 'pack.idx'
        result = bytearray()

        def output(chunk):
            result.extend(chunk)
            if len(result) > 128:
                raise Hold('invalid pack index response')

        _stream(repo, ['index-pack', '-o', index, path], output)
        pack_id = result.decode('ascii').strip()
        if not OID.fullmatch(pack_id):
            raise Hold('invalid pack index response')
        # verify-pack expects matching filenames. Hardlinks avoid a second large copy.
        os.link(path, Path(directory) / 'pack.pack')
        expanded = seen = 0

        def record(line):
            nonlocal expanded, seen
            fields = line.split()
            if fields and OID.fullmatch(fields[0]):
                if len(fields) < 5 or fields[1] not in ('commit', 'tree', 'blob', 'tag'):
                    raise Hold('invalid offered pack object')
                seen += 1
                expanded += int(fields[2])
                if seen > MAX_PACK_OBJECTS or expanded > MAX_EXPANDED_BYTES:
                    raise Hold('offered pack exceeds expanded bounds')

        _lines(repo, ['verify-pack', '-v', index], record)
        if seen != count:
            raise Hold('invalid offered pack object count')
    return pack_id, count


def offer_pack(repo, lane, head, request_file):
    if not enabled() or lane not in ('batch', 'site'):
        return
    directory = os.environ.get('OMA_LANE_OBJECT_DIR')
    if not directory:
        raise Hold('lane object spool is not configured')
    request_file = Path(request_file)
    if request_file.stat().st_size > 4_000_000:
        raise Hold('offered request exceeds its bound')
    request = json.loads(request_file.read_text())
    objects = set()

    def add(oid):
        if not isinstance(oid, str) or not OID.fullmatch(oid):
            raise Hold('invalid offered object')
        objects.add(oid)
        if len(objects) > MAX_PACK_OBJECTS:
            raise Hold('offered object count exceeds its bound')

    for row in request['files']:
        add(row['blob'])
    if lane == 'batch':
        if not OID.fullmatch(str(head)) or not OID.fullmatch(str(request.get('checked_base', ''))):
            raise Hold('invalid offered batch history')
        _lines(repo, ['rev-list', '--objects', '--no-object-names', head, '^' + request['checked_base']], add)
    if not objects:
        raise Hold('offered objects are empty')
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    with locked(directory / '.handoff.lock'):
        # Orphans are never admitted: the lock spans generation through request update.
        _clean_orphans(directory)
        total, count, _ = _inventory(directory, file_limit=MAX_SPOOL_FILES)
        if count + 4 > MAX_SPOOL_FILES or total >= MAX_SPOOL_BYTES:
            raise Hold('lane spool capacity reached')
        with NamedTemporaryFile(dir=directory, prefix='oma-handoff-pack-tmp', suffix='.tmp') as packed, \
                NamedTemporaryFile(dir=directory, prefix='oma-handoff-oids-tmp') as oids:
            oids.write(('\n'.join(sorted(objects)) + '\n').encode())
            oids.flush()
            oids.seek(0)
            seen = 0

            def present(line):
                nonlocal seen
                seen += 1
                if line.endswith(' missing') or seen > len(objects):
                    raise Hold('offered object is not locally available')

            _lines(repo, ['cat-file', '--batch-check=%(objectname) %(objecttype)'], present, stdin=oids)
            if seen != len(objects):
                raise Hold('offered object is not locally available')
            oids.seek(0)
            size = 0
            limit = min(MAX_PACK_BYTES, MAX_SPOOL_BYTES - total - len(objects) * 73 - 4096)

            def save(chunk):
                nonlocal size
                size += len(chunk)
                if size > limit:
                    raise Hold('offered pack exceeds admission bounds')
                packed.write(chunk)

            _stream(repo, ['pack-objects', '--stdout', '--threads=1', '--window-memory=32m'],
                    save, stdin=oids, timeout=300)
            packed.flush()
            validate_pack(repo, packed.name)
            with open(packed.name, 'rb') as handle:
                digest = hashlib.file_digest(handle, 'sha256').hexdigest()
            target = directory / (digest + '.pack')
            if not target.exists():
                os.link(packed.name, target)
            else:
                # A previously uploaded but corrupted digest is never re-offered.
                with target.open('rb') as handle:
                    if hashlib.file_digest(handle, 'sha256').hexdigest() != digest:
                        raise Hold('existing offered pack checksum mismatch')
            os.utime(target, None)
            request['object_pack'] = digest
            with NamedTemporaryFile(dir=request_file.parent, mode='w', delete=False) as temporary:
                temporary_path = Path(temporary.name)
                try:
                    temporary.write(json.dumps(request) + '\n')
                    temporary.flush()
                    os.fsync(temporary.fileno())
                    os.replace(temporary_path, request_file)
                finally:
                    temporary_path.unlink(missing_ok=True)


def hydrate_packs(repo, rows):
    if not enabled():
        return
    digests = {row.get('landing', {}).get('object_pack') for row in rows} - {None}
    if any(not isinstance(value, str) or not DIGEST.fullmatch(value) for value in digests):
        raise Hold('invalid offered pack digest')
    gitdir = Path(repo) / '.git'
    with locked(gitdir / 'oma-handoff.lock'):
        _clean_orphans(gitdir)
        for digest in sorted(digests):
            marker = gitdir / ('oma-pack-' + digest)
            if marker.exists():
                with marker.open() as handle:
                    pack_id = handle.read(128).strip()
                if (OID.fullmatch(pack_id) and (gitdir / 'objects/pack' / ('pack-' + pack_id + '.pack')).is_file()
                        and (gitdir / 'objects/pack' / ('pack-' + pack_id + '.idx')).is_file()):
                    continue
            base = os.environ.get('OMA_LANE_OBJECT_URL') or os.environ.get('OMA_LANE_OBJECT_DIR', '')
            url = source(base).rstrip('/') + '/' + digest + '.pack'
            # Reserve a bounded download/index workspace before reading the pack.
            check_repo_capacity(repo, MAX_PACK_BYTES + MAX_PACK_OBJECTS * 32 + 4096, 2, 1)
            with NamedTemporaryFile(dir=gitdir, prefix='oma-handoff-download-tmp') as temporary:
                download(url, temporary.name, MAX_PACK_BYTES, digest, seconds=30)
                pack_id, count = validate_pack(repo, temporary.name)
                target = gitdir / 'objects/pack' / ('pack-' + pack_id + '.pack')
                if not target.exists():
                    check_repo_capacity(repo, Path(temporary.name).stat().st_size + 4096 + count * 32, 2, 1)
                    with open(temporary.name, 'rb') as handle:
                        _stream(repo, ['index-pack', '--stdin'], lambda chunk: None, stdin=handle)
            marker.write_text(pack_id + '\n')


def prune_spool(protected_digests, *, complete=False, now=None):
    """Retire only using a complete authoritative set of all pending offers.

    The grace covers producers between writing a pack and admitting their offer.
    Callers must not use a frontier, lane subset, or failed database read here.
    """
    if not enabled() or not complete:
        return 0
    protected = set(protected_digests)
    if any(not isinstance(value, str) or not DIGEST.fullmatch(value) for value in protected):
        raise Hold('invalid protected pack set')
    directory = os.environ.get('OMA_LANE_OBJECT_DIR')
    if not directory or not Path(directory).is_dir():
        return 0
    removed = 0
    now = time.time() if now is None else now
    with locked(Path(directory) / '.handoff.lock'):
        for path in Path(directory).glob('*.pack'):
            if (DIGEST.fullmatch(path.stem) and path.stem not in protected
                    and now - path.stat().st_mtime > SPOOL_GRACE):
                path.unlink()
                removed += 1
    return removed
