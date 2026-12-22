"""Opt-in, content-verified publisher inputs. No GitHub API fallback.

The mirror is a bundle distribution, never a Git remote. Publication refs live
under refs/oma-publisher/; bundle imports cannot rewind a successful local push.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory, NamedTemporaryFile
import time
from datetime import datetime
from urllib.parse import urljoin, urlparse
import urllib.request

OID = re.compile(r'[0-9a-f]{40}')
DIGEST = re.compile(r'[0-9a-f]{64}')
PREFIX = 'refs/oma-publisher/'
REFS = ('refs/heads/main', 'refs/heads/merger-writer-receipts', 'refs/heads/merger-writer-owner')
MAX_AGE = 6 * 3600


def enabled():
    return os.environ.get('OMA_PUBLISHER_MIRROR') == '1'


class Hold(RuntimeError):
    """Unavailable or untrusted input; leave every offer undecided."""


def git(repo, *args, data=None, timeout=180):
    # Errors deliberately carry no URL, credentials, remote stderr or command.
    result = subprocess.run(['git', '--no-lazy-fetch', '-C', str(repo), *map(str, args)],
                            input=data, capture_output=True, timeout=timeout)
    if result.returncode:
        raise Hold('local Git input unavailable')
    return result.stdout.decode().strip()


def stamp(value):
    try:
        result = float(value) if isinstance(value, (int, float)) else datetime.fromisoformat(
            value.replace('Z', '+00:00')).timestamp()
        if not math.isfinite(result):
            raise ValueError()
        return result
    except (TypeError, ValueError, AttributeError, OverflowError):
        raise Hold('invalid input timestamp') from None


def fresh(value, max_age):
    age = time.time() - stamp(value)
    if not -60 <= age <= max_age:
        raise Hold('stale or future input timestamp')


def source(value):
    if not value:
        raise Hold('input location is not configured')
    parsed = urlparse(value)
    if parsed.scheme == 'https' and parsed.hostname and not parsed.username and not parsed.password:
        return value
    if parsed.scheme == 'file' and parsed.netloc in ('', 'localhost'):
        return value
    if not parsed.scheme:
        return Path(value).resolve().as_uri()
    raise Hold('input location must be HTTPS or local')


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download(url, target, limit, digest=None):
    url = source(url)
    token = os.environ.get('OMA_MIRROR_TOKEN', '')
    # A token belongs only to the configured mirror's HTTPS authority.
    base = urlparse(os.environ.get('OMA_MIRROR_URL', ''))
    auth = token and urlparse(url).scheme == 'https' and urlparse(url).netloc == base.netloc
    request = urllib.request.Request(url, headers={'Authorization': f'Bearer {token}'} if auth else {})
    count, sha, started = 0, hashlib.sha256(), time.monotonic()
    try:
        with urllib.request.build_opener(NoRedirect).open(request, timeout=30) as response, open(target, 'wb') as out:
            read = getattr(response, 'read1', response.read)
            while True:
                chunk = read(1024 * 1024)
                if not chunk:
                    break
                count += len(chunk)
                if count > limit or time.monotonic() - started > 900:
                    raise Hold('input download exceeded its bound')
                sha.update(chunk)
                out.write(chunk)
            length = response.headers.get('Content-Length')
            if length is not None and int(length) != count:
                raise Hold('incomplete input download')
        if digest is not None and sha.hexdigest() != digest:
            raise Hold('input checksum mismatch')
    except Hold:
        raise
    except Exception:
        raise Hold('input download unavailable') from None


def read_json(url):
    # Use the configured publisher directory for all temporary state.
    with NamedTemporaryFile() as tmp:
        download(url, tmp.name, 32_000_000)
        try:
            result = json.loads(Path(tmp.name).read_bytes())
        except (ValueError, OSError):
            raise Hold('invalid input JSON') from None
    if not isinstance(result, dict):
        raise Hold('invalid input document')
    return result


class HeadIndex:
    def __init__(self, document):
        self.document = document
        self.check_fresh()
        if not OID.fullmatch(str(document.get('main_tip', ''))) or not isinstance(document.get('prs'), list):
            raise Hold('invalid head index')
        self.prs = {}
        for row in document['prs']:
            if (not isinstance(row, dict) or type(row.get('number')) is not int or row['number'] <= 0
                    or row['number'] in self.prs or not OID.fullmatch(str(row.get('head_sha', '')))
                    or not isinstance(row.get('base_ref'), str)
                    or type(row.get('files_count')) is not int or row['files_count'] < 0
                    or not isinstance(row.get('author'), str)):
                raise Hold('invalid head index row')
            stamp(row.get('updated_at'))
            self.prs[row['number']] = row

    @classmethod
    def load(cls):
        return cls(read_json(source(os.environ.get('OMA_HEAD_INDEX_URL', ''))))

    def check_fresh(self):
        try:
            age = int(os.environ.get('OMA_HEAD_INDEX_MAX_AGE', '900'))
            if not 1 <= age <= MAX_AGE:
                raise ValueError()
        except ValueError:
            raise Hold('invalid head index maximum age') from None
        fresh(self.document.get('generated_at'), age)

    def eligible(self, members, held):
        self.check_fresh()
        # The fixed wire shape has no draft bit. Require an explicit producer
        # contract that drafts are excluded, or positive per-row draft evidence.
        # A fresh SHA alone must never silently relax the existing draft guard.
        if os.environ.get('OMA_HEAD_INDEX_NON_DRAFT') != '1' and any(
                'isDraft' not in self.prs[m.pr] for m in members if m.pr in self.prs):
            raise Hold('head index has no non-draft eligibility contract')
        return [member for member in members if member.pr not in held
                and (row := self.prs.get(member.pr)) is not None
                and row['head_sha'] == member.head and row['base_ref'] == 'main'
                and row.get('state', 'OPEN') == 'OPEN' and row.get('isDraft', False) is False]


class Mirror:
    def __init__(self, repo):
        self.repo = Path(repo)
        self.manifest = None
        self.verified = {}

    def check_fresh(self):
        if self.manifest is None:
            raise Hold('mirror has not been read')
        fresh(self.manifest.get('fetched_at'), MAX_AGE)

    def refresh(self, origin=None):
        self.manifest = None  # A failed refresh cannot authorize preparation from an old snapshot.
        base_url = source(os.environ.get('OMA_MIRROR_URL', '')).rstrip('/') + '/'
        manifest = read_json(urljoin(base_url, 'manifest.json'))
        fresh(manifest.get('fetched_at'), MAX_AGE)
        base, chain = manifest.get('base'), manifest.get('chain')
        if not isinstance(base, dict) or not isinstance(chain, list) or len(chain) > 10000:
            raise Hold('invalid bundle manifest')
        tip = base.get('tip')
        if not OID.fullmatch(str(tip)):
            raise Hold('invalid mirror base tip')
        for entry in chain:
            if not isinstance(entry, dict) or entry.get('from') != tip or not OID.fullmatch(str(entry.get('to'))):
                raise Hold('discontinuous mirror chain')
            tip = entry['to']
        entries = [base, *chain]
        for entry in entries:
            if not DIGEST.fullmatch(str(entry.get('sha256'))) or not isinstance(entry.get('url'), str):
                raise Hold('invalid bundle descriptor')
            if urlparse(base_url).scheme == 'https' and urlparse(urljoin(base_url, entry['url'])).scheme != 'https':
                raise Hold('HTTPS bundle source cannot use local artifacts')
        self.repo.parent.mkdir(parents=True, exist_ok=True)
        cache = self.repo.parent / 'mirror-bundles'
        cache.mkdir(exist_ok=True)
        paths = []
        for entry in entries:
            path = cache / (entry['sha256'] + '.bundle')
            if not path.exists():
                with NamedTemporaryFile(dir=cache, delete=False) as tmp:
                    temporary = Path(tmp.name)
                try:
                    download(urljoin(base_url, entry['url']), temporary, 20_000_000_000, entry['sha256'])
                    os.replace(temporary, path)
                finally:
                    temporary.unlink(missing_ok=True)
            # Verify cached files too; no corrupt local cache can seed a repo.
            stat = path.stat()
            fingerprint = (stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
            if self.verified.get(path) != fingerprint:
                with path.open('rb') as handle:
                    digest = hashlib.file_digest(handle, 'sha256').hexdigest()
                if digest != entry['sha256']:
                    path.unlink(missing_ok=True)
                    raise Hold('cached bundle checksum mismatch')
                advertised = git(cache, 'bundle', 'list-heads', path).splitlines()
                advertised_tip = entry.get('to', entry.get('tip'))
                if not any(line.split()[0] == advertised_tip for line in advertised):
                    raise Hold('bundle does not advertise its manifest tip')
                self.verified[path] = fingerprint
            paths.append(path)
        if not (self.repo / '.git').exists():
            if origin is None:
                raise Hold('publication origin not configured')
            with TemporaryDirectory(dir=self.repo.parent) as tmp:
                stage = Path(tmp) / 'repo'
                git(self.repo.parent, 'clone', '--quiet', '--no-checkout', paths[0], stage, timeout=900)
                git(stage, 'remote', 'set-url', 'origin', origin)
                for entry, path in zip(entries, paths):
                    git(stage, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', path,
                        '+refs/heads/*:refs/oma-bundle/*', timeout=900)
                    (stage / '.git' / ('oma-bundle-' + entry['sha256'])).touch()
                git(stage, 'cat-file', '-e', tip + '^{commit}')
                git(stage, 'sparse-checkout', 'set', '--no-cone', '/*', '!/proofs/')
                git(stage, 'switch', '--quiet', '--detach', tip)
                os.replace(stage, self.repo)
        # Import into an isolated namespace, never overwrite our publication refs.
        for entry, path in zip(entries, paths):
            marker = self.repo / '.git' / ('oma-bundle-' + entry['sha256'])
            if not marker.exists():
                git(self.repo, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', path,
                    '+refs/heads/*:refs/oma-bundle/*', timeout=900)
                marker.touch()
        git(self.repo, 'cat-file', '-e', tip + '^{commit}')
        self.manifest = manifest

    def tips(self):
        values = dict.fromkeys(REFS)
        for line in git(self.repo, 'for-each-ref', '--format=%(objectname) %(refname)', PREFIX).splitlines():
            oid, ref = line.split()
            original = 'refs/heads/' + ref.removeprefix(PREFIX)
            if original in values:
                values[original] = oid
        return values

    def remember(self, tips):
        updates = ''.join((f'update {PREFIX}{ref.rsplit("/", 1)[1]} {oid}\n' if oid else
                           f'delete {PREFIX}{ref.rsplit("/", 1)[1]}\n') for ref, oid in tips.items())
        git(self.repo, 'update-ref', '--stdin', data=('start\n' + updates + 'prepare\ncommit\n').encode())

    def sync(self, expected, read_all=False):
        """One cheap main advertisement per turn. Full tips/delta only on mismatch or recovery."""
        refs = REFS if read_all else (REFS[0],)
        observed = dict.fromkeys(refs)
        for line in git(self.repo, 'ls-remote', '--refs', 'origin', *refs, timeout=25).splitlines():
            oid, ref = line.split('\t')
            if ref not in observed or observed[ref] or not OID.fullmatch(oid):
                raise Hold('invalid publication refs')
            observed[ref] = oid
        if not observed[REFS[0]]:
            raise Hold('main is missing')
        if not read_all and observed[REFS[0]] == expected.get(REFS[0]):
            return dict(expected)
        if not read_all:
            return self.sync(expected, read_all=True)
        missing = [oid for oid in observed.values() if oid and not present(self.repo, [oid])]
        if missing:
            # Full (non-shallow) fetch negotiates against the persistent repo.
            git(self.repo, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', 'origin', *missing, timeout=120)
        self.remember(observed)
        return observed


def present(repo, oids):
    if not oids:
        return True
    records = git(repo, 'cat-file', '--batch-check=%(objectname) %(objecttype)',
                  data=('\n'.join(oids) + '\n').encode()).splitlines()
    return len(records) == len(oids) and all(not r.endswith(' missing') for r in records)


def offer_pack(repo, lane, head, request_file):
    """Offer carries a digest of an immutable pack in a shared spool (or replicated R2 prefix)."""
    if not enabled() or lane not in ('batch', 'site'):
        return
    directory = os.environ.get('OMA_LANE_OBJECT_DIR')
    if not directory:
        raise Hold('lane object spool is not configured')
    request_file = Path(request_file)
    request = json.loads(request_file.read_text())
    objects = {f['blob'] for f in request['files']}
    if lane == 'batch':
        # All head history after checked_base, including trees; the base itself
        # comes from the mirror. Never manufacture a shallow parent for a push.
        objects.update(git(repo, 'rev-list', '--objects', '--no-object-names', head,
                           '^' + request['checked_base']).splitlines())
    if not objects or not all(OID.fullmatch(oid) for oid in objects):
        raise Hold('invalid offered objects')
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=directory, delete=False) as tmp:
        temporary = Path(tmp.name)
        try:
            result = subprocess.run(['git', '-C', str(repo), 'pack-objects', '--stdout'],
                                    input=('\n'.join(sorted(objects)) + '\n').encode(), stdout=tmp,
                                    stderr=subprocess.PIPE, timeout=300)
            if result.returncode:
                raise Hold('lane objects could not be packed')
            tmp.flush()
            with temporary.open('rb') as handle:
                digest = hashlib.file_digest(handle, 'sha256').hexdigest()
            os.replace(temporary, directory / (digest + '.pack'))
        finally:
            temporary.unlink(missing_ok=True)
    request['object_pack'] = digest
    temporary = request_file.with_suffix('.mirror.tmp')
    temporary.write_text(json.dumps(request) + '\n')
    os.replace(temporary, request_file)


def hydrate_packs(repo, rows):
    digests = {row.get('landing', {}).get('object_pack') for row in rows} - {None}
    for digest in sorted(digests):
        if not isinstance(digest, str) or not DIGEST.fullmatch(digest):
            raise Hold('invalid offered pack digest')
        marker = Path(repo) / '.git' / ('oma-pack-' + digest)
        if marker.exists():
            continue
        base = os.environ.get('OMA_LANE_OBJECT_URL') or os.environ.get('OMA_LANE_OBJECT_DIR', '')
        url = source(base).rstrip('/') + '/' + digest + '.pack'
        with NamedTemporaryFile(dir=Path(repo).parent) as tmp:
            download(url, tmp.name, 500_000_000, digest)
            with open(tmp.name, 'rb') as handle:
                result = subprocess.run(['git', '-C', str(repo), 'index-pack', '--stdin'],
                                        stdin=handle, capture_output=True, timeout=180)
            if result.returncode:
                raise Hold('offered pack could not be imported')
        marker.touch()


if __name__ == '__main__':
    try:
        offer_pack(*sys.argv[1:])
    except Exception:
        print('publisher mirror: object handoff unavailable', file=sys.stderr)
        sys.exit(1)
