#!/usr/bin/env python3
"""Persistent heads.json producer; Python standard library only, no Git reads.

Run: HEADS_REPO=owner/repo python3 tools/heads_index.py once
     python3 tools/heads_index.py run
     python3 tools/heads_index.py check /path/to/heads.json

HEADS_STATE=/var/lib/oma-heads/state.sqlite3, HEADS_OUT=/var/lib/oma-heads-public
(output directory), HEADS_TOKEN_FILE=/etc/lts/github-rest.token,
HEADS_INTERVAL=240, HEADS_REST_MAX_PER_HOUR=800 (hard ceiling 1000),
HEADS_REST_REMAINING_FLOOR=500, HEADS_GRAPHQL_MAX_PER_HOUR=5000,
HEADS_INDEX_LAG=60 (seconds; watermark overlap is at least lag + margin),
GITHUB_API_URL=https://api.github.com. The single-line token file is reread
every cycle and once on a 401; credentials stay in memory, never in children.

GraphQL full reconciles use OPEN, stable CREATED_AT cursors and inline heads.
REST state=all updated-desc pages catch up incrementally. Durable rolling-hour
budgets account for every request, including the single 401 retry. Server
reset/backoff deadlines survive restarts. A failed cycle holds its watermark.
"""

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import fcntl
import json
import math
import os
from pathlib import Path
import re
import signal
import sqlite3
import sys
import tempfile
import threading
import time
from urllib.parse import parse_qs, urlencode, urljoin, urlparse
import urllib.error
import urllib.request

try:
    from .writer_mirror import HeadIndex, Hold, NoRedirect, read_json
except ImportError:
    from writer_mirror import HeadIndex, Hold, NoRedirect, read_json

OVERLAP = 120
FULL_INTERVAL = 86400
FULL_RETRY_INTERVAL = 3600
FULL_MAX_AGE = 6 * 3600
BOOT_RESUME_MAX_AGE = 30 * 60
MAX_TAIL_PASSES = 3
FULL_CHUNK_PAGES = 100
MAX_CLOCK_SKEW = 60
TIMESTAMP_MARGIN = 2  # Date and updated_at have one-second granularity.
MAX_BYTES = 32_000_000  # Match writer_mirror.download, not 32 MiB.
OID = re.compile(r'[0-9a-f]{40}\Z')
ROW_FIELDS = ('number', 'state', 'head_sha', 'base_ref', 'author', 'updated_at')


class Gap(RuntimeError):
    """A fixed, credential-free diagnostic. Never include API bodies or URLs."""


def iso(value):
    return datetime.fromtimestamp(value, timezone.utc).isoformat(
        timespec='microseconds').replace('+00:00', 'Z')


def timestamp(value):
    if not isinstance(value, str):
        raise ValueError('timestamp must be a string')
    parsed = datetime.fromisoformat(value.replace('Z', '+00:00'))
    if parsed.tzinfo is None:
        raise ValueError('timestamp must have a timezone')
    return parsed.timestamp()


@dataclass
class Config:
    repo: str
    state: Path
    out: Path
    api: str = 'https://api.github.com'
    interval: int = 240
    rest_max: int = 800
    graphql_max: int = 5000
    token_file: Path = Path('/etc/lts/github-rest.token')
    rest_floor: int = 500
    index_lag: float = 60.0

    def __post_init__(self):
        self.state, self.out = Path(self.state), Path(self.out)
        self.token_file = Path(self.token_file)
        self.api = self.api.rstrip('/')
        parsed = urlparse(self.api)
        if (not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', self.repo)
                or self.interval <= 0 or min(self.rest_max, self.graphql_max) < 0
                or self.rest_max > 1000 or self.rest_floor < 500
                or not math.isfinite(self.index_lag) or self.index_lag < 0
                or parsed.username or parsed.password or parsed.query or parsed.fragment
                or not parsed.hostname
                or (parsed.scheme != 'https' and not (
                    parsed.scheme == 'http' and parsed.hostname in ('127.0.0.1', 'localhost', '::1')))
                or self.state.resolve().is_relative_to(self.out.resolve())
                or self.token_file.resolve().is_relative_to(self.out.resolve())):
            raise ValueError('invalid heads configuration')

    @property
    def output_file(self):
        return self.out / 'heads.json'

    @property
    def overlap(self):
        return max(OVERLAP, self.index_lag + TIMESTAMP_MARGIN)

    @classmethod
    def from_env(cls):
        return cls(os.environ.get('HEADS_REPO', ''),
                   Path(os.environ.get('HEADS_STATE', '/var/lib/oma-heads/state.sqlite3')),
                   Path(os.environ.get('HEADS_OUT', '/var/lib/oma-heads-public')),
                   os.environ.get('GITHUB_API_URL', 'https://api.github.com'),
                   int(os.environ.get('HEADS_INTERVAL', '240')),
                   int(os.environ.get('HEADS_REST_MAX_PER_HOUR', '800')),
                   int(os.environ.get('HEADS_GRAPHQL_MAX_PER_HOUR', '5000')),
                   Path(os.environ.get('HEADS_TOKEN_FILE', '/etc/lts/github-rest.token')),
                   int(os.environ.get('HEADS_REST_REMAINING_FLOOR', '500')),
                   float(os.environ.get('HEADS_INDEX_LAG', '60')))


@contextmanager
def locked(path):
    path = Path(str(path) + '.lock')
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('a') as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Gap('heads producer already running') from None
        # Stable inode: never unlink this lock file.
        yield


class State:
    def __init__(self, config, clock=time.time, monotonic=time.monotonic):
        self.config, self.clock, self.monotonic = config, clock, monotonic
        config.state.parent.mkdir(parents=True, exist_ok=True)
        damaged = False
        try:
            self.db = sqlite3.connect(config.state)
            if self.db.execute('PRAGMA quick_check').fetchone()[0] != 'ok':
                raise sqlite3.DatabaseError('damaged state')
            self.schema()
            self.migrate()
            self.migrate_backoff()
            self.meta = self.load_meta()
            # Read JSON now, so logically damaged state also restarts from BOOT.
            self.rows('active')
            self.rows('shadow')
        except (sqlite3.DatabaseError, ValueError, TypeError, KeyError):
            if hasattr(self, 'db'):
                self.db.close()
            suffix = '.damaged.' + str(time.time_ns())
            for ext in ('', '-wal', '-shm', '-journal'):
                path = Path(str(config.state) + ext)
                if path.exists():
                    path.rename(str(path) + suffix)
            damaged = True
            self.db = sqlite3.connect(config.state)
            self.schema()
            self.migrate()
            self.migrate_backoff()
            self.meta = self.load_meta()
        identity = [config.repo, config.api]
        if self.meta.get('identity', identity) != identity:
            self.db.close()
            raise Gap('state belongs to a different repository or API')
        self.meta['identity'] = identity
        if damaged:
            # Lost budget records must not create another hourly allowance.
            for kind in ('rest', 'graphql'):
                self.defer(kind, 3600)
        self.save()

    def schema(self):
        self.db.executescript('''
            PRAGMA synchronous=FULL;
            CREATE TABLE IF NOT EXISTS meta (id INTEGER PRIMARY KEY, data TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS active (number INTEGER PRIMARY KEY, data TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS shadow (number INTEGER PRIMARY KEY, data TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS budget (
                id INTEGER PRIMARY KEY, kind TEXT NOT NULL, at REAL NOT NULL, cost INTEGER NOT NULL);
            CREATE INDEX IF NOT EXISTS budget_window ON budget(kind, at);
            CREATE TABLE IF NOT EXISTS backoff (kind TEXT PRIMARY KEY, until REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS budget_clock (
                id INTEGER PRIMARY KEY CHECK(id=1), at REAL NOT NULL, tick REAL NOT NULL);
        ''')

    def migrate(self):
        # v1 stored extra row fields and REST reconcile checkpoints. Retain the
        # durable budgets while dropping that obsolete state on upgrade.
        if self.db.execute('PRAGMA user_version').fetchone()[0] >= 2:
            return
        with self.db:
            self.db.execute('DROP TABLE IF EXISTS hydration')
            for table in ('active', 'shadow'):
                for number, data in self.db.execute('SELECT number,data FROM ' + table).fetchall():
                    row = json.loads(data)
                    if not isinstance(row, dict):
                        raise ValueError('damaged row')
                    if row.get('state') == 'unread':
                        row['state'] = 'ok'
                    row = {key: row[key] for key in ROW_FIELDS}
                    self.db.execute('UPDATE ' + table + ' SET data=? WHERE number=?',
                                    (json.dumps(row), number))
            record = self.db.execute('SELECT data FROM meta WHERE id=1').fetchone()
            if record:
                meta = json.loads(record[0])
                if not isinstance(meta, dict):
                    raise ValueError('damaged metadata')
                full = meta.get('full')
                if isinstance(full, dict) and full.get('mode') == 'rest':
                    meta['full'] = None
                    meta['last_full'] = 0.0
                    # Discarding an invalid checkpoint permits a replacement.
                    meta['full_not_before'] = 0.0
                    self.db.execute('DELETE FROM shadow')
                elif isinstance(full, dict):
                    full.pop('mode', None)
                    full.pop('page', None)
                self.db.execute('UPDATE meta SET data=? WHERE id=1', (json.dumps(meta),))
            self.db.execute('PRAGMA user_version=2')

    def load_meta(self):
        row = self.db.execute('SELECT data FROM meta WHERE id=1').fetchone()
        if not row:
            return dict(baseline=False, published=False, watermark=0.0, last_full=0.0, degraded=0,
                        full=None, full_not_before=0.0, main_tip=None, started=None, observed=None)
        data = json.loads(row[0])
        if isinstance(data, dict):
            # Legacy state records completed scans, not successful publication.
            # Conservatively reconcile once rather than infer a published file.
            data.setdefault('published', False)
            data.setdefault('full_not_before', 0.0)
        if (not isinstance(data, dict) or type(data['baseline']) is not bool
                or type(data['published']) is not bool
                or type(data['degraded']) is not int or data['degraded'] < 0
                or not all(isinstance(data[k], (int, float)) and math.isfinite(data[k])
                           for k in ('watermark', 'last_full', 'full_not_before'))
                or not all(data[k] is None or (isinstance(data[k], (int, float))
                           and math.isfinite(data[k])) for k in ('started', 'observed'))
                or (data['main_tip'] is not None and not OID.fullmatch(str(data['main_tip'])))
                or (data['full'] is not None and not isinstance(data['full'], dict))):
            raise ValueError('damaged metadata')
        if data['baseline'] and (data['main_tip'] is None or data['started'] is None
                                 or data['observed'] is None):
            raise ValueError('damaged baseline')
        if data['started'] is not None and (data['observed'] is None
                or not data['watermark'] <= data['started'] <= data['observed']):
            raise ValueError('damaged observation times')
        full = data['full']
        if full is not None and (
                type(full['done']) is not bool
                or not isinstance(full['started'], (int, float)) or not math.isfinite(full['started'])
                or (full.get('cutoff') is not None and (
                    not isinstance(full['cutoff'], (int, float)) or not math.isfinite(full['cutoff'])))
                or (full['cursor'] is not None and not isinstance(full['cursor'], str))):
            raise ValueError('damaged reconcile checkpoint')
        return data

    def logical_now(self):
        """Advance the shared budget/backoff clock inside the caller's transaction."""
        tick = self.monotonic()
        anchor = self.db.execute('SELECT at,tick FROM budget_clock WHERE id=1').fetchone()
        if anchor is None:
            # Old receipts get at least another monotonic hour on upgrade.
            elapsed = 0.0
            self.db.execute('UPDATE budget SET at=?', (elapsed,))
        else:
            # Reboots may delay expiry; wall-clock corrections cannot hasten it.
            elapsed = anchor[0] + max(0, tick - anchor[1])
        self.db.execute('INSERT OR REPLACE INTO budget_clock VALUES (1,?,?)', (elapsed, tick))
        return elapsed

    def migrate_backoff(self):
        if self.db.execute('PRAGMA user_version').fetchone()[0] >= 3:
            return
        with self.db:
            old = self.db.execute('SELECT kind,until FROM backoff').fetchall()
            if old:
                elapsed = self.logical_now()
                # Legacy wall deadlines have no trusted elapsed-time anchor.
                # Quarantine for at least an hour, preserving longer waits.
                self.db.executemany('UPDATE backoff SET until=? WHERE kind=?',
                                    ((elapsed + max(3600, until - self.clock()), kind)
                                     for kind, until in old))
            self.db.execute('PRAGMA user_version=3')

    def rows(self, table):
        assert table in ('active', 'shadow')
        rows = {}
        for number, data in self.db.execute('SELECT number, data FROM ' + table):
            row = json.loads(data)
            if (not isinstance(row, dict) or type(row.get('number')) is not int
                    or row['number'] != number or number <= 0
                    or set(row) != set(ROW_FIELDS) or row.get('state') != 'ok'
                    or not isinstance(row.get('head_sha'), str) or not OID.fullmatch(row['head_sha'])
                    or not isinstance(row.get('base_ref'), str) or not row['base_ref']
                    or not isinstance(row.get('author'), str)):
                raise ValueError('damaged row')
            timestamp(row['updated_at'])
            rows[number] = row
        return rows

    def save(self, rows=None, table='active'):
        assert table in ('active', 'shadow')
        with self.db:
            if rows is not None:
                self.db.execute('DELETE FROM ' + table)
                self.db.executemany('INSERT INTO ' + table + ' VALUES (?, ?)',
                                    ((n, json.dumps(row)) for n, row in rows.items()))
            self.db.execute('INSERT OR REPLACE INTO meta VALUES (1, ?)',
                            (json.dumps(self.meta),))

    def save_page(self, rows, numbers):
        # Write only this page's changes, not the growing 55k-row shadow on
        # every page. Cursor advancement and these rows commit together.
        with self.db:
            self.db.executemany('DELETE FROM shadow WHERE number=?', ((n,) for n in numbers))
            self.db.executemany('INSERT INTO shadow VALUES (?,?)',
                                ((n, json.dumps(rows[n])) for n in numbers if n in rows))
            self.db.execute('INSERT OR REPLACE INTO meta VALUES (1, ?)', (json.dumps(self.meta),))

    def begin_full(self, started, cutoff):
        # Count starts, not completions. Persist on the same monotonic clock
        # as request budgets; failures/restarts cannot renew this allowance.
        # A valid checkpoint resumes without passing through this gate.
        with self.db:
            elapsed = self.logical_now()
        if elapsed < self.meta['full_not_before']:
            return False
        self.meta['full_not_before'] = elapsed + FULL_RETRY_INTERVAL
        self.meta['full'] = dict(started=started, cutoff=cutoff, clock='server-monotonic',
                                 cursor=None, done=False)
        self.save({}, 'shadow')
        return True

    def acquire(self, kind):
        cap = min(1000, self.config.rest_max) if kind == 'rest' else self.config.graphql_max
        failure = None
        with self.db:
            elapsed = self.logical_now()
            self.db.execute('DELETE FROM budget WHERE at <= ?', (elapsed - 3600,))
            blocked = self.db.execute('SELECT until FROM backoff WHERE kind=?', (kind,)).fetchone()
            used = self.db.execute('SELECT coalesce(sum(cost),0) FROM budget WHERE kind=?',
                                   (kind,)).fetchone()[0]
            if blocked and blocked[0] > elapsed:
                failure = 'API backoff active'
            elif used >= cap:
                failure = 'hourly API budget exhausted'
            else:
                receipt = self.db.execute('INSERT INTO budget(kind,at,cost) VALUES (?,?,1)',
                                          (kind, elapsed)).lastrowid
        # Clock progress must commit even when the allowance is exhausted.
        if failure:
            raise Gap(failure)
        return receipt

    def cost(self, receipt, cost):
        with self.db:
            self.db.execute('UPDATE budget SET cost=max(cost,?) WHERE id=?', (cost, receipt))

    def defer(self, kind, seconds):
        with self.db:
            until = self.logical_now() + max(0, seconds)
            self.db.execute('''INSERT INTO backoff VALUES (?,?)
                ON CONFLICT(kind) DO UPDATE SET until=max(until,excluded.until)''', (kind, until))

    def backoff_remaining(self, kind=None):
        with self.db:
            elapsed = self.logical_now()
            until = self.db.execute('SELECT max(until) FROM backoff WHERE ? IS NULL OR kind=?',
                                    (kind, kind)).fetchone()[0]
        return max(0, (until or 0) - elapsed)

    def close(self):
        self.db.close()


@dataclass
class Response:
    status: int
    headers: dict
    body: bytes


class HTTPTransport:
    def __init__(self):
        # Do not route local mock requests (or credentials) through proxy env vars.
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect)

    def __call__(self, method, url, headers, body):
        req = urllib.request.Request(url, data=body, headers=headers, method=method)
        try:
            response = self.opener.open(req, timeout=30)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            data = response.read(MAX_BYTES + 1)
            if len(data) > MAX_BYTES:
                raise Gap('API response too large')
            return Response(response.code, dict(response.headers), data)


class Auth:
    """Single-line file credentials, kept only for the current cycle."""
    def __init__(self, path):
        self.path = Path(path)
        self.token = None
        self.retried = False

    def refresh(self):
        self.token = None  # A failed read must not reuse an expired token.
        try:
            with self.path.open('r', encoding='ascii') as handle:
                raw = handle.read(4098)
            match = re.fullmatch(r'([A-Za-z0-9_.-]{1,4096})\r?\n?', raw)
            if match:
                self.token = match[1]
        except (OSError, UnicodeError):
            pass
        if self.token is None:
            raise Gap('GitHub token file unavailable or invalid')
        return self.token

    def begin_cycle(self):
        self.retried = False
        self.refresh()

    def get(self):
        return self.token if self.token is not None else self.refresh()

    def retry_unauthorized(self):
        if self.retried:
            self.token = None
            return False
        self.retried = True
        self.refresh()
        return True


class API:
    def __init__(self, config, state, transport=None, auth=None, clock=time.time,
                 monotonic=time.monotonic):
        self.config, self.state, self.clock, self.monotonic = config, state, clock, monotonic
        self.transport, self.auth = transport or HTTPTransport(), auth or Auth(config.token_file)
        self.repo_path = '/repos/' + config.repo
        # Process-local only: a restart must obtain a new Date/monotonic pair.
        self.anchor = None
        self.anchor_rtt = 0.0
        self.deadline = None

    def server_now(self, tick=None):
        if self.anchor is None:
            raise Gap('API clock has not been measured')
        tick = self.monotonic() if tick is None else tick
        server_time, received = self.anchor
        if not math.isfinite(tick) or tick < received:
            raise Gap('API monotonic clock moved backwards')
        return server_time + (tick - received)

    def cutoff(self):
        # Capture a value, not a reference to the refreshable anchor. Later
        # responses can never move an already-taken pass boundary forward.
        return self.server_now() - (TIMESTAMP_MARGIN + self.anchor_rtt)

    def request(self, method, path, payload=None, kind='rest'):
        # Link URLs are validated and reduced to a page number, never followed.
        # Both attempts consume the same durable budget. Only one 401 retry is
        # allowed per cycle, even if several endpoints reject the credential.
        while True:
            if self.deadline is not None and self.monotonic() >= self.deadline:
                raise Gap('reconcile chunk time exhausted')
            credential = self.auth.get()
            receipt = self.state.acquire(kind)
            transport_failed = False
            sent = self.monotonic()
            try:
                response = self.transport(method, self.config.api + path,
                                          {'Authorization': 'Bearer ' + credential,
                                           'Accept': 'application/vnd.github+json',
                                           'Content-Type': 'application/json',
                                           'X-GitHub-Api-Version': '2022-11-28',
                                           'User-Agent': 'oma-heads-index'},
                                          None if payload is None else json.dumps(payload).encode())
                received = self.monotonic()
            except Exception:
                # Transport exceptions can echo request headers. Never expose
                # their messages, URLs, response bodies, or exception chains.
                transport_failed = True
            if transport_failed:
                self.state.defer(kind, 30)
                # Raise outside the handler so even __context__ is credential-free.
                raise Gap('API transport unavailable')
            # A 401 reports the unauthenticated IP bucket, not this token's
            # reserve. Never turn its headers into an authenticated backoff.
            if response.status == 401:
                if self.auth.retry_unauthorized():
                    continue
                raise Gap('API request failed')
            headers = {k.lower(): v for k, v in response.headers.items()}
            now = self.clock()
            rtt = received - sent
            timing_error = None
            try:
                server_time = parsedate_to_datetime(headers['date']).timestamp()
                if not math.isfinite(server_time):
                    raise ValueError()
                if abs(server_time - now) > MAX_CLOCK_SKEW:
                    timing_error = 'API clock skew exceeds 60 seconds'
                elif not math.isfinite(rtt) or rtt < 0:
                    timing_error = 'API monotonic clock moved backwards'
                elif self.anchor is not None:
                    try:
                        predicted = self.server_now(received)
                        if abs(server_time - predicted) > self.anchor_rtt + rtt + TIMESTAMP_MARGIN:
                            timing_error = 'API clock anomaly'
                    except Gap as error:
                        timing_error = str(error)
            except (ValueError, TypeError, KeyError, AttributeError, OverflowError):
                server_time = None
                timing_error = 'invalid API timing headers'
            retry = headers.get('retry-after')
            delay = 60 if response.status in (403, 429) else 0
            reserve_reached = False
            invalid_timing = False
            if retry is not None:
                try:
                    retry = retry.strip()
                    value = (int(retry) if retry.isdigit()
                             else parsedate_to_datetime(retry).timestamp() - server_time)
                    if not math.isfinite(value):
                        raise ValueError()
                    delay = max(delay, value)
                except (ValueError, TypeError, AttributeError, OverflowError):
                    invalid_timing = True
                    delay = max(delay, 60)
            try:
                remaining = headers.get('x-ratelimit-remaining')
                if remaining is not None:
                    remaining = int(remaining)
                    if remaining < 0:
                        raise ValueError()
                    reserve_reached = kind == 'rest' and remaining < self.config.rest_floor
                    if remaining == 0 or reserve_reached:
                        try:
                            reset = float(headers.get('x-ratelimit-reset', server_time + 3600))
                            if not math.isfinite(reset):
                                raise ValueError()
                            reset_delay = reset - server_time + 1
                        except (ValueError, TypeError, OverflowError):
                            reset_delay = 3600
                            invalid_timing = True
                        delay = max(delay, 60, reset_delay)
            except (ValueError, TypeError, OverflowError):
                invalid_timing = True
                delay = max(delay, 60)
            # Persist even malformed throttle responses before reporting a gap.
            # Absolute server deadlines become durations on the logical clock.
            if delay > 0:
                self.state.defer(kind, delay)
            if timing_error:
                if timing_error == 'API clock anomaly':
                    self.anchor = None
                    self.anchor_rtt = 0.0
                raise Gap(timing_error)
            if invalid_timing:
                raise Gap('invalid API timing headers')
            if reserve_reached:
                raise Gap('REST rate limit reserve reached')
            if not 200 <= response.status < 300:
                if response.status >= 500:
                    self.state.defer(kind, 30)
                raise Gap('API request failed')
            if delay > 0:
                raise Gap('API backoff requested')
            break
        try:
            data = json.loads(response.body)
        except (ValueError, UnicodeError):
            raise Gap('invalid API JSON') from None
        if kind == 'graphql':
            root = data.get('data') if isinstance(data, dict) else None
            rate = root.get('rateLimit') if isinstance(root, dict) else None
            if isinstance(rate, dict):
                cost = rate.get('cost')
                if type(cost) is int and cost >= 0:
                    self.state.cost(receipt, max(1, cost))
                if rate.get('remaining') == 0:
                    try:
                        self.state.defer(kind, timestamp(rate['resetAt']) - server_time + 1)
                    except (ValueError, TypeError, KeyError):
                        self.state.defer(kind, 3600)
            errors = (data.get('errors') or []) if isinstance(data, dict) else []
            if not isinstance(errors, list):
                raise Gap('invalid GraphQL errors')
            if any(isinstance(e, dict) and (e.get('type') == 'RATE_LIMITED'
                   or (isinstance(e.get('extensions'), dict)
                       and e['extensions'].get('type') == 'RATE_LIMITED')) for e in errors):
                self.state.defer(kind, max(delay, 60))
                raise Gap('GraphQL rate limit reached')
        self.anchor = (server_time, received)
        self.anchor_rtt = rtt
        return data, headers

    def main_tip(self):
        data, _ = self.request('GET', self.repo_path + '/git/ref/heads/main')
        obj = data.get('object') if isinstance(data, dict) else None
        tip = obj.get('sha') if isinstance(obj, dict) else None
        if not isinstance(tip, str) or not OID.fullmatch(tip):
            raise Gap('main ref unavailable')
        return tip

    def pulls(self, page, per_page=100):
        path = self.repo_path + '/pulls'
        params = dict(state='all', sort='updated', direction='desc', per_page=per_page, page=page)
        data, headers = self.request('GET', path + '?' + urlencode(params))
        if not isinstance(data, list):
            raise Gap('invalid pulls page')
        link = headers.get('link', '')
        next_page = None
        if 'rel="next"' in link:
            match = re.search(r'<([^>]+)>;\s*rel="next"', link)
            if not match:
                raise Gap('invalid pagination link')
            parsed = urlparse(urljoin(self.config.api + path, match[1]))
            expected = urlparse(self.config.api + path)
            query = parse_qs(parsed.query, keep_blank_values=True)
            canonical = re.fullmatch(r'/repositories/[0-9]+/pulls', parsed.path)
            if (parsed.scheme != expected.scheme or parsed.netloc != expected.netloc
                    or (parsed.path != expected.path and not canonical) or parsed.fragment
                    or set(query) != set(params)
                    or any(query.get(k) != [str(v)] for k, v in params.items() if k != 'page')
                    or query.get('page') != [str(page + 1)] or not data):
                raise Gap('invalid pagination link')
            next_page = page + 1
        return data, next_page

    def graphql(self, selection, variables=None):
        owner, name = self.config.repo.split('/')
        declarations = '$owner:String!,$name:String!'
        if variables is not None:
            declarations += ',$cursor:String'
        query = ('query(' + declarations + '){repository(owner:$owner,name:$name){' + selection
                 + '} rateLimit{cost remaining resetAt}}')
        return self.request('POST', '/graphql', kind='graphql',
                            payload=dict(query=query, variables=dict(owner=owner, name=name,
                                                                     **(variables or {}))))[0]


def number_of(raw):
    n = raw.get('number') if isinstance(raw, dict) else None
    return n if type(n) is int and n > 0 else None


def normalized(raw, graphql=False):
    """Only complete inline head observations become ok rows."""
    try:
        n = number_of(raw)
        sha = raw['headRefOid'] if graphql else raw['head']['sha']
        base = raw['baseRefName'] if graphql else raw['base']['ref']
        updated = timestamp(raw['updatedAt' if graphql else 'updated_at'])
        author = raw['author' if graphql else 'user']
        author = 'ghost' if author is None else author['login']
        if (n is None or not isinstance(sha, str) or not OID.fullmatch(sha)
                or not isinstance(base, str) or not base or not isinstance(author, str)):
            return None
        return dict(number=n, head_sha=sha, base_ref=base, updated_at=iso(updated),
                    author=author, state='ok')
    except (KeyError, TypeError, ValueError, OverflowError):
        return None


def atomic_publish(path, document):
    HeadIndex(document)  # Validate with the actual consumer before touching output.
    body = json.dumps(document, separators=(',', ':'), ensure_ascii=True).encode() + b'\n'
    if len(body) > MAX_BYTES:
        raise Gap('head index exceeds 32 MB')
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix='.' + path.name + '.',
                                         delete=False) as handle:
            temporary = handle.name
            handle.write(body)
            handle.flush()
            os.fchmod(handle.fileno(), 0o644)
            os.fsync(handle.fileno())
        os.replace(temporary, path)
        directory = os.open(path.parent, os.O_RDONLY | getattr(os, 'O_DIRECTORY', 0))
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        if temporary and os.path.exists(temporary):
            os.unlink(temporary)


class Producer:
    def __init__(self, config, transport=None, auth=None, clock=time.time, monotonic=time.monotonic,
                 wait=time.sleep):
        self.config, self.clock = config, clock
        self.wait = wait
        self.state = State(config, clock, monotonic)
        self.api = API(config, self.state, transport, auth, clock, monotonic)
        self.last_error = None
        self.publish_error = None
        self.boundary_stats = dict(attempts=0, resolved=0, uncovered=0)

    def apply_rest(self, rows, observations, raw):
        n = number_of(raw)
        if n is None:
            return None
        try:
            updated = timestamp(raw['updated_at'])
        except (ValueError, TypeError, KeyError, OverflowError):
            rows.pop(n, None)
            raise Gap('pulls page has no update boundary') from None
        previous = observations.get(n, float('-inf'))
        if n in rows:
            previous = max(previous, timestamp(rows[n]['updated_at']))
        if updated < previous:
            return updated
        observations[n] = updated
        if raw.get('state') == 'closed' or raw.get('merged_at') is not None:
            rows.pop(n, None)
        elif raw.get('state') == 'open':
            row = normalized(raw)
            if row is None:
                rows.pop(n, None)
            else:
                rows[n] = row
        else:
            rows.pop(n, None)
            raise Gap('unknown pull request state')
        return updated

    def read_page(self, rows, observations, number, pass_boundary, ceiling=None, per_page=None):
        # pass_boundary is the fixed start of THIS pass, already reduced by
        # the anchor's RTT/granularity margin, not its older coverage cutoff.
        # ceiling carries the preceding page's last in-order timestamp.
        raw_rows = None
        try:
            raw_rows, next_page = (self.api.pulls(number) if per_page is None
                                   else self.api.pulls(number, per_page=per_page))
            previous = observations.copy()
            updates = [self.apply_rest(rows, observations, raw) for raw in raw_rows]
            if (any(value is None for value in updates)
                    or len({raw['number'] for raw in raw_rows}) != len(raw_rows)):
                raise Gap('pulls page has no ordered update boundary')
            ordered = []
            for raw, updated in zip(raw_rows, updates):
                seen = previous.get(raw['number'])
                if seen is not None and updated < seen:
                    raise Gap('pull request update moved backwards')
                if ceiling is None or updated <= ceiling:
                    ordered.append(updated)
                    ceiling = updated
                elif updated < pass_boundary - self.config.index_lag and (seen is None or ordered):
                    raise Gap('pulls page has no ordered update boundary')
                # A payload within L of this pass can lag in GitHub's sort
                # index even when updated before the pass started. Apply it
                # normally, but do not let it reset the descending boundary.
                # Offset shifts can also repeat already observed older rows.
                # Compare subsequent rows with the last IN-ORDER row as well.
            if raw_rows and not ordered:
                raise Gap('pulls page has no ordered update boundary')
            return raw_rows, updates, next_page, ordered
        except Gap:
            # Only identifiers and timestamp-shaped scalars may reach stderr.
            # No API bodies, URLs, credentials, or arbitrary malformed fields.
            diagnostic = None
            if raw_rows is not None:
                diagnostic = []
                for raw in raw_rows:
                    updated = raw.get('updated_at') if isinstance(raw, dict) else None
                    if updated is not None and (not isinstance(updated, str)
                            or not re.fullmatch(r'[0-9TtZz:+. -]{1,64}', updated)):
                        updated = '<invalid>'
                    diagnostic.append((number_of(raw), updated))
            print('pulls page diagnostic: ' + json.dumps(
                {'page': number, 'rows': diagnostic}), file=sys.stderr)
            raise

    @staticmethod
    def membership(raw_rows):
        return {raw['number']: timestamp(raw['updated_at']) for raw in raw_rows}

    @staticmethod
    def missing_members(before, after, missing):
        for n, updated in before.items():
            if n not in after:
                missing[n] = max(missing.get(n, float('-inf')), updated)
            elif after[n] < updated:
                raise Gap('pull request update moved backwards')

    @staticmethod
    def unresolved(missing, observations):
        # Earlier observations at the missing timestamp do not resolve a
        # later disappearance. A subsequent read at that timestamp does (see
        # clear_seen); a newer observation from any part of this catch-up also
        # explains the move. Never use baseline/shadow rows as evidence.
        return any(observations.get(n, float('-inf')) <= updated
                   for n, updated in missing.items())

    @staticmethod
    def clear_seen(missing, members):
        for n, updated in members.items():
            if n in missing and updated >= missing[n]:
                del missing[n]

    def cover_tie(self, rows, observations, tied_at, positions, pass_boundary, missing):
        # Positions select a promising window only; shifts and changing tie
        # order cannot certify it. Certification requires the ENTIRE tie in
        # ONE response, bounded on both sides by strict timestamp witnesses
        # (or the beginning/end of the collection). Never add per-page minima.
        first, last = min(positions), max(positions)
        candidates = []
        for size in range(1, 100):
            page = first // size + 1
            start, end = (page - 1) * size, page * size
            if start <= first and last < end:
                margin = min(first - start if start else size, end - last - 1)
                candidates.append((margin, size, page))
        if not candidates:
            raise Gap('unstable timestamp tie membership')
        _, size, page = max(candidates)
        raw, updates, next_page, _ = self.read_page(
            rows, observations, page, pass_boundary, per_page=size)
        indices = [i for i, updated in enumerate(updates) if updated == tied_at]
        if not indices:
            raise Gap('unstable timestamp tie membership')
        left, right = indices[0], indices[-1]
        # Recent payload spikes can still have an old sort key. Such a spike
        # cannot witness the left edge of a historical tie.
        before = (page == 1 or any(tied_at < t < pass_boundary - self.config.index_lag
                                  for t in updates[:left]))
        after = next_page is None or any(t < tied_at for t in updates[right + 1:])
        if not before or not after:
            raise Gap('unstable timestamp tie membership')
        self.clear_seen(missing, self.membership(raw))

    def cover_boundary(self, rows, observations, upper, lower, first, last,
                       pass_boundary, missing):
        # The adjacent pages only bound the possible hidden sort keys; they
        # cannot certify membership. One shifted response must cover the
        # entire CLOSED timestamp interval, with strict non-lagged witnesses
        # outside it (or the collection's beginning/end). This also works
        # after the lagged row indexes and moves out of its old position.
        self.boundary_stats['attempts'] += 1
        candidates = []
        for size in range(1, 100):
            page = first // size + 1
            start, end = (page - 1) * size, page * size
            if last < end:
                margin = min(first - start if start else size, end - last - 1)
                candidates.append((margin, size, page))
        if candidates:
            _, size, page = max(candidates)
            raw, _, next_page, ordered = self.read_page(
                rows, observations, page, pass_boundary, per_page=size)
            stable = [t for t in ordered if t < pass_boundary - self.config.index_lag]
            before = page == 1 or any(t > upper for t in stable)
            after = next_page is None or any(t < lower for t in stable)
            if before and after:
                self.clear_seen(missing, self.membership(raw))
                self.boundary_stats['resolved'] += 1
                return
        self.boundary_stats['uncovered'] += 1
        raise Gap('uncertain lagged page boundary')

    def check_page_boundary(self, rows, observations, number, result, pass_boundary,
                            page_width, missing, ceiling=None):
        _, updates, next_page, ordered = result
        lag_floor = pass_boundary - self.config.index_lag
        stable = [(i, t) for i, t in enumerate(updates) if t < lag_floor and t in ordered]
        offset = (number - 1) * page_width
        if updates and number > 1 and (updates[0] != ordered[0] or updates[0] >= lag_floor):
            upper = ceiling if ceiling is not None and ceiling < lag_floor else float('inf')
            lower = stable[0][1] if stable else float('-inf')
            last = offset + (stable[0][0] if stable else len(updates) - 1)
            self.cover_boundary(rows, observations, upper, lower, offset - 1, last,
                                pass_boundary, missing)
        if updates and next_page is not None and (
                updates[-1] != ordered[-1] or updates[-1] >= lag_floor):
            # Read the other side even at a cutoff stop. Its first stable
            # timestamp bounds the hidden interval; it is not itself proof.
            right, right_updates, _, right_ordered = self.read_page(
                rows, observations, next_page, pass_boundary, ordered[-1])
            self.clear_seen(missing, self.membership(right))
            right_stable = [(i, t) for i, t in enumerate(right_updates)
                            if t < lag_floor and t in right_ordered]
            upper = stable[-1][1] if stable else float('inf')
            lower = right_stable[0][1] if right_stable else float('-inf')
            first = offset + (stable[-1][0] if stable else 0)
            last = offset + page_width + (right_stable[0][0] if right_stable
                                          else max(0, len(right_updates) - 1))
            self.cover_boundary(rows, observations, upper, lower, first, last,
                                pass_boundary, missing)

    def scan_pass(self, rows, observations, cutoff, pass_boundary, missing=None):
        page, previous = 1, None
        own_missing = missing is None
        if missing is None:
            missing = {}
        tie_positions, split_ties = {}, set()
        page_width = None

        def read_page(number, ceiling):
            nonlocal page_width
            result = self.read_page(rows, observations, number, pass_boundary, ceiling)
            if page_width is None:
                page_width = len(result[0]) or 100
            # Includes tie rereads and pages that stop at the cutoff.
            self.check_page_boundary(rows, observations, number, result, pass_boundary,
                                     page_width, missing, ceiling)
            self.clear_seen(missing, self.membership(result[0]))
            for i, updated in enumerate(result[1]):
                tie_positions.setdefault(updated, set()).add((number - 1) * page_width + i)
            return result

        while page is not None:
            ceiling = previous[4][-1] if previous is not None else None
            raw_rows, updates, next_page, ordered = read_page(page, ceiling)
            if previous is not None and ordered and previous[4][-1] == ordered[0]:
                prior_page, prior_rows, prior_updates, _, _, prior_ceiling = previous
                tied_at = ordered[0]
                split_ties.add(tied_at)

                def tie_ids(raw, times):
                    return {r['number'] for r, t in zip(raw, times) if t == tied_at}

                prior_left = tie_ids(prior_rows, prior_updates)
                prior_right = tie_ids(raw_rows, updates)
                before = prior_left | prior_right
                # Offset pagination has no number tiebreaker. Re-read BOTH
                # sides of a split tie before certifying its membership.
                left, left_updates, _, left_ordered = read_page(prior_page, prior_ceiling)
                ceiling = left_ordered[-1] if left_ordered else prior_ceiling
                right, right_updates, right_next, right_ordered = read_page(
                    page, ceiling)
                after = self.membership(left)
                for n, updated in self.membership(right).items():
                    after[n] = max(after.get(n, float('-inf')), updated)
                self.missing_members(dict.fromkeys(before, tied_at),
                                     after, missing)
                # Continue from the reread's boundary, including any new page.
                raw_rows, updates, next_page, ordered = right, right_updates, right_next, right_ordered
            oldest = ordered[-1] if ordered else float('-inf')
            if next_page is None or oldest < cutoff:
                for tied_at in sorted(split_ties, reverse=True):
                    self.cover_tie(rows, observations, tied_at, tie_positions[tied_at],
                                   pass_boundary, missing)
                if own_missing and self.unresolved(missing, observations):
                    raise Gap('unstable timestamp tie membership')
                return page, raw_rows, oldest, next_page
            previous = (page, raw_rows, updates, next_page, ordered, ceiling)
            page = next_page

    def incremental(self, rows, cutoff, first_boundary):
        observations, missing = {}, {}
        if cutoff > first_boundary:
            raise Gap('pulls cutoff is in the future')
        pass_tick = self.api.monotonic()
        self.scan_pass(rows, observations, cutoff, first_boundary, missing)
        # A row updated during the descending pass may move ahead of its
        # cursor, hiding even a pre-cutoff change to a cached head. Sweep from
        # the top back to the PREVIOUS pass's start, retaining current values
        # even when their updated_at is newer than the first list_started_at.
        boundary = first_boundary
        for _ in range(MAX_TAIL_PASSES):
            # Let the index expose changes through the preceding pass start.
            # Use elapsed time, independent of Date rounding/anchor refreshes.
            remaining = pass_tick + self.config.index_lag - self.api.monotonic()
            if (self.api.deadline is not None
                    and self.api.monotonic() + max(0, remaining) >= self.api.deadline):
                raise Gap('reconcile chunk time exhausted')
            if remaining > 0 and self.wait(remaining):
                raise Gap('heads producer stopping')
            if self.api.monotonic() < pass_tick + self.config.index_lag:
                raise Gap('index lag wait interrupted')
            pass_tick = self.api.monotonic()
            # A growing RTT margin may move cutoff backwards. It must never
            # move the allowed inversion window behind an earlier pass's.
            tail_boundary = max(boundary, self.api.cutoff())
            coverage = boundary - self.config.index_lag
            page, raw_rows, oldest, next_page = self.scan_pass(
                rows, observations, coverage, tail_boundary, missing)
            # Only a SINGLE page crossing the previous start minus lag and
            # RTT/granularity margin can cover that earlier window. Immediately
            # reread that same page. Both reads must cross the boundary. Rows
            # below it are only boundary witnesses: new head entries may push
            # them off page 1 without leaving a gap in this tail's interval.
            if page == 1 and oldest < coverage:
                result = self.read_page(rows, observations, 1, tail_boundary)
                check, updates, check_next, check_ordered = result
                self.clear_seen(missing, self.membership(check))
                if (check_ordered[-1] if check_ordered else float('-inf')) < coverage:
                    self.check_page_boundary(rows, observations, 1, result, tail_boundary,
                                             len(check) or 100, missing)
                    # Only the in-order prefix witnesses this coverage window.
                    # Lagged payloads below its boundary can be pushed off the
                    # page by new entries without a gap in covered sort slots.
                    covered = {}
                    for raw in raw_rows:
                        updated = timestamp(raw['updated_at'])
                        if updated < coverage:
                            break
                        covered[raw['number']] = updated
                    self.missing_members(covered, self.membership(check), missing)
                    if not self.unresolved(missing, observations):
                        # Coverage belongs to the preceding pass, whose fixed
                        # boundary already includes RTT/granularity margin.
                        # Completion time cannot certify changes after this C.
                        return first_boundary - self.config.overlap, coverage
            boundary = tail_boundary
        if self.unresolved(missing, observations):
            raise Gap('unstable timestamp tie membership')
        raise Gap('pulls tail did not settle')

    def full_pages(self, max_pages=None):
        state = self.state
        progress = state.meta['full']
        rows = state.rows('shadow')
        count = 0
        while not progress['done']:
            if max_pages is not None and count >= max_pages:
                break
            changed = set()
            selection = '''pullRequests(states:OPEN, orderBy:{field:CREATED_AT,direction:ASC},
                first:100, after:$cursor){nodes{number headRefOid baseRefName
                author{login} updatedAt} pageInfo{hasNextPage endCursor}}'''
            data = self.api.graphql(selection, {'cursor': progress['cursor']})
            try:
                if data.get('errors'):
                    raise ValueError()
                connection = data['data']['repository']['pullRequests']
                nodes, page = connection['nodes'], connection['pageInfo']
                if not isinstance(nodes, list) or type(page['hasNextPage']) is not bool:
                    raise ValueError()
                cursor = page['endCursor']
                if page['hasNextPage'] and (not isinstance(cursor, str) or not cursor
                                           or cursor == progress['cursor'] or not nodes):
                    raise ValueError()
            except (ValueError, KeyError, TypeError, AttributeError):
                raise Gap('invalid GraphQL reconcile page') from None
            for raw in nodes:
                if number_of(raw) is not None:
                    changed.add(number_of(raw))
                row = normalized(raw, graphql=True)
                if row is not None:
                    old = rows.get(row['number'])
                    if old is None or timestamp(row['updated_at']) >= timestamp(old['updated_at']):
                        rows[row['number']] = row
                elif number_of(raw) is not None:
                    rows.pop(number_of(raw), None)
            progress['cursor'], progress['done'] = cursor, not page['hasNextPage']
            # Page and shadow are one SQLite transaction. A restart resumes here.
            state.save_page(rows, changed)
            count += 1
        return rows

    def cycle(self):
        state = self.state
        meta = state.meta
        complete = False
        self.last_error = None
        self.publish_error = None
        self.reconcile_error = None
        self.boundary_stats = dict(attempts=0, resolved=0, uncovered=0)
        cycle_tick = self.api.monotonic()
        self.api.deadline = None
        document = None
        # A long-lived run must measure a fresh server clock every cycle.
        self.api.anchor = None
        self.api.anchor_rtt = 0.0
        # Diagnostic attempt times are independent of retained publication
        # evidence and cover failures before the first successful API response.
        meta.update(attempt_started=self.clock(), attempt_finished=None)
        state.save()
        rows = state.rows('active')
        try:
            self.api.auth.begin_cycle()
            main_tip = self.api.main_tip()
            now = self.api.server_now()
            started = self.api.cutoff()
            if now < meta['watermark'] or (meta['observed'] is not None and now < meta['observed']):
                raise Gap('API clock moved backwards')
            # Validate the server clock BEFORE creating a durable checkpoint.
            # Old checkpoints can predate this ordering (or a clock repair).
            progress = meta['full']
            invalid_checkpoint = (progress is not None and (
                progress.get('clock') != 'server-monotonic'
                or progress.get('cutoff') is None
                or progress['started'] > now
                or now - progress['started'] >= (
                    FULL_MAX_AGE if meta['published'] else BOOT_RESUME_MAX_AGE)))
            invalid_baseline = not meta['baseline'] or not meta['published']
            if invalid_checkpoint:
                meta['full'] = None
                state.save({}, 'shadow')
            if (invalid_checkpoint
                    or (progress is None and (invalid_baseline
                                              or meta['degraded'] > 3
                                              or now - meta['last_full'] >= FULL_INTERVAL))):
                began = state.begin_full(started, started - self.config.overlap)
                if not began and invalid_baseline:
                    raise Gap('full reconcile cooldown active')
            # Expired observations still have a valid historical baseline.
            # REST catch-up from W re-certifies C, including while a requested
            # full reconcile is deferred by the durable start cooldown.
            if meta['main_tip'] is None:
                # BOOT can publish an incomplete empty snapshot; never refresh
                # its observation timestamps until a complete scan succeeds.
                meta.update(main_tip=main_tip, started=started, observed=started)
            if invalid_baseline and meta['full'] is not None:
                # A failed REST tail leaves done=True and all GraphQL rows in
                # shadow. Resume age belongs to this reconciliation, never
                # the retained publication observation. REST covers its gap.
                rows = self.full_pages()
                cutoff = meta['full']['cutoff']
                main_tip = self.api.main_tip()
            else:
                cutoff = meta['watermark'] - self.config.overlap
            started = self.api.cutoff()
            watermark, observed = self.incremental(rows, cutoff, started)
            completed = self.api.server_now()
            # The logical list start includes the lag lookback when C falls
            # before the first pass. Keep the overlap watermark unchanged;
            # rows newer than it must still HOLD in the consumer.
            started = min(started, observed)
            if not meta['watermark'] <= started <= observed <= completed:
                raise Gap('API clock moved backwards')
            if invalid_baseline and meta['full'] is not None:
                meta['last_full'] = completed
                meta['full'] = None
            meta.update(baseline=True, degraded=0, watermark=max(meta['watermark'], watermark),
                        started=started, observed=observed, main_tip=main_tip)
            state.save(rows)
            complete = True
            if not invalid_baseline:
                # Publish active REST coverage BEFORE any shadow work. An
                # unavailable GraphQL service must never turn this into HOLD.
                document = self.publish(rows, True)
                if document is not None and meta['full'] is not None:
                    # Leave room for a request already in flight (30 s timeout).
                    self.api.deadline = cycle_tick + self.config.interval - 30
                    try:
                        shadow = self.full_pages(max_pages=FULL_CHUNK_PAGES)
                        if meta['full']['done']:
                            tip = self.api.main_tip()
                            shadow_started = self.api.cutoff()
                            watermark, observed = self.incremental(
                                shadow, meta['full']['cutoff'], shadow_started)
                            completed = self.api.server_now()
                            shadow_started = min(shadow_started, observed)
                            if not meta['watermark'] <= shadow_started <= observed <= completed:
                                raise Gap('API clock moved backwards')
                            meta.update(last_full=completed, full=None,
                                        watermark=max(meta['watermark'], watermark),
                                        started=shadow_started, observed=observed, main_tip=tip)
                            state.save(shadow)
                            document = self.publish(shadow, True) or document
                    except (Gap, Hold) as error:
                        self.reconcile_error = str(error)
                        print('heads reconcile deferred: ' + self.reconcile_error,
                              file=sys.stderr, flush=True)
                        state.save()
        except (Gap, Hold) as error:
            self.last_error = str(error)
            # Emit the fixed, credential-free cycle reason BEFORE publication;
            # stale held observations can make that fail independently.
            print('heads cycle failed: ' + self.last_error, file=sys.stderr, flush=True)
            meta['degraded'] += 1
            # Keep active rows/timestamps/W. Partial full pages live in shadow.
            state.save()
            rows = state.rows('active')
            if not meta['baseline'] and meta['full'] is not None:
                rows = state.rows('shadow')
        finally:
            self.api.deadline = None
            self.api.auth.token = None
            meta['attempt_finished'] = self.clock()
            state.save()
        if document is not None:
            return document
        return self.publish(rows, complete)

    def publish(self, rows, complete):
        state = self.state
        meta = state.meta
        if meta['main_tip'] is None:
            return None
        # Failed requests on a fresh process may leave no anchor. Reusing the
        # old observation time publishes a hold without rejuvenating evidence.
        try:
            generated = self.api.server_now()
        except Gap:
            generated = meta['observed']
        if generated < meta['observed']:
            return None
        document = dict(version=1, complete=complete, main_tip=meta['main_tip'],
                        watermark=iso(meta['watermark']), list_started_at=iso(meta['started']),
                        heads_observed_at=iso(meta['observed']), generated_at=iso(generated),
                        prs=[rows[n] for n in sorted(rows)])
        try:
            atomic_publish(self.config.output_file, document)
        except (Hold, Gap) as error:
            # In particular, never rejuvenate an old observation just to pass
            # validation. The prior file ages out after the consumer's 600 s.
            self.publish_error = 'head index could not be published: ' + str(error)
            if self.last_error is None:
                self.last_error = self.publish_error
            print(self.publish_error, file=sys.stderr, flush=True)
            return None
        if complete and not meta['published']:
            # Only mark success after the validated file is durably replaced.
            # A crash before this save merely causes another full reconcile.
            meta['published'] = True
            state.save()
        return document


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='mode', required=True)
    sub.add_parser('run')
    sub.add_parser('once')
    sub.add_parser('check').add_argument('file', type=Path)
    args = parser.parse_args(argv)
    try:
        if args.mode == 'check':
            HeadIndex(read_json(args.file.resolve().as_uri()))
            print('head index valid')
            return 0
        config = Config.from_env()
        with locked(config.state):
            producer = Producer(config)
            stop = threading.Event()
            if args.mode == 'run':
                producer.wait = stop.wait
                signal.signal(signal.SIGTERM, lambda *_: stop.set())
                signal.signal(signal.SIGINT, lambda *_: stop.set())
            try:
                while not stop.is_set():
                    if args.mode == 'run':
                        kind = 'rest' if producer.state.meta['published'] else None
                        delay = producer.state.backoff_remaining(kind)
                        if delay > 0:
                            if stop.wait(delay):
                                break
                            continue
                    started = time.monotonic()
                    document = producer.cycle()
                    if args.mode == 'once':
                        return 0 if document and document['complete'] else 1
                    stop.wait(max(0, config.interval - (time.monotonic() - started),
                                  producer.state.backoff_remaining(
                                      'rest' if producer.state.meta['published'] else None)))
            finally:
                producer.state.close()
        return 0
    except (Gap, Hold, ValueError, OSError, sqlite3.Error):
        # Fixed diagnostics only: HTTP exceptions can contain credential-bearing
        # response text; configuration paths can themselves contain secrets.
        print('heads producer unavailable or input invalid', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
