"""Offline virtual-time matrix using the actual producer and API transport.

python3 tests/simulate_heads_index.py --seeds 20 --jobs 4 --fast --output /tmp/heads-matrix.json

Defaults: 30 h, seeds 800..819 with --seeds 20, both traffic/lag/mode/fault
profiles. --fast caches immutable row snapshots, omits fsync and validates
publication in memory; SQLite metadata/budgets, protocol logic, restart handling
and the exact C oracle are unchanged. Omit --fast to exercise durable storage.
In addition to random churn, inject a 5-second lagged payload update at alternating
trailing/leading REST page edges every 30 minutes, retaining its true sort key.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
import io
import itertools
import json
import math
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from test_heads_index import ChurnGitHub, Clock, heads, mirror


def simulate(traffic, lag, hours=30, seed=804, mode='run', fault_probability=0.005,
             fast=False):
    clock = Clock()
    clock.now = heads.timestamp('2026-12-23T10:11:47Z')
    options = dict(recent_prob=0.5) if traffic == 'recent50' else dict(latest_count=100)
    api = ChurnGitHub(clock, seed, lag_model=lag, fault_probability=fault_probability,
                     boundary_spikes=True, **options)
    end = clock() + hours * 3600
    results, violations, starts = [], [], []
    checked = 0
    published = None
    expired_since = None
    max_expired_seconds = 0.0
    unavailable_since = None
    max_unavailable_seconds = 0.0
    published_at = None
    first_certified = None
    row_tables = {'active': {}, 'shadow': {}}
    real_producer, real_publish = heads.Producer, heads.atomic_publish

    class CachedRowsState(heads.State):
        # Producer replaces row dictionaries, never mutates them in place.
        # A shallow snapshot isolates failed cycles and survives once restarts.
        def schema(self):
            super().schema()
            # No power-loss model here. Commits/reopens still use real SQLite;
            # the disk mode and unit suite exercise synchronous durability.
            self.db.execute('PRAGMA synchronous=OFF')

        def rows(self, table):
            return row_tables[table].copy()

        def save(self, rows=None, table='active'):
            if rows is not None:
                row_tables[table] = rows.copy()
            super().save()

        def save_page(self, rows, numbers):
            for n in numbers:
                if n in rows:
                    row_tables['shadow'][n] = rows[n]
                else:
                    row_tables['shadow'].pop(n, None)
            super().save()

    class Stop:
        def is_set(self):
            return clock() >= end

        def set(self):
            raise AssertionError('unexpected signal')

        def wait(self, seconds):
            api.advance_to(min(end, clock() + seconds))
            return self.is_set()

    def note_expiry(at):
        nonlocal expired_since, max_expired_seconds, unavailable_since, max_unavailable_seconds
        if published is None or first_certified is None:
            return  # Cold boot is reported separately, not an expired baseline.
        expires = min(heads.timestamp(published[k]) for k in
                      ('heads_observed_at', 'generated_at')) + 600
        if at > expires:
            if expired_since is None:
                expired_since = expires
            max_expired_seconds = max(max_expired_seconds, at - expired_since)
        else:
            expired_since = None
        if not published['complete'] or at > expires:
            onset = min(published_at, expires) if not published['complete'] else expires
            if unavailable_since is None:
                unavailable_since = onset
            max_unavailable_seconds = max(max_unavailable_seconds, at - unavailable_since)
        else:
            unavailable_since = None

    def publish(path, document):
        nonlocal published, published_at, checked, first_certified
        if fast:
            mirror.HeadIndex(document)
            # Byte-size limits and atomic file writes are exercised by the
            # disk mode and producer tests; this mode skips serialization.
        else:
            real_publish(path, document)
        note_expiry(min(end, clock()))  # Include time through recovery publication.
        published = document
        published_at = min(end, clock())
        if document['complete']:
            if first_certified is None:
                first_certified = clock() - api.started
            # Check EVERY publication, including active REST before a shadow
            # promotion in the same cycle, against exact event-time truth at C.
            coverage = heads.timestamp(document['heads_observed_at'])
            watermark = heads.timestamp(document['watermark'])
            for row in document['prs']:
                if (row['state'] != 'ok' or row['base_ref'] != 'main'
                        or heads.timestamp(row['updated_at']) > watermark):
                    continue
                checked += 1
                n = row['number']
                if api.truth_at(n, coverage) != ('open', row['head_sha']):
                    violations.append(dict(cycle=len(results) + 1, number=n, coverage=coverage))
        note_expiry(min(end, clock()))

    with TemporaryDirectory(prefix='heads-simulation-') as directory, ExitStack() as stack:
        root = Path(directory)
        token = root / 'token'
        token.write_text('offline-token\n')
        config = heads.Config('example/project', root / 'state.sqlite', root / 'public',
                              api=api.base, token_file=token, index_lag=60)

        def make_producer(_config):
            producer = real_producer(config, api, clock=clock, monotonic=clock.monotonic,
                                     wait=Stop().wait)
            cycle, begin_full = producer.cycle, producer.state.begin_full

            def track_begin(*args, **kwargs):
                began = begin_full(*args, **kwargs)
                if began:
                    starts.append(clock() - api.started)
                return began

            def check_cycle():
                first, at = len(api.calls), clock()
                note_expiry(min(end, at))
                document = cycle()
                complete = bool(document and document['complete'])
                calls = api.calls[first:]
                results.append(dict(at=at - api.started, complete=complete,
                                    error=producer.last_error,
                                    reconcile_error=producer.reconcile_error,
                                    boundary=dict(producer.boundary_stats),
                                    rest=sum(c['path'] != '/graphql' for c in calls),
                                    graphql=sum(c['path'] == '/graphql' for c in calls)))
                note_expiry(min(end, clock()))
                return document

            producer.cycle = check_cycle
            producer.state.begin_full = track_begin
            return producer

        if fast:
            stack.enter_context(patch.object(heads, 'State', CachedRowsState))
        for target, name, value in (
                (heads.Config, 'from_env', lambda: config),
                (heads, 'Producer', make_producer),
                (heads, 'atomic_publish', publish),
                (heads.threading, 'Event', Stop),
                (heads.signal, 'signal', lambda *_: None),
                (heads.time, 'monotonic', clock.monotonic),
                (mirror.time, 'time', clock)):
            stack.enter_context(patch.object(target, name, value))
        stack.enter_context(patch.dict('os.environ', {'OMA_HEAD_INDEX_MAX_AGE': '600'}))
        stack.enter_context(patch('sys.stderr', io.StringIO()))
        if mode == 'run':
            assert heads.main(['run']) == 0
        else:
            while clock() < end:
                # A fresh Producer/SQLite connection per invocation. Match a
                # 240 s timer grid, skipping ticks while an invocation runs.
                assert heads.main(['once']) in (0, 1)
                tick = math.floor((clock() - api.started) / config.interval) + 1
                api.advance_to(min(end, api.started + tick * config.interval))
        note_expiry(end)

    attempts = [r for r in results if r['error'] != 'heads producer stopping']
    streak = longest = 0
    for row in attempts:
        streak = 0 if row['complete'] else streak + 1
        longest = max(longest, streak)
    graphql = sum(r['graphql'] for r in results)
    failures = Counter(r['error'] for r in attempts if not r['complete'])
    for previous, current in zip(starts, starts[1:]):
        assert current - previous >= heads.FULL_RETRY_INTERVAL
    summary = dict(traffic=traffic, lag=lag, mode=mode, seed=seed, simulated_hours=hours,
                   storage='cached-rows' if fast else 'disk',
                   initial_open=49_000, initial_all=300_000, interval=config.interval,
                   recent_prob=api.recent_prob, latest_count=api.latest_count,
                   index_lag=config.index_lag, fault_probability=fault_probability,
                   cycles=len(attempts), certified=sum(r['complete'] for r in attempts),
                   certify_rate=sum(r['complete'] for r in attempts) / len(attempts),
                   longest_failure_streak=longest, failures=dict(failures),
                   max_expired_minutes=max_expired_seconds / 60,
                   max_unavailable_minutes=max_unavailable_seconds / 60,
                   boot_minutes=first_certified / 60 if first_certified is not None else None,
                   graphql_calls=graphql, graphql_calls_per_day=graphql * 24 / hours,
                   graphql_cost_per_day=graphql * api.rate_cost * 24 / hours,
                   full_starts=len(starts), full_start_seconds=starts,
                   reconcile_deferrals=dict(Counter(r['reconcile_error'] for r in attempts
                                                    if r['reconcile_error'])),
                   tie_order='shuffled-per-read',
                   boundary_spikes=dict(api.boundary_injections),
                   boundary_resolution={k: sum(r['boundary'][k] for r in results)
                                        for k in ('attempts', 'resolved', 'uncovered')},
                   rest_calls=sum(r['rest'] for r in results),
                   rest_calls_per_day=sum(r['rest'] for r in results) * 24 / hours,
                   injected_502s=api.faults,
                   coverage_violations=len(violations), violation_examples=violations[:5],
                   checked_usable_rows=checked, events=dict(api.counts),
                   target_counts=dict(api.target_counts),
                   stop_interrupted_cycles=len(results) - len(attempts))
    assert not violations, summary
    return summary


def run_case(case):
    return simulate(*case)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--traffic', choices=['recent50', 'latest100'])
    parser.add_argument('--lag', choices=['mixed', 'uniform20', 'uniform60'])
    parser.add_argument('--mode', choices=['run', 'once'])
    parser.add_argument('--fault-probability', type=float, choices=[0, 0.005])
    parser.add_argument('--hours', type=float, default=30)
    parser.add_argument('--seed', type=int, default=800)
    parser.add_argument('--seeds', type=int, default=1)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--fast', action='store_true')
    parser.add_argument('--resume', action='store_true', help='reuse completed cases in --output')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    cases = list(itertools.product(
        [args.traffic] if args.traffic else ['recent50', 'latest100'],
        [args.lag] if args.lag else ['mixed', 'uniform60'],
        [args.hours], range(args.seed, args.seed + args.seeds),
        [args.mode] if args.mode else ['run', 'once'],
        [args.fault_probability] if args.fault_probability is not None else [0.005, 0],
        [args.fast]))
    summaries = []
    if args.resume:
        if not args.output:
            parser.error('--resume requires --output')
        if args.output.exists():
            summaries = json.loads(args.output.read_text())
            if any('boundary_spikes' not in r for r in summaries):
                parser.error('existing output lacks targeted boundary injections')
            completed = {(r['traffic'], r['lag'], r['simulated_hours'], r['seed'],
                          r['mode'], r['fault_probability'], r['storage'] == 'cached-rows')
                         for r in summaries}
            if not completed.issubset(set(cases)):
                parser.error('existing output contains cases outside this matrix')
            cases = [case for case in cases if case not in completed]
    with ProcessPoolExecutor(max_workers=args.jobs) as executor:
        for summary in executor.map(run_case, cases):
            summaries.append(summary)
            print(json.dumps(summary, sort_keys=True), flush=True)
            if args.output:
                args.output.write_text(json.dumps(summaries, indent=2) + '\n')
