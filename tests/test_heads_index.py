"""Offline protocol tests. Set HEADS_TEST_FAKE=1 to force injectable transport.

The same mock implements both HTTP and in-process transport. If the sandbox
denies loopback binding the suite automatically uses the latter; no external
hosts or Git processes are ever contacted.
"""
from copy import deepcopy
from email.utils import formatdate
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import io
import json
import math
import os
from pathlib import Path
import re
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time
import traceback
import unittest
from unittest.mock import Mock, patch
from urllib.parse import parse_qs, urlencode, urlparse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import heads_index as heads
import writer_mirror as mirror


class Clock:
    def __init__(self):
        self.now = float(int(time.time()))
        self.elapsed = 0.0

    def __call__(self):
        return self.now

    def advance(self, seconds=240):
        self.now += seconds
        self.elapsed += max(0, seconds)

    def monotonic(self):
        return self.elapsed


def github_iso(updated):
    return heads.iso(math.floor(updated)).replace('.000000Z', 'Z')


def pr(number, updated, **changes):
    result = dict(number=number, state='open', head={'sha': '%040x' % number},
                  base={'ref': 'main'}, user={'login': 'author'},
                  updated_at=github_iso(updated), merged_at=None)
    result.update(changes)
    return result


def captured_pulls(name='page.json'):
    rows = json.loads((ROOT / 'tests/fixtures/heads_index' / name).read_text())
    # Captures retain only number/state/timestamps/head SHA; use synthetic
    # normalization metadata instead of storing real user or repository data.
    return [dict(row, base={'ref': 'main'}, user={'login': 'fixture'}) for row in rows]


class MockGitHub:
    def __init__(self, clock):
        self.clock = clock
        self.rows = {}
        self.page_size = 3
        self.calls = []
        self.before = None
        self.after_page = None
        self.expected_token = 'offline-token'
        self.date_skew = 0
        self.rate_cost = 1
        self.headers = {}
        self.base = 'http://127.0.0.1:1'
        self.random = random.Random(0)  # Reproducible, changing tie order per request.

    def response(self, data, status=200, headers=None):
        unauthorized = ({'X-RateLimit-Limit': '60', 'X-RateLimit-Remaining': '59',
                         'X-RateLimit-Reset': str(int(self.clock() + 3600))}
                        if status == 401 else {})
        return heads.Response(status, {'Date': formatdate(self.clock() + self.date_skew, usegmt=True),
                                       **self.headers, **unauthorized, **(headers or {})}, json.dumps(data).encode())

    def server_time(self):
        return self.clock() + self.date_skew

    def graph_row(self, row):
        return dict(number=row.get('number'), headRefOid=row.get('head', {}).get('sha'),
                    baseRefName=row.get('base', {}).get('ref'),
                    author=row.get('user'), updatedAt=github_iso(heads.timestamp(row['updated_at'])))

    def __call__(self, method, url, headers, body):
        assert url.startswith(self.base + '/'), 'nonlocal request forbidden'
        assert headers.get('Authorization') == 'Bearer ' + self.expected_token, 'wrong credential'
        parsed = urlparse(url)
        request = dict(method=method, path=parsed.path, query=parse_qs(parsed.query),
                       payload=json.loads(body) if body else None)
        self.calls.append(deepcopy(request))  # Never store auth headers.
        if self.before:
            response = self.before(request)
            if response is not None:
                return response
        if parsed.path == '/repos/example/project/git/ref/heads/main':
            return self.response({'object': {'sha': 'a' * 40}})
        if parsed.path == '/repos/example/project/pulls':
            query = request['query']
            assert query['state'] == ['all']
            assert query['sort'] == ['updated']
            assert query['direction'] == ['desc']
            assert query['per_page'] == ['100']
            page = int(query['page'][0])
            rows = list(self.rows.values())
            for row in rows:
                row['updated_at'] = github_iso(heads.timestamp(row['updated_at']))
            self.random.shuffle(rows)
            rows.sort(key=lambda r: r['updated_at'], reverse=True)
            start = (page - 1) * self.page_size
            page_rows = deepcopy(rows[start:start + self.page_size])
            extra = {}
            if start + self.page_size < len(rows):
                query = {key: value[0] for key, value in query.items()}
                query['page'] = page + 1
                link = self.base + '/repositories/12345/pulls?' + urlencode(query)
                extra['Link'] = '<' + link + '>; rel="next", <' + link + '>; rel="last"'
            if self.after_page:
                self.after_page('rest', page)
            return self.response(page_rows, headers=extra)
        if parsed.path == '/graphql':
            query, variables = request['payload']['query'], request['payload']['variables']
            rate = dict(cost=self.rate_cost, remaining=4999, resetAt=heads.iso(self.clock() + 3600))
            if 'pullRequests(' in query:
                assert 'states:OPEN' in query
                assert 'CREATED_AT,direction:ASC' in query
                assert 'first:100' in query
                assert all(field in query for field in ('headRefOid', 'baseRefName', 'author{login}', 'updatedAt'))
                assert 'changedFiles' not in query
                # Stable creation cursor, independent of offsets after closure.
                after = int(variables['cursor'] or 0)
                available = [r for n, r in sorted(self.rows.items()) if n > after and r['state'] == 'open']
                page = available[:self.page_size]
                end = str(page[-1]['number']) if page else variables['cursor']
                connection = dict(nodes=[self.graph_row(r) for r in page],
                                  pageInfo=dict(hasNextPage=len(available) > len(page), endCursor=end))
                if self.after_page:
                    self.after_page('graphql', end)
                return self.response({'data': {'repository': {'pullRequests': connection}, 'rateLimit': rate}})
        raise AssertionError('unimplemented mock route: ' + parsed.path)


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        self.respond()

    def do_POST(self):
        self.respond()

    def log_message(self, *_):
        pass

    def respond(self):
        size = int(self.headers.get('Content-Length', '0'))
        body = self.rfile.read(size) if size else None
        response = self.server.api(self.command, self.server.api.base + self.path, dict(self.headers), body)
        self.send_response_only(response.status)
        for key, value in response.headers.items():
            self.send_header(key, value)
        self.send_header('Content-Length', str(len(response.body)))
        self.end_headers()
        self.wfile.write(response.body)


class ProducerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = None
        if os.environ.get('HEADS_TEST_FAKE') != '1':
            try:
                cls.server = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
            except PermissionError:
                print('Loopback binding denied; testing identical routes via fake transport.', file=sys.stderr)
        if cls.server:
            cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
            cls.thread.start()

    @classmethod
    def tearDownClass(cls):
        if cls.server:
            cls.server.shutdown()
            cls.server.server_close()
            cls.thread.join()

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.clock = Clock()
        self.api = MockGitHub(self.clock)
        self.token_file = self.root / 'github-rest.token'
        self.token_file.write_text('offline-token\n')
        self.config = heads.Config('example/project', self.root / 'state.sqlite', self.root / 'public',
                                   token_file=self.token_file)
        if self.server:
            self.api.base = 'http://127.0.0.1:%d' % self.server.server_port
            self.server.api = self.api
        self.config.api = self.api.base
        self.env = patch.dict(os.environ, {'HEADS_TOKEN_FILE': str(self.token_file), 'GITHUB_TOKEN': '',
                                          'OMA_HEAD_INDEX_URL': str(self.config.output_file),
                                          'OMA_HEAD_INDEX_MAX_AGE': '600'})
        self.env.start()
        self.addCleanup(self.env.stop)
        # Real consumer time and simulated API time move together.
        self.time_patch = patch.object(mirror.time, 'time', self.clock)
        self.time_patch.start()
        self.addCleanup(self.time_patch.stop)
        self.no_process = patch.object(subprocess, 'Popen', side_effect=AssertionError('no Git or subprocess'))
        self.no_process.start()
        self.addCleanup(self.no_process.stop)
        self.producer = self.create_producer()
        self.addCleanup(lambda: self.producer.state.close())

    def create_producer(self):
        return heads.Producer(self.config, None if self.server else self.api,
                              clock=self.clock, monotonic=self.clock.monotonic)

    def restart(self):
        self.producer.state.close()
        self.producer = self.create_producer()

    def seed(self, count=7, age=1000):
        self.api.rows = {n: pr(n, self.clock() - age - n) for n in range(1, count + 1)}

    def cycle(self, advance=0):
        self.clock.advance(advance)
        return self.producer.cycle()

    def loaded(self):
        return mirror.HeadIndex.load()

    def assert_synced(self, expected):
        index = self.loaded()
        self.assertTrue(index.document['complete'])
        self.assertEqual(set(index.prs), set(expected))
        return index

    def test_cold_reconcile_catchup_real_consumer_and_check(self):
        self.seed()
        self.api.rows[1]['user'] = None
        document = self.cycle()
        self.assertTrue(document['complete'])
        index = self.assert_synced(range(1, 8))
        self.assertEqual(index.prs[1]['author'], 'ghost')
        self.assertTrue(all(r['state'] == 'ok' for r in index.prs.values()))
        with patch('sys.stdout', new_callable=io.StringIO), patch('sys.stderr', new_callable=io.StringIO):
            self.assertEqual(heads.main(['check', str(self.config.output_file)]), 0)
            self.assertEqual(heads.main(['check', str(self.root / 'missing')]), 1)
        timestamps = [document[k] for k in ('watermark', 'list_started_at', 'heads_observed_at', 'generated_at')]
        self.assertTrue(all(t.endswith('Z') for t in timestamps))
        self.assertEqual(sorted(map(heads.timestamp, timestamps)), list(map(heads.timestamp, timestamps)))
        calls = self.api.calls
        self.assertTrue(any('pullRequests(' in (c['payload'] or {}).get('query', '') for c in calls))
        self.assertTrue(any(c['path'].endswith('/pulls') for c in calls))
        self.restart()
        self.assertTrue(self.producer.state.meta['baseline'])
        before = len(self.api.calls)
        self.cycle(240)
        self.assertFalse(any(c['path'] == '/graphql' for c in self.api.calls[before:]))

    def test_new_moved_base_changed_closed_merged_and_reopened(self):
        self.seed(4)
        self.cycle()
        self.clock.advance()
        self.api.rows[5] = pr(5, self.clock() - 5)
        self.api.rows[1].update(head={'sha': 'b' * 40}, updated_at=heads.iso(self.clock() - 1))
        self.api.rows[2].update(state='closed', updated_at=heads.iso(self.clock() - 2))
        self.api.rows[3].update(state='closed', merged_at=heads.iso(self.clock() - 3),
                                updated_at=heads.iso(self.clock() - 3))
        self.api.rows[4].update(base={'ref': 'release'}, updated_at=heads.iso(self.clock() - 4))
        self.cycle()
        index = self.assert_synced([1, 4, 5])
        self.assertEqual(index.prs[1]['head_sha'], 'b' * 40)
        self.assertEqual(index.prs[4]['base_ref'], 'release')
        self.clock.advance()
        self.api.rows[2].update(state='open', updated_at=heads.iso(self.clock() - 1))
        self.cycle()
        index = self.assert_synced([1, 2, 4, 5])
        self.assertEqual(index.prs[2]['state'], 'ok')

    def race(self, close):
        self.seed(0)
        self.cycle()  # Existing baseline has none of the following PRs.
        self.clock.advance()
        self.seed(9, age=10)
        def mutate(kind, page):
            if kind == 'rest' and page == 1:
                # Page 1 has already captured #1,#2,#3. #8 jumps across the
                # boundary, leaving a duplicate #3 rather than skipping #4.
                self.api.rows[8].update(updated_at=heads.iso(self.clock() + 1), head={'sha': 'c' * 40})
                if close:
                    self.api.rows[2].update(state='closed', updated_at=heads.iso(self.clock() + 2))
                self.clock.advance(3)
                self.api.after_page = None
        self.api.after_page = mutate
        first = self.cycle()
        self.assertTrue(first['complete'])
        index = self.loaded()
        self.assertEqual(set(index.prs), set(range(1, 10)) - ({2} if close else set()))
        self.assertEqual(index.prs[8]['head_sha'], 'c' * 40)
        # Tail passes catch the move and closure in this cycle, including
        # observations newer than its initial list_started_at.
        self.cycle(240)
        expected = set(range(1, 10)) - ({2} if close else set())
        index = self.assert_synced(expected)
        self.assertEqual(index.prs[8]['head_sha'], 'c' * 40)

    def test_midscan_reorder_state_all_has_no_lost_rows(self):
        self.race(False)

    def test_midscan_close_state_all_has_no_lost_rows(self):
        self.race(True)

    def stale_baseline_race(self, close=False):
        self.seed(9)
        old = self.cycle()
        cached = Mock(pr=8, head='%040x' % 8)
        self.assertTrue(self.loaded().usable(cached))
        self.clock.advance()
        for n, row in self.api.rows.items():
            row['updated_at'] = heads.iso(self.clock() - 122 - n)
        # #8 changes from cached A to B at T-130, before the next watermark.
        self.api.rows[8]['head'] = {'sha': 'b' * 40}

        def move(kind, page):
            if kind == 'rest' and page == 1:
                self.api.rows[8].update(updated_at=heads.iso(self.clock() + 1),
                                        head={'sha': 'c' * 40},
                                        state='closed' if close else 'open')
                self.clock.advance(2)
                self.api.after_page = None
        self.api.after_page = move
        result = self.cycle()
        self.assertTrue(result['complete'], self.producer.last_error)
        self.assertGreater(result['watermark'], old['watermark'])
        self.assertFalse(self.loaded().usable(cached))
        if close:
            self.assertNotIn(8, self.loaded().prs)
        else:
            row = self.loaded().prs[8]
            self.assertEqual(row['head_sha'], 'c' * 40)
            self.assertGreater(heads.timestamp(row['updated_at']),
                               heads.timestamp(result['list_started_at']))

    def test_midscan_move_cannot_leave_cached_pre_cutoff_head_usable(self):
        self.stale_baseline_race()

    def test_midscan_closure_cannot_leave_cached_pre_cutoff_head_usable(self):
        self.stale_baseline_race(close=True)

    def test_tail_repeats_to_quiet_pass_after_rtt_margin_ages(self):
        self.seed(1)
        self.cycle()
        self.clock.advance()
        starts = []
        def update(request):
            if request['query'].get('page') == ['1']:
                starts.append(self.clock())
                if len(starts) <= 2:
                    self.api.rows[1].update(updated_at=heads.iso(self.clock() + 0.5),
                                            head={'sha': 'd' * 40})
                self.clock.advance(4)
        self.api.before = update
        result = self.cycle()
        # Four-second requests now contribute four seconds to M. The first
        # cycle must hold until that conservative boundary ages past the row.
        self.assertFalse(result['complete'])
        self.assertEqual(len(starts), 1 + heads.MAX_TAIL_PASSES)
        result = self.cycle(8)
        self.assertTrue(result['complete'], self.producer.last_error)
        self.assertEqual(len(starts), 7)  # Retry: initial, quiet tail + reread.
        self.assertEqual(self.loaded().prs[1]['head_sha'], 'd' * 40)

    def test_unsettled_tail_is_bounded_and_holds_cached_snapshot(self):
        self.seed(1)
        old = self.cycle()
        self.clock.advance()
        starts = []
        def update(request):
            if request['query'].get('page') == ['1']:
                starts.append(self.clock())
                self.api.rows[1].update(updated_at=heads.iso(self.clock() + 0.5),
                                        head={'sha': 'd' * 40})
                self.clock.advance(1)
        self.api.before = update
        result = self.cycle()
        self.assertFalse(result['complete'])
        self.assertEqual(len(starts), 1 + heads.MAX_TAIL_PASSES)
        for field in ('watermark', 'heads_observed_at', 'prs'):
            self.assertEqual(result[field], old[field])
        self.assertFalse(self.loaded().usable(Mock(pr=1, head='%040x' % 1)))
        self.assertEqual(self.producer.last_error, 'pulls tail did not settle')

    def multi_page_tail_race(self, count, page_size, burst, jump_after, close):
        self.api.page_size = page_size
        self.seed(count)
        old = self.cycle()
        target, companion = count - 1, count - 2
        cached = Mock(pr=target, head='%040x' % target)
        self.assertTrue(self.loaded().usable(cached))
        self.clock.advance(240)
        start = self.clock()
        for n, row in self.api.rows.items():
            row['updated_at'] = github_iso(start - 122 - n)
        self.api.rows[target]['head'] = {'sha': 'b' * 40}
        # The unobserved A -> B change predates the proposed watermark.
        self.assertLess(heads.timestamp(self.api.rows[target]['updated_at']), start - 122)
        passes = []
        scan = self.producer.scan_pass
        def scanning(*args):
            passes.append([])
            return scan(*args)
        def move(kind, page):
            if kind != 'rest':
                return
            passes[-1].append(page)
            if len(passes) == 1 and page == 1:
                for n, seconds in ((target, 1), (companion, 2)):
                    self.api.rows[n]['updated_at'] = github_iso(start + seconds)
                self.clock.advance(3)
            elif len(passes) == 1 and page == math.ceil(count / page_size):
                # Distinct whole seconds keep this a cursor-jump test, not a
                # split-tie test. The 400-PR case needs three tail pages.
                for n in range(1, burst + 1):
                    self.api.rows[n]['updated_at'] = github_iso(start + 3 + n)
                self.clock.advance(start + burst + 4 - self.clock())
            elif len(passes) == 2 and page == jump_after:
                self.api.rows[target].update(updated_at=github_iso(start + burst + 5),
                    head={'sha': 'c' * 40}, state='closed' if close else 'open')
                self.api.rows[companion]['updated_at'] = github_iso(start + burst + 6)
                self.clock.advance(start + burst + 7 - self.clock())
        self.api.after_page = move
        with patch.object(self.producer, 'scan_pass', side_effect=scanning), \
                patch.object(self.api.random, 'shuffle'):
            result = self.cycle()
        if not result['complete']:
            # Two jumps leave a historical overlap above the preceding
            # page's ceiling. Failing before the tail is now required.
            self.assertEqual(self.producer.last_error, 'pulls page has no ordered update boundary')
            self.assertEqual(passes, [[1, 2]])
            for field in ('watermark', 'heads_observed_at', 'prs'):
                self.assertEqual(result[field], old[field])
            self.assertFalse(self.loaded().usable(cached))
            # Finish the queued change and verify recovery on stable pages.
            self.api.after_page = None
            self.api.rows[target].update(updated_at=github_iso(self.clock()),
                head={'sha': 'c' * 40}, state='closed' if close else 'open')
            self.assertTrue(self.cycle(240)['complete'], self.producer.last_error)
            self.assertFalse(self.loaded().usable(cached))
            if close:
                self.assertNotIn(target, self.loaded().prs)
            else:
                self.assertEqual(self.loaded().prs[target]['head_sha'], 'c' * 40)
            return
        self.assertTrue(result['complete'], self.producer.last_error)
        self.assertGreater(result['watermark'], old['watermark'])
        self.assertGreater(max(passes[1]), 1)  # First tail MUST NOT certify.
        self.assertGreaterEqual(len(passes), 3)
        self.assertEqual(passes[-1], [1, 1])  # Single page plus immediate reread.
        self.assertFalse(self.loaded().usable(cached))
        if close:
            self.assertNotIn(target, self.loaded().prs)
        else:
            self.assertEqual(self.loaded().prs[target]['head_sha'], 'c' * 40)

    def test_codex_400_pr_multi_page_tail_race(self):
        self.multi_page_tail_race(400, 100, 250, 2, close=True)

    def test_neon_multi_page_midpass_head_jump(self):
        self.multi_page_tail_race(9, 3, 4, 1, close=False)

    def wall_step_closure_race(self, initial_skew, final_skew, step_at_tail=False):
        # Wall skew is local minus server. Compensating date_skew keeps the
        # server and monotonic clocks continuous through the local step.
        self.clock.now += initial_skew
        self.api.date_skew = -initial_skew
        self.api.page_size = 100
        self.seed(400)
        old = self.cycle()
        cached = Mock(pr=399, head='%040x' % 399)
        self.assertTrue(self.loaded().usable(cached))
        self.clock.advance(240)
        start = self.api.server_time()
        for n, row in self.api.rows.items():
            row['updated_at'] = github_iso(start - (n if n <= 100 else 300 + n))
        self.api.rows[399].update(head={'sha': 'b' * 40}, updated_at=github_iso(start - 130))
        self.api.rows[398]['updated_at'] = github_iso(start - 129)

        def step():
            self.clock.now += final_skew - initial_skew
            self.api.date_skew = -final_skew

        main_tip = self.producer.api.main_tip
        def tip_then_step():
            tip = main_tip()  # Anchor receipt precedes the wall-clock step.
            if not step_at_tail:
                step()
            return tip

        passes = []
        scan = self.producer.scan_pass
        def scanning(*args):
            passes.append([])
            result = scan(*args)
            if step_at_tail and len(passes) == 1:
                step()  # After pass 0, immediately before tail_started.
            return result

        def move(kind, page):
            if kind != 'rest':
                return
            passes[-1].append(page)
            if len(passes) == 1 and page == 1:
                self.clock.advance(1)
                for n in (398, 399):
                    self.api.rows[n]['updated_at'] = github_iso(start + 1)
                if not step_at_tail:
                    self.api.rows[399]['state'] = 'closed'
            elif len(passes) == 1 and page == 2:
                self.clock.advance(4 if step_at_tail else 1)
                for n in range(1, 101):
                    # The tail-step variant needs two distinct oldest rows:
                    # their later cursor overlap must not become a split tie.
                    updated = start + (min(5, 103 - n) if step_at_tail else 2)
                    self.api.rows[n]['updated_at'] = github_iso(updated)
            elif step_at_tail and len(passes) == 2 and page == 1:
                # Hide the closure ahead of the first tail's cursor as well.
                self.clock.advance(1)
                for n in (398, 399):
                    self.api.rows[n]['updated_at'] = github_iso(start + 6)
                self.api.rows[399]['state'] = 'closed'
            elif step_at_tail and len(passes) == 2 and page == 2:
                self.clock.advance(1)
                for n in range(1, 101):
                    self.api.rows[n]['updated_at'] = github_iso(start + 7)

        self.api.after_page = move
        with patch.object(self.producer.api, 'main_tip', side_effect=tip_then_step), \
                patch.object(self.producer, 'scan_pass', side_effect=scanning), \
                patch.object(self.api.random, 'shuffle'):
            result = self.cycle()
        if len(passes) == 1:
            # The historical two-row overlap can fail closed before any tail.
            self.assertFalse(result['complete'])
            self.assertEqual(self.producer.last_error, 'pulls page has no ordered update boundary')
            self.assertEqual(passes, [[1, 2]])
            for field in ('watermark', 'heads_observed_at', 'prs'):
                self.assertEqual(result[field], old[field])
            self.assertFalse(self.loaded().usable(cached))
            if step_at_tail:
                # The failed pass has not reached the queued step/closure.
                step()
                self.api.rows[399].update(state='closed',
                    updated_at=github_iso(self.api.server_time()))
            self.assertEqual(self.api.rows[399]['state'], 'closed')
            self.api.after_page = None
            self.assertTrue(self.cycle(240)['complete'], self.producer.last_error)
            self.assertNotIn(399, self.loaded().prs)
            return
        self.assertEqual(self.api.rows[399]['state'], 'closed')
        # In the old implementation forward steps yielded [1,2,1,1] and
        # complete=true with the real consumer still authorizing cached A.
        self.assertFalse(self.loaded().usable(cached), (passes, result['complete']))
        self.assertEqual(passes[0], [1, 2])
        self.assertIn(2, passes[1])
        if step_at_tail:
            self.assertIn(2, passes[2])
        if result['complete']:
            self.assertNotIn(399, self.loaded().prs)
        else:
            self.assertEqual(result['watermark'], old['watermark'])

    def test_codex_400_pr_forward_step_after_main_tip(self):
        self.wall_step_closure_race(0, 50)

    def test_neon_plus_30_step_after_main_tip(self):
        self.wall_step_closure_race(0, 30)

    def test_neon_minus_55_to_plus_55_step_after_main_tip(self):
        self.wall_step_closure_race(-55, 55)

    def test_backward_wall_step_after_main_tip_cannot_hide_closure(self):
        self.wall_step_closure_race(0, -50)

    def test_forward_wall_step_before_tail_start_cannot_hide_closure(self):
        self.wall_step_closure_race(0, 30, step_at_tail=True)

    def test_anchor_uses_monotonic_receipt_and_request_rtt(self):
        api = self.producer.api
        start = self.clock()
        self.api.before = lambda _: self.clock.advance(0.75)
        api.main_tip()
        self.assertEqual(api.anchor, (start, 0.75))  # Date truncates .75.
        self.assertEqual(api.anchor_rtt, 0.75)
        boundary = api.cutoff()
        self.assertEqual(boundary, start - 2.75)
        self.clock.now += 50
        self.api.date_skew = -50
        self.assertEqual(api.server_now(), start)
        self.assertEqual(api.cutoff(), boundary)
        self.clock.advance(4)
        self.assertEqual(api.server_now(), start + 4)
        api.main_tip()
        self.assertEqual(api.anchor, (start + 5, 5.5))
        self.assertEqual(api.cutoff(), start + 5 - 2.75)
        self.assertEqual(boundary, start - 2.75)

    def test_anchor_refresh_cannot_advance_taken_watermark_boundary(self):
        self.seed(1)
        self.api.before = lambda _: self.clock.advance(0.75)
        boundaries = []
        cutoff = self.producer.api.cutoff
        def capture():
            boundary = cutoff()
            boundaries.append(boundary)
            return boundary
        with patch.object(self.producer.api, 'cutoff', side_effect=capture):
            result = self.cycle()
        self.assertTrue(result['complete'], self.producer.last_error)
        self.assertEqual(len(boundaries), 3)  # Full, incremental, tail starts.
        self.assertLess(boundaries[1], self.producer.api.cutoff())
        self.assertEqual(heads.timestamp(result['list_started_at']), boundaries[1])
        self.assertEqual(heads.timestamp(result['watermark']), boundaries[1] - heads.OVERLAP)

    def test_response_date_anomaly_in_either_direction_holds_cycle(self):
        self.seed(1)
        for shift in (-4, 4):
            with self.subTest(date_shift=shift):
                self.api.before = None
                old = self.cycle(240)
                anchor = self.producer.api.anchor
                def anomaly(request):
                    if request['path'].endswith('/pulls'):
                        self.clock.advance(1)  # RTT + 2 = 3, less than |shift|.
                        return self.api.response([], headers={
                            'Date': formatdate(self.api.server_time() + shift, usegmt=True)})
                self.api.before = anomaly
                result = self.cycle()
                self.assertFalse(result['complete'])
                self.assertEqual(self.producer.last_error, 'API clock anomaly')
                self.assertEqual(self.producer.api.anchor, anchor)
                for key in ('watermark', 'heads_observed_at', 'prs'):
                    self.assertEqual(result[key], old[key])
                self.assertFalse(self.loaded().usable(Mock(pr=1, head='%040x' % 1)))

    def test_response_date_tolerance_includes_rtt_and_two_seconds(self):
        for shift in (-5, 5):
            with self.subTest(date_shift=shift):
                self.restart()
                self.api.before = None
                self.producer.api.main_tip()
                def jitter(_):
                    self.clock.advance(3)
                    return self.api.response({'object': {'sha': 'a' * 40}}, headers={
                        'Date': formatdate(self.api.server_time() + shift, usegmt=True)})
                self.api.before = jitter
                self.assertEqual(self.producer.api.main_tip(), 'a' * 40)
                self.assertEqual(self.producer.api.anchor_rtt, 3)
                self.assertEqual(self.producer.api.server_now(), self.api.server_time() + shift)

    def test_server_anchor_is_rebuilt_after_monotonic_reset_on_restart(self):
        self.clock.advance(1000)
        self.seed(5)
        self.config.graphql_max = 1
        self.assertFalse(self.cycle()['complete'])
        progress = deepcopy(self.producer.state.meta['full'])
        self.assertEqual(progress['cursor'], '3')
        self.assertEqual(progress['clock'], 'server-monotonic')
        self.assertEqual(self.producer.api.anchor[1], 1000)
        self.clock.now += 240
        self.clock.elapsed = 1  # New monotonic epoch, continuous server time.
        self.api.rows[1].update(state='closed', updated_at=github_iso(self.api.server_time() - 1))
        self.restart()
        self.assertIsNone(self.producer.api.anchor)
        with self.assertRaisesRegex(heads.Gap, 'not been measured'):
            self.producer.api.server_now()
        self.config.graphql_max = 20
        with patch.object(self.producer, 'scan_pass', wraps=self.producer.scan_pass) as scan:
            result = self.cycle()
        self.assertTrue(result['complete'], self.producer.last_error)
        self.assertEqual(scan.call_args_list[0].args[2], progress['cutoff'])
        self.assertEqual(self.producer.api.anchor[1], 1)
        self.assertEqual(heads.timestamp(result['watermark']), self.api.server_time() - 122)
        self.assertFalse(self.loaded().usable(Mock(pr=1, head='%040x' % 1)))

    def test_fast_clock_and_same_second_truncation_cannot_cut_tail_short(self):
        for skew in (-30, 0, -50, 50):
            with self.subTest(server_minus_local=skew):
                self.restart()  # Each case has a different steady server clock.
                self.api.before = self.api.after_page = None
                self.api.date_skew = skew
                self.api.page_size = 100
                self.seed(400)
                old = self.cycle(240)
                self.assertTrue(old['complete'], self.producer.last_error)
                # Each skew case starts at .4, so both moves truncate to the
                # SAME server second (including the zero-skew counterexample).
                self.clock.advance(math.floor(self.clock()) + 241.4 - self.clock())
                start = self.api.server_time()
                for n, row in self.api.rows.items():
                    row['updated_at'] = github_iso(start - 122 - n)
                self.api.rows[399]['head'] = {'sha': 'b' * 40}
                passes = []
                scan = self.producer.scan_pass
                def scanning(*args):
                    passes.append([])
                    return scan(*args)
                def move(kind, page):
                    if kind != 'rest':
                        return
                    passes[-1].append(page)
                    if len(passes) == 1 and page == 1:
                        for n in (398, 399):
                            self.api.rows[n]['updated_at'] = github_iso(start + 0.1)
                        self.api.rows[399]['state'] = 'closed'
                    elif len(passes) == 1 and page == 4:
                        for n in range(1, 101):
                            self.api.rows[n]['updated_at'] = github_iso(start + 0.2)
                self.api.after_page = move
                with patch.object(self.producer, 'scan_pass', side_effect=scanning), \
                        patch.object(self.api.random, 'shuffle'):
                    result = self.cycle()
                self.assertFalse(result['complete'])
                self.assertEqual(result['watermark'], old['watermark'])
                self.assertEqual(result['prs'], old['prs'])
                self.assertFalse(self.loaded().usable(Mock(pr=399, head='%040x' % 399)))
                if len(passes) == 1:
                    self.assertEqual(passes, [[1, 2]])
                    self.assertEqual(self.producer.last_error, 'pulls page has no ordered update boundary')
                    self.api.after_page = None
                    self.assertTrue(self.cycle(240)['complete'], self.producer.last_error)
                    self.assertNotIn(399, self.loaded().prs)
                    continue
                self.assertIn(2, passes[1])  # First page is too recent to stop.
                self.assertEqual(len(passes), 1 + heads.MAX_TAIL_PASSES)
                self.assertEqual(self.producer.last_error, 'pulls tail did not settle')

    def test_single_page_membership_change_requires_another_tail(self):
        for change in ('number', 'updated_at'):
            with self.subTest(change=change):
                self.api.after_page = None
                self.seed(5)
                self.assertTrue(self.cycle(240)['complete'])
                self.clock.advance(240)
                passes = []
                scan = self.producer.scan_pass
                def scanning(*args):
                    passes.append([])
                    return scan(*args)
                def move(kind, page):
                    if kind != 'rest':
                        return
                    passes[-1].append(page)
                    if len(passes) == 2 and len(passes[-1]) == 1:
                        n = 5 if change == 'number' else 1
                        self.api.rows[n].update(updated_at=github_iso(self.clock()),
                                                state='closed')
                self.api.after_page = move
                with patch.object(self.producer, 'scan_pass', side_effect=scanning):
                    result = self.cycle()
                self.assertTrue(result['complete'], self.producer.last_error)
                self.assertEqual(passes, [[1], [1, 1], [1, 1]])
                self.assertNotIn(5 if change == 'number' else 1, self.loaded().prs)

    def test_slow_clock_liveness_and_server_time_watermark(self):
        for skew in (5, -50, 50):
            with self.subTest(server_minus_local=skew):
                self.restart()
                self.api.date_skew = skew
                self.seed(3)
                # A recent newest row cannot invalidate a stable first page
                # whose oldest row crosses the boundary.
                self.api.rows[1]['updated_at'] = github_iso(self.api.server_time() - 2)
                start = self.clock()
                result = self.cycle()
                self.assertTrue(result['complete'], self.producer.last_error)
                expected = start + skew - heads.OVERLAP - 2
                self.assertEqual(heads.timestamp(result['watermark']), expected)
                self.clock.advance(240)

    def test_oldest_row_must_be_strictly_before_margin_boundary(self):
        self.seed(1)
        old = self.cycle()
        self.clock.advance(240)
        self.api.rows[1]['updated_at'] = github_iso(self.clock() - 2)
        result = self.cycle()
        self.assertFalse(result['complete'])
        self.assertEqual(result['watermark'], old['watermark'])
        self.assertTrue(self.cycle(1)['complete'])

    def test_slow_clock_single_recent_row_certifies_once_margin_ages(self):
        self.api.date_skew = 5  # Producer is five seconds slow.
        self.seed(1)
        self.assertTrue(self.cycle()['complete'])
        self.clock.advance(240)
        self.api.rows[1]['updated_at'] = github_iso(self.api.server_time() - 2)
        self.assertFalse(self.cycle()['complete'])
        # With only one row, its age must exceed M=2 seconds. This is a
        # bounded margin delay, not a persistent slow-clock liveness failure.
        self.assertTrue(self.cycle(1)['complete'], self.producer.last_error)

    def test_busy_multi_page_tail_is_bounded_even_with_stable_membership(self):
        self.api.page_size = 100
        self.seed(200)
        old = self.cycle()
        self.clock.advance(240)
        for row in self.api.rows.values():
            row['updated_at'] = github_iso(self.clock())
        with patch.object(self.api.random, 'shuffle'), \
                patch.object(self.producer, 'scan_pass', wraps=self.producer.scan_pass) as scan:
            result = self.cycle()
        self.assertFalse(result['complete'])
        self.assertEqual(scan.call_count, 1 + heads.MAX_TAIL_PASSES)
        self.assertEqual(result['watermark'], old['watermark'])
        self.assertEqual(self.producer.last_error, 'pulls tail did not settle')
        self.assertFalse(self.loaded().usable(Mock(pr=1, head='%040x' % 1)))

    def test_tail_certification_rate_at_ten_updates_per_minute(self):
        self.api.page_size = 100
        self.seed(400)
        self.assertTrue(self.cycle()['complete'])
        rng = random.Random(41)
        next_update = self.clock() + rng.expovariate(10 / 60)
        updates = 0
        def traffic(_):
            nonlocal next_update, updates
            self.clock.advance(0.25)  # 250 ms per API response.
            while next_update <= self.clock():
                updates += 1
                n = rng.randint(1, 400)
                self.api.rows[n].update(updated_at=github_iso(next_update),
                                       head={'sha': '%040x' % (400 + updates)})
                next_update += rng.expovariate(10 / 60)
        self.api.before = traffic
        cycles, certified, extra_tails, held = 120, 0, 0, 0
        start = self.clock()
        for _ in range(cycles):
            old_watermark = self.producer.state.meta['watermark']
            with patch.object(self.producer, 'scan_pass', wraps=self.producer.scan_pass) as scan:
                result = self.cycle(240)
            certified += bool(result and result['complete'])
            extra_tails += max(0, scan.call_count - 2)
            if not result or not result['complete']:
                held += 1
                self.assertEqual(self.producer.state.meta['watermark'], old_watermark)
        rate = updates / ((self.clock() - start) / 60)
        print(f'\nTail load mock: {certified}/{cycles} certified; {held} held; '
              f'{extra_tails} extra tails; {updates} updates; {rate:.2f} updates/min; '
              '400 PRs, 100/page, 250 ms/request, seed=41, skew=0 s.')
        self.assertGreaterEqual(certified, 0.95 * cycles)
        self.assertGreater(extra_tails, 0)  # Exercise traffic between the rereads.
        self.assertAlmostEqual(rate, 10, delta=0.5)

    def test_mock_update_timestamps_have_whole_second_granularity(self):
        self.api.rows[1] = pr(1, self.clock() + 0.9)
        self.assertEqual(self.api.rows[1]['updated_at'], github_iso(self.clock()))
        self.api.rows[1]['updated_at'] = heads.iso(self.clock() + 0.9)
        rows, _ = self.producer.api.pulls(1)
        self.assertEqual(rows[0]['updated_at'], github_iso(self.clock()))
        self.assertEqual(self.api.graph_row(self.api.rows[1])['updatedAt'], github_iso(self.clock()))

    def test_randomized_timestamp_ties_hold_prepopulated_baseline(self):
        self.seed(5)
        old = self.cycle()
        self.clock.advance()
        for row in self.api.rows.values():
            row.update(updated_at=heads.iso(self.clock() - 130), head={'sha': 'b' * 40})
        self.api.random.seed(0)
        result = self.cycle()
        self.assertFalse(result['complete'])
        self.assertEqual(result['watermark'], old['watermark'])
        self.assertEqual(self.producer.last_error, 'unstable timestamp tie membership')
        self.assertFalse(self.loaded().usable(Mock(pr=1, head='%040x' % 1)))

    def test_split_tie_rereads_both_pages_and_rejects_changed_membership(self):
        self.seed(5)
        old = self.cycle()
        self.clock.advance()
        # Reproduce the review's missing #1 with #2 duplicated at the split.
        pages, requests = [[4, 3, 2], [2, 5], [4, 3, 1], [2, 5]], []
        def tied(request):
            if not request['path'].endswith('/pulls'):
                return None
            page = int(request['query']['page'][0])
            requests.append(page)
            rows = [pr(n, self.clock() - 130, head={'sha': 'b' * 40})
                    for n in pages[len(requests) - 1]]
            extra = {}
            if page == 1:
                query = {k: v[0] for k, v in request['query'].items()}
                query['page'] = 2
                extra['Link'] = '<' + self.api.base + '/repositories/12345/pulls?' + urlencode(query) + '>; rel="next"'
            return self.api.response(rows, headers=extra)
        self.api.before = tied
        result = self.cycle()
        self.assertEqual(requests, [1, 2, 1, 2])
        self.assertFalse(result['complete'])
        self.assertEqual(result['watermark'], old['watermark'])
        self.assertFalse(self.loaded().usable(Mock(pr=1, head='%040x' % 1)))

    def test_stable_split_tie_membership_can_complete(self):
        self.seed(5)
        self.cycle()
        self.clock.advance()
        for row in self.api.rows.values():
            row['updated_at'] = heads.iso(self.clock() - 130)
        # A stable response is allowed; the general mock still shuffles ties.
        with patch.object(self.api.random, 'shuffle'):
            result = self.cycle()
        self.assertTrue(result['complete'], self.producer.last_error)
        self.assert_synced(range(1, 6))

    def test_full_cursor_close_and_catchup(self):
        self.seed(9)
        def mutate(kind, cursor):
            if kind == 'graphql' and cursor == '3':
                self.api.rows[1].update(state='closed', updated_at=heads.iso(self.clock() + 1))
                self.api.rows[4].update(state='closed', updated_at=heads.iso(self.clock() + 2))
                self.api.rows[10] = pr(10, self.clock() + 3)
                self.clock.advance(4)
                self.api.after_page = None
        self.api.after_page = mutate
        self.cycle()
        self.assert_synced([2, 3, 5, 6, 7, 8, 9, 10])

    def test_failed_page_holds_watermark_and_recovers(self):
        self.seed()
        old = self.cycle()
        self.clock.advance()
        for n, row in self.api.rows.items():
            row['updated_at'] = heads.iso(self.clock() - n)
        self.api.rows[8] = pr(8, self.clock() - 8)
        def fail(request):
            if request['query'].get('page') == ['2']:
                return self.api.response({'message': 'do not log bodies'}, 503)
        self.api.before = fail
        failed = self.cycle()
        self.assertFalse(failed['complete'])
        self.assertEqual(failed['watermark'], old['watermark'])
        self.assertEqual(failed['heads_observed_at'], old['heads_observed_at'])
        self.api.before = None
        self.cycle(240)
        self.assert_synced(range(1, 9))

    def test_exhausted_budget_persists_across_restart(self):
        self.seed()
        old = self.cycle()
        used = len([c for c in self.api.calls if c['path'] != '/graphql'])
        self.config.rest_max = used
        self.restart()
        failed = self.cycle(240)
        self.assertFalse(failed['complete'])
        self.assertEqual(failed['watermark'], old['watermark'])
        self.assertEqual(len([c for c in self.api.calls if c['path'] != '/graphql']), used)
        self.config.rest_max = 1000
        self.cycle(240)
        self.assert_synced(range(1, 8))

    def test_skew_holds_watermark_and_recovers(self):
        self.seed()
        old = self.cycle()
        self.api.date_skew = 61.5
        failed = self.cycle(240)
        self.assertFalse(failed['complete'])
        self.assertEqual(failed['watermark'], old['watermark'])
        self.api.date_skew = 0
        self.cycle(240)
        self.assert_synced(range(1, 8))

    def test_retry_after_and_reset_are_durable_and_not_logged(self):
        self.seed()
        old = self.cycle()
        def limited(_):
            return self.api.response({'message': 'secret-api-response'}, 429,
                                     {'Retry-After': '300', 'X-RateLimit-Remaining': '0',
                                      'X-RateLimit-Reset': str(int(self.clock() + 500))})
        self.api.before = limited
        failed = self.cycle(10)
        self.assertEqual(failed['watermark'], old['watermark'])
        self.assertNotIn('secret', self.producer.last_error)
        self.restart()
        count = len(self.api.calls)
        self.api.before = None
        self.cycle(400)
        self.assertEqual(len(self.api.calls), count)
        self.cycle(110)
        self.assert_synced(range(1, 8))

    def test_retry_after_http_date(self):
        self.api.before = lambda _: self.api.response({}, 429, {
            'Retry-After': formatdate(self.clock() + 300, usegmt=True)})
        self.cycle()
        until = self.producer.state.db.execute("SELECT until FROM backoff WHERE kind='rest'").fetchone()[0]
        self.assertGreater(until, self.clock.monotonic() + 298)

    def test_backoff_uses_monotonic_time_across_wall_jumps_and_restarts(self):
        self.api.before = lambda _: self.api.response({}, 429, {'Retry-After': '300'})
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.api.before = None
        for jump in (600, -1200, 7200):
            self.clock.now += jump
            self.restart()
            with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
                self.producer.api.main_tip()
            self.assertEqual(len(self.api.calls), 1)
        self.clock.advance(299)
        with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
            self.producer.api.main_tip()
        self.restart()
        self.clock.advance(1)
        self.producer.api.main_tip()
        self.assertEqual(len(self.api.calls), 2)

    def test_backoff_survives_monotonic_reset(self):
        self.clock.advance(200)
        self.api.before = lambda _: self.api.response({}, 429, {'Retry-After': '300'})
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.api.before = None
        self.clock.elapsed = 1
        self.restart()
        with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
            self.producer.api.main_tip()
        self.clock.advance(299)
        with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
            self.producer.api.main_tip()
        self.clock.advance(1)
        self.producer.api.main_tip()
        self.assertEqual(len(self.api.calls), 2)

    def test_absolute_throttle_deadlines_use_server_clock_at_both_skews(self):
        for skew in (-50, 50):
            for header in ('Retry-After', 'X-RateLimit-Reset', 'GraphQL'):
                with self.subTest(skew=skew, header=header):
                    self.api.date_skew = skew
                    reset = self.api.server_time() + 300
                    def limited(_):
                        if header == 'GraphQL':
                            return self.api.response({'data': {'rateLimit': {
                                'cost': 1, 'remaining': 0, 'resetAt': github_iso(reset)}},
                                'errors': [{'type': 'RATE_LIMITED'}]})
                        extra = ({'Retry-After': formatdate(reset, usegmt=True)}
                                 if header == 'Retry-After' else {
                                     'X-RateLimit-Remaining': '0', 'X-RateLimit-Reset': str(reset)})
                        return self.api.response({}, 429, extra)
                    self.api.before = limited
                    call = ((lambda: self.producer.api.graphql('id')) if header == 'GraphQL'
                            else (lambda: self.producer.api.main_tip()))
                    with self.assertRaises(heads.Gap):
                        call()
                    self.api.before = None
                    self.clock.now += 600  # Does not expire the server cooldown.
                    self.restart()
                    count = len(self.api.calls)
                    self.clock.advance(299)
                    with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
                        call()
                    self.assertEqual(len(self.api.calls), count)
                    self.clock.advance(2)
                    # Acquire directly for GraphQL; the mock has no 'id' route.
                    self.producer.state.acquire('graphql' if header == 'GraphQL' else 'rest')

    def test_legacy_wall_backoff_upgrade_quarantines_for_a_monotonic_hour(self):
        state = self.producer.state
        with state.db:
            state.db.execute('PRAGMA user_version=2')
            state.db.execute("INSERT INTO backoff VALUES ('rest',?)", (self.clock() + 300,))
        self.clock.now += 600
        self.restart()
        with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
            self.producer.api.main_tip()
        self.assertEqual(self.api.calls, [])
        self.clock.advance(3599)
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.clock.advance(1)
        self.producer.api.main_tip()

    def test_malformed_throttle_headers_always_persist_backoff(self):
        cases = ({'Retry-After': ' 300 '}, {'Retry-After': 'garbage'},
                 {'Retry-After': '-1'}, {'Date': 'garbage'},
                 {'X-RateLimit-Remaining': '0', 'X-RateLimit-Reset': 'NaN'},
                 {'X-RateLimit-Remaining': 'bad'}, {'Date': None})
        for status in (403, 429):
            for headers in cases:
                with self.subTest(status=status, headers=headers):
                    with self.producer.state.db:
                        self.producer.state.db.execute('DELETE FROM backoff')
                    def limited(_):
                        response = self.api.response({}, status, headers)
                        if headers.get('Date', '') is None:
                            response.headers.pop('Date')
                        return response
                    self.api.before = limited
                    count = len(self.api.calls)
                    with self.assertRaises(heads.Gap):
                        self.producer.api.main_tip()
                    until = self.producer.state.db.execute(
                        "SELECT until FROM backoff WHERE kind='rest'").fetchone()[0]
                    minimum = 300 if headers.get('Retry-After') == ' 300 ' else 60
                    if 'X-RateLimit-Reset' in headers:
                        minimum = 3600
                    self.assertGreaterEqual(until, self.clock.monotonic() + minimum)
                    self.restart()
                    with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
                        self.producer.api.main_tip()
                    self.assertEqual(len(self.api.calls), count + 1)

    def test_cold_boot_skew_does_not_create_future_full_checkpoint(self):
        self.seed(5)
        self.clock.now += 300  # Wall clock alone jumps, not elapsed time.
        self.api.date_skew = -300
        self.assertIsNone(self.cycle())
        self.assertIsNone(self.producer.state.meta['full'])
        self.restart()
        self.clock.now -= 300
        self.api.date_skew = 0
        self.assertTrue(self.cycle()['complete'])
        self.assert_synced(range(1, 6))

    def test_future_full_checkpoint_restarts_and_catches_closure(self):
        self.seed(6)
        state = self.producer.state
        state.meta['full'] = dict(started=self.clock() + 300, cursor='6', done=True)
        state.save({n: heads.normalized(r) for n, r in self.api.rows.items()}, 'shadow')
        self.restart()
        def close(kind, cursor):
            if kind == 'graphql' and cursor == '3':
                self.clock.advance(50)
                self.api.rows[1].update(state='closed', updated_at=heads.iso(self.clock()))
                self.clock.advance(1)
                self.api.after_page = None
        self.api.after_page = close
        result = self.cycle()
        self.assertTrue(result['complete'], self.producer.last_error)
        cursors = [c['payload']['variables']['cursor'] for c in self.api.calls
                   if c['path'] == '/graphql']
        self.assertEqual(cursors, [None, '3'])
        self.assertNotIn(1, self.loaded().prs)
        self.assertLessEqual(heads.timestamp(result['watermark']), self.clock())

    def test_six_hour_full_checkpoints_restart_from_first_cursor(self):
        self.seed(5)
        self.cycle()
        for done in (False, True):
            with self.subTest(done=done):
                state = self.producer.state
                state.meta['full'] = dict(started=self.clock() - heads.FULL_MAX_AGE - 1,
                                          cursor='3', done=done)
                state.save({99: heads.normalized(pr(99, self.clock() - 1000))}, 'shadow')
                self.restart()
                before = len(self.api.calls)
                result = self.cycle()
                self.assertTrue(result['complete'], self.producer.last_error)
                cursors = [c['payload']['variables']['cursor'] for c in self.api.calls[before:]
                           if c['path'] == '/graphql']
                self.assertEqual(cursors, [None, '3'])
                self.assert_synced(range(1, 6))

    def test_staleness_never_rejuvenated_and_failed_boot_does_not_publish(self):
        self.api.date_skew = 120
        self.assertIsNone(self.cycle())
        self.assertFalse(self.config.output_file.exists())
        self.api.date_skew = 0
        self.seed()
        old = self.cycle()
        self.api.before = lambda _: self.api.response({}, 500)
        self.cycle(240)
        self.assertEqual(self.loaded().document['heads_observed_at'], old['heads_observed_at'])
        before = self.config.output_file.read_bytes()
        self.assertIsNone(self.cycle(361))
        self.assertEqual(self.config.output_file.read_bytes(), before)
        with self.assertRaises(mirror.Hold):
            self.loaded()

    def test_daily_reconcile_and_after_four_degraded_cycles(self):
        self.seed()
        self.cycle()
        full = self.producer.state.meta['last_full']
        self.cycle(heads.FULL_INTERVAL)
        self.assertGreater(self.producer.state.meta['last_full'], full)
        self.api.before = lambda _: self.api.response({}, 500)
        for _ in range(4):
            self.cycle(240)
        self.assertEqual(self.producer.state.meta['degraded'], 4)
        start = len(self.api.calls)
        self.api.before = None
        self.cycle(240)
        self.assertTrue(any('pullRequests(' in (c['payload'] or {}).get('query', '')
                            for c in self.api.calls[start:]))
        self.assertEqual(self.producer.state.meta['degraded'], 0)

    def test_graphql_budget_resume_shadow_after_restart(self):
        self.seed(9)
        self.config.graphql_max = 1
        failed = self.cycle()
        self.assertFalse(failed['complete'])
        self.assertEqual(self.producer.state.meta['full']['cursor'], '3')
        self.assertFalse(self.producer.state.meta['baseline'])
        self.restart()
        self.config.graphql_max = 20
        self.cycle(240)
        self.assert_synced(range(1, 10))
        full_cursors = [c['payload']['variables']['cursor'] for c in self.api.calls
                        if 'pullRequests(' in (c['payload'] or {}).get('query', '')]
        self.assertEqual(full_cursors, [None, '3', '6'])

    def test_full_catchup_failure_never_swaps_shadow(self):
        self.seed(4)
        self.api.before = lambda req: self.api.response({}, 500) if req['path'].endswith('/pulls') else None
        self.cycle()
        self.assertFalse(self.producer.state.meta['baseline'])
        self.assertEqual(self.producer.state.rows('active'), {})
        self.assertTrue(self.producer.state.meta['full']['done'])
        self.api.before = None
        self.cycle(240)
        self.assert_synced(range(1, 5))

    def failed_boot_rest_tail(self):
        self.seed(6)
        # GraphQL finishes; an old REST inversion then fails the boot tail.
        def inverted(request):
            if request['path'].endswith('/pulls'):
                return self.api.response([self.api.rows[3], self.api.rows[1]])
        self.api.before = inverted
        with patch('sys.stderr', new_callable=io.StringIO):
            document = self.cycle()
        self.api.before = None
        self.assertFalse(document['complete'])
        self.assertEqual(self.producer.last_error, 'pulls page has no ordered update boundary')
        meta = deepcopy(self.producer.state.meta)
        self.assertFalse(meta['baseline'])
        self.assertEqual(meta['watermark'], 0)
        self.assertEqual(meta['last_full'], 0)
        self.assertEqual(meta['started'], meta['observed'])
        self.assertTrue(meta['full']['done'])
        self.assertEqual(meta['full']['cursor'], '6')
        self.assertEqual(self.producer.state.rows('active'), {})
        self.assertEqual(set(self.producer.state.rows('shadow')), set(range(1, 7)))
        self.restart()  # Fresh Producer/API and SQLite connection, same disk DB.
        self.assertEqual(self.producer.state.meta, meta)
        self.assertIsNone(self.producer.api.anchor)
        return meta

    def test_restart_after_failed_boot_resumes_done_checkpoint(self):
        old = self.failed_boot_rest_tail()
        self.clock.advance(3956)  # 10:01 -> 11:06:56; observation is stale.
        self.api.rows[1].update(state='closed', updated_at=github_iso(self.clock() - 30))
        self.api.rows[2].update(head={'sha': 'b' * 40}, updated_at=github_iso(self.clock() - 40))
        self.api.rows[7] = pr(7, self.clock() - 50)
        before = len(self.api.calls)
        with patch.object(self.producer, 'incremental', wraps=self.producer.incremental) as scan, \
                patch.object(heads.Config, 'from_env', return_value=self.config), \
                patch.object(heads, 'Producer', return_value=self.producer):
            self.assertEqual(heads.main(['once']), 0)
        self.producer = self.create_producer()  # once closed the connection.
        self.assertEqual(scan.call_args.args[1], old['full']['cutoff'])
        self.assertFalse(any(c['path'] == '/graphql' for c in self.api.calls[before:]))
        index = self.assert_synced(range(2, 8))
        self.assertEqual(index.prs[2]['head_sha'], 'b' * 40)
        self.assertGreater(heads.timestamp(index.document['heads_observed_at']), old['observed'])
        self.assertTrue(self.producer.state.meta['published'])
        self.assertIsNone(self.producer.state.meta['full'])

    def test_failed_once_prints_cycle_reason_before_stale_publish_failure(self):
        old = self.failed_boot_rest_tail()
        self.clock.advance(3956)
        for n, row in self.api.rows.items():
            row['updated_at'] = github_iso(self.clock() - 30 - n)
        # The same PR moves to page 2 with a newer (live) timestamp. Each
        # page is valid, but scan_pass rejects the cross-page repeat.
        def moved(request):
            if request['query'].get('page') == ['2']:
                row = deepcopy(self.api.rows[3])
                row['updated_at'] = github_iso(self.clock())
                return self.api.response([row, self.api.rows[4], self.api.rows[5]])
        self.api.before = moved
        before = len(self.api.calls)
        original = self.config.output_file.read_bytes()
        cycle_reason = 'repeated pull request moved across pages'
        publish_reason = 'head index could not be published: stale or future input timestamp'
        publish = heads.atomic_publish
        stderr = io.StringIO()
        def checked_publish(path, document):
            self.assertEqual(stderr.getvalue().splitlines(), ['heads cycle failed: ' + cycle_reason])
            self.assertFalse(document['complete'])
            self.assertEqual(heads.timestamp(document['heads_observed_at']), old['observed'])
            return publish(path, document)
        with patch.object(heads, 'atomic_publish', side_effect=checked_publish), \
                patch.object(heads.Config, 'from_env', return_value=self.config), \
                patch.object(heads, 'Producer', return_value=self.producer), \
                patch('sys.stderr', stderr):
            self.assertEqual(heads.main(['once']), 1)
        self.assertEqual(self.producer.last_error, cycle_reason)
        self.assertEqual(self.producer.publish_error, publish_reason)
        self.producer = self.create_producer()
        calls = self.api.calls[before:]
        self.assertEqual([c['path'].rsplit('/', 1)[-1] for c in calls],
                         ['main', 'main', 'pulls', 'pulls'])
        self.assertEqual(stderr.getvalue().splitlines(),
                         ['heads cycle failed: ' + cycle_reason, publish_reason])
        self.assertNotIn('offline-token', stderr.getvalue())
        self.assertEqual(self.config.output_file.read_bytes(), original)
        for field in ('watermark', 'observed', 'full'):
            self.assertEqual(self.producer.state.meta[field], old[field])
        with self.assertRaises(mirror.Hold):
            self.loaded()
        self.api.before = None
        self.assertTrue(self.cycle()['complete'])
        self.assert_synced(range(1, 7))

    def test_restart_after_failed_boot_restarts_expired_checkpoint(self):
        old = self.failed_boot_rest_tail()
        self.clock.advance(heads.FULL_MAX_AGE + 1)
        self.api.rows[1].update(state='closed', updated_at=github_iso(old['observed'] + 30))
        before = len(self.api.calls)
        with patch.object(self.producer, 'incremental', wraps=self.producer.incremental) as scan:
            self.assertTrue(self.cycle()['complete'])
        cursors = [c['payload']['variables']['cursor'] for c in self.api.calls[before:]
                   if c['path'] == '/graphql']
        self.assertEqual(cursors, [None, '4'])
        self.assertGreater(scan.call_args.args[1], old['full']['cutoff'])
        self.assert_synced(range(2, 7))

    def test_restart_with_stale_baseline_reconciles_at_consumer_freshness_limit(self):
        for age in (60, 600, 900):
            with self.subTest(max_age=age), patch.dict(os.environ, {'OMA_HEAD_INDEX_MAX_AGE': str(age)}):
                self.seed(3)
                self.assertTrue(self.cycle()['complete'])
                self.clock.advance(age)
                self.restart()
                before = len(self.api.calls)
                self.assertTrue(self.cycle()['complete'])
                self.assertFalse(any(c['path'] == '/graphql' for c in self.api.calls[before:]))
                self.clock.advance(age + 1)
                self.restart()
                # An old row missing from the baseline requires a full scan;
                # it is older than the incremental watermark coverage.
                self.api.rows[99] = pr(99, self.clock() - 10000)
                before = len(self.api.calls)
                self.assertTrue(self.cycle()['complete'])
                self.assertTrue(any(c['path'] == '/graphql' for c in self.api.calls[before:]))
                self.assert_synced([1, 2, 3, 99])

    def test_restart_without_successful_publication_reconciles_even_if_scan_is_fresh(self):
        self.seed(3)
        with patch.object(heads, 'atomic_publish', side_effect=heads.Gap('head index exceeds 32 MB')), \
                patch('sys.stderr', new_callable=io.StringIO) as stderr:
            self.assertIsNone(self.cycle())
        self.assertIn('head index could not be published: head index exceeds 32 MB', stderr.getvalue())
        self.assertTrue(self.producer.state.meta['baseline'])
        self.assertIsNone(self.producer.state.meta['full'])
        self.assertFalse(self.config.output_file.exists())
        self.restart()
        self.api.rows[99] = pr(99, self.clock() - 10000)
        before = len(self.api.calls)
        self.assertTrue(self.cycle(240)['complete'])
        self.assertTrue(any(c['path'] == '/graphql' for c in self.api.calls[before:]))
        self.assert_synced([1, 2, 3, 99])
        self.restart()
        self.assertTrue(self.producer.state.meta['published'])

    def test_restart_reconciles_when_consumer_clock_expires_observation(self):
        self.api.date_skew = -50
        self.seed(3)
        self.assertTrue(self.cycle()['complete'])
        self.clock.advance(551)  # API age 551, consumer age 601.
        self.restart()
        before = len(self.api.calls)
        self.assertTrue(self.cycle()['complete'])
        self.assertTrue(any(c['path'] == '/graphql' for c in self.api.calls[before:]))
        self.assert_synced([1, 2, 3])

    def test_stale_observations_rejected_even_after_successful_scan(self):
        self.seed(3)
        publish = heads.atomic_publish
        def delayed_publish(path, document):
            self.assertTrue(document['complete'])
            self.clock.advance(601)
            return publish(path, document)
        with patch.object(heads, 'atomic_publish', side_effect=delayed_publish), \
                patch('sys.stderr', new_callable=io.StringIO) as stderr:
            self.assertIsNone(self.cycle())
        self.assertEqual(stderr.getvalue().splitlines(),
                         ['head index could not be published: stale or future input timestamp'])
        self.assertFalse(self.config.output_file.exists())
        self.restart()
        self.assertFalse(self.producer.state.meta['published'])
        self.assertGreater(self.clock() - self.producer.state.meta['observed'], 600)
        before = len(self.api.calls)
        self.assertTrue(self.cycle()['complete'])
        self.assertTrue(any(c['path'] == '/graphql' for c in self.api.calls[before:]))
        self.assert_synced([1, 2, 3])

    def test_legacy_state_without_publication_marker_reconciles_once(self):
        self.seed(3)
        self.assertTrue(self.cycle()['complete'])
        self.producer.state.meta.pop('published', None)
        self.producer.state.save()
        self.restart()
        before = len(self.api.calls)
        self.assertTrue(self.cycle(240)['complete'])
        self.assertTrue(any(c['path'] == '/graphql' for c in self.api.calls[before:]))
        self.restart()
        before = len(self.api.calls)
        self.assertTrue(self.cycle(240)['complete'])
        self.assertFalse(any(c['path'] == '/graphql' for c in self.api.calls[before:]))

    def test_cycle_hold_reason_is_printed_before_publication(self):
        self.seed(3)
        self.assertTrue(self.cycle()['complete'])
        reason = 'invalid head index maximum age'
        stderr = io.StringIO()
        publish = heads.atomic_publish
        def checked_publish(path, document):
            self.assertEqual(stderr.getvalue().splitlines(), ['heads cycle failed: ' + reason])
            return publish(path, document)
        with patch.object(self.producer, 'incremental', side_effect=mirror.Hold(reason)), \
                patch.object(heads, 'atomic_publish', side_effect=checked_publish), \
                patch('sys.stderr', stderr):
            self.assertFalse(self.cycle(240)['complete'])
        self.assertEqual(self.producer.last_error, reason)
        self.assertEqual(stderr.getvalue().splitlines(), ['heads cycle failed: ' + reason])

    def test_graphql_reported_cost_and_reset(self):
        self.seed(9)
        self.api.rate_cost = 3
        self.config.graphql_max = 3
        self.cycle()
        used = self.producer.state.db.execute("SELECT sum(cost) FROM budget WHERE kind='graphql'").fetchone()[0]
        self.assertEqual(used, 3)
        self.assertEqual(sum(c['path'] == '/graphql' for c in self.api.calls), 1)
        self.config.graphql_max = 100
        def response(request):
            if request['path'] == '/graphql':
                return self.api.response({'data': {'rateLimit': {'cost': 1, 'remaining': 0,
                                         'resetAt': heads.iso(self.clock() + 700)}},
                                          'errors': [{'type': 'RATE_LIMITED'}]})
        self.api.before = response
        self.cycle(240)
        count = len(self.api.calls)
        self.api.before = None
        self.cycle(240)
        self.assertEqual(len(self.api.calls), count + 1)  # Main ref uses separate REST budget.
        self.cycle(461)
        self.assert_synced(range(1, 10))

    def test_rolling_rest_budget_never_exceeds_1000_and_no_git(self):
        self.config.rest_max = 1000
        self.api.page_size = 100
        for _ in range(1100):
            try:
                self.producer.api.main_tip()
            except heads.Gap:
                pass
        self.assertEqual(len(self.api.calls), 1000)
        self.restart()
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.clock.advance(3599)
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.clock.advance(1)
        self.producer.api.main_tip()
        self.assertEqual(len(self.api.calls), 1001)
        self.no_process.target.Popen.assert_not_called()

    def test_wall_clock_jumps_and_restarts_cannot_erase_rest_budget(self):
        self.config.rest_max = 1000
        for _ in range(1000):
            self.producer.api.main_tip()
        original = list(self.producer.state.db.execute('SELECT * FROM budget'))
        for jump in (7200, -7200, -7200, 14400, -7200):
            self.clock.now += jump
            self.restart()
            with self.assertRaisesRegex(heads.Gap, 'hourly API budget exhausted'):
                self.producer.api.main_tip()
            self.assertEqual(list(self.producer.state.db.execute('SELECT * FROM budget')), original)
        self.assertEqual(len(self.api.calls), 1000)
        self.clock.advance(3599)
        self.restart()
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.clock.advance(1)
        self.producer.api.main_tip()
        self.assertEqual(len(self.api.calls), 1001)

    def test_monotonic_reset_retains_budget_until_another_hour(self):
        self.config.rest_max = 1
        self.clock.advance(200)
        self.producer.api.main_tip()
        self.clock.elapsed = 1  # Simulated reboot with a lower monotonic clock.
        self.restart()
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.clock.advance(3599)
        with self.assertRaises(heads.Gap):
            self.producer.api.main_tip()
        self.clock.advance(1)
        self.producer.api.main_tip()
        self.assertEqual(len(self.api.calls), 2)

    def test_wall_time_ledger_upgrade_preserves_existing_allowance(self):
        self.config.rest_max = 1
        state = self.producer.state
        with state.db:
            state.db.execute('DELETE FROM budget_clock')
            state.db.execute("INSERT INTO budget(kind,at,cost) VALUES ('rest',?,1)", (self.clock(),))
        self.clock.now += 7200
        self.restart()
        with self.assertRaisesRegex(heads.Gap, 'hourly API budget exhausted'):
            self.producer.api.main_tip()
        self.clock.now -= 7200
        self.clock.advance(3600)
        self.producer.api.main_tip()
        self.assertEqual(len(self.api.calls), 1)

    def test_legacy_future_receipts_recover_after_one_monotonic_hour(self):
        self.config.rest_max = 2
        with self.producer.state.db:
            self.producer.state.db.executemany(
                "INSERT INTO budget(kind,at,cost) VALUES ('rest',?,1)",
                [(self.clock() - 86400,), (self.clock() + 86400,)])
        with self.assertRaisesRegex(heads.Gap, 'hourly API budget exhausted'):
            self.producer.api.main_tip()
        self.restart()
        self.clock.advance(3600)
        self.producer.api.main_tip()
        self.assertEqual(len(self.api.calls), 1)

    def test_bad_pagination_does_not_advance_watermark(self):
        self.seed()
        old = self.cycle()
        self.api.before = lambda req: self.api.response([pr(1, self.clock())], headers={
            'Link': '<https://foreign.invalid/steal>; rel="next"'}) if req['path'].endswith('/pulls') else None
        result = self.cycle(240)
        self.assertFalse(result['complete'])
        self.assertEqual(result['watermark'], old['watermark'])

    def test_canonical_pagination_requires_same_origin_and_query(self):
        params = dict(state='all', sort='updated', direction='desc', per_page=100, page=2)
        for path in ('/repos/example/project/pulls', '/repositories/12345/pulls'):
            with self.subTest(valid=path):
                link = self.api.base + path + '?' + urlencode(params)
                self.api.before = lambda _: self.api.response([pr(1, self.clock() - 1)],
                    headers={'Link': '<' + link + '>; rel="next"'})
                self.assertEqual(self.producer.api.pulls(1)[1], 2)
        links = [
            'https://foreign.invalid/repositories/12345/pulls?' + urlencode(params),
            self.api.base + '/repositories/not-a-number/pulls?' + urlencode(params),
            self.api.base + '/repositories/12345/pulls?' + urlencode({**params, 'state': 'open'}),
            self.api.base + '/repositories/12345/pulls?' + urlencode({**params, 'page': 3}),
            self.api.base + '/repositories/12345/pulls?' + urlencode(params) + '&state=all',
            self.api.base + '/repositories/12345/pulls?' + urlencode(params) + '&since=',
            self.api.base + '/repositories/12345/pulls?' + urlencode(params) + '#fragment',
        ]
        for link in links:
            with self.subTest(invalid=link):
                self.api.before = lambda _: self.api.response([pr(1, self.clock() - 1)],
                    headers={'Link': '<' + link + '>; rel="next"'})
                with self.assertRaisesRegex(heads.Gap, 'invalid pagination link'):
                    self.producer.api.pulls(1)

    def test_corrupt_state_quarantined_and_budget_cools_down(self):
        self.seed()
        self.cycle()
        self.producer.state.close()
        self.config.state.write_bytes(b'this is not SQLite')
        self.producer = self.create_producer()
        self.assertFalse(self.producer.state.meta['baseline'])
        self.assertTrue(list(self.root.glob('state.sqlite.damaged.*')))
        before = len(self.api.calls)
        self.clock.now += 7200  # No Date check has occurred on this damaged-state boot.
        self.restart()
        self.assertIsNone(self.cycle())
        self.assertEqual(before, len(self.api.calls))
        self.cycle(3601)
        self.assert_synced(range(1, 8))

    def test_atomic_write_size_guard_and_interrupted_replace(self):
        self.seed()
        original = self.cycle()
        before = self.config.output_file.read_bytes()
        enlarged = deepcopy(original)
        enlarged['prs'][0]['author'] = 'x' * heads.MAX_BYTES
        with self.assertRaisesRegex(heads.Gap, '32 MB'):
            heads.atomic_publish(self.config.output_file, enlarged)
        self.assertEqual(self.config.output_file.read_bytes(), before)
        with patch.object(heads.os, 'replace', side_effect=OSError('simulated crash')):
            with self.assertRaises(OSError):
                heads.atomic_publish(self.config.output_file, original)
        self.assertEqual(self.config.output_file.read_bytes(), before)
        self.assertFalse(list(self.config.out.glob('.heads.json.*')))
        with patch.object(heads.os, 'fsync', wraps=os.fsync) as fsync:
            heads.atomic_publish(self.config.output_file, original)
        self.assertEqual(fsync.call_count, 2)

    def test_atomic_prepublication_consumer_rejects_invalid_row(self):
        self.seed()
        document = self.cycle()
        before = self.config.output_file.read_bytes()
        document['prs'][0]['head_sha'] = 'bad-head'
        with self.assertRaises(mirror.Hold):
            heads.atomic_publish(self.config.output_file, document)
        self.assertEqual(self.config.output_file.read_bytes(), before)

    def test_exclusive_lock_and_once_command(self):
        with heads.locked(self.config.state):
            with self.assertRaises(heads.Gap):
                with heads.locked(self.config.state):
                    self.fail('second lock holder')
        with patch.object(heads.Config, 'from_env', return_value=self.config), \
                patch.object(heads, 'Producer', return_value=self.producer):
            self.assertEqual(heads.main(['once']), 0)
        self.producer = self.create_producer()  # CLI closes its SQLite connection.

    def test_local_clock_rollback_does_not_publish_bad_order(self):
        self.seed()
        self.cycle()
        before = self.config.output_file.read_bytes()
        self.clock.advance(-100)
        self.assertIsNone(self.cycle())
        self.assertEqual(self.config.output_file.read_bytes(), before)

    def test_incremental_uses_both_watermark_and_scan_overlaps(self):
        self.clock.now = float(int(self.clock.now))  # Exact equality at the cutoff.
        self.seed(0)
        first = self.cycle()
        cutoff = heads.timestamp(first['watermark']) - 120
        self.api.page_size = 1
        self.api.rows = {1: pr(1, cutoff + 1), 2: pr(2, cutoff), 3: pr(3, cutoff - 1),
                         4: pr(4, cutoff - 2)}
        self.cycle(240)
        self.assert_synced([1, 2, 3])
        self.assertNotIn(4, self.loaded().prs)

    def test_logically_damaged_checkpoint_forces_new_baseline(self):
        self.seed()
        self.cycle()
        self.producer.state.meta['full'] = {'done': False}
        self.producer.state.save()
        self.restart()
        self.assertFalse(self.producer.state.meta['baseline'])
        self.assertIsNone(self.producer.state.meta['full'])

    def test_missing_date_header_is_a_gap(self):
        self.seed()
        before = self.cycle()
        self.api.before = lambda _: heads.Response(200, {}, b'{}')
        after = self.cycle(240)
        self.assertFalse(after['complete'])
        self.assertEqual(after['watermark'], before['watermark'])

    def test_newest_duplicate_observation_wins(self):
        rows, observations = {}, {}
        fresh = pr(1, self.clock(), head={'sha': 'e' * 40})
        stale = pr(1, self.clock() - 1, state='closed')
        self.producer.apply_rest(rows, observations, fresh)
        self.producer.apply_rest(rows, observations, stale)
        self.assertEqual(rows[1]['head_sha'], 'e' * 40)
        closed = pr(1, self.clock() + 1, state='closed')
        self.producer.apply_rest(rows, observations, closed)
        self.producer.apply_rest(rows, observations, fresh)
        self.assertNotIn(1, rows)

    def test_captured_pages_preserve_payload_times_and_closed_members(self):
        for name in ('page.json', 'p50.json', 'p1500.json'):
            with self.subTest(capture=name):
                raw = captured_pulls(name)
                times = [heads.timestamp(r['updated_at']) for r in raw]
                self.assertEqual(times, sorted(times, reverse=True))
                rows = {r['number']: heads.normalized(pr(r['number'], times[-1] - 1))
                        for r in raw}
                observations = {}
                with patch.object(self.producer.api, 'pulls', return_value=(raw, None)):
                    page, updates, next_page, ordered = self.producer.read_page(
                        rows, observations, 1, times[0] + 10)
                self.assertEqual((page, updates, next_page, ordered), (raw, times, None, times))
                self.assertEqual(observations, {r['number']: t for r, t in zip(raw, times)})
                self.assertEqual(set(rows), {r['number'] for r in raw
                                            if r['state'] == 'open' and r['merged_at'] is None})

    def test_captured_live_inversions_apply_and_certify_single_page_tail(self):
        self.clock.now = heads.timestamp('2026-12-23T10:11:47Z')
        self.api.page_size = 100
        for state in ('open', 'closed', 'merged'):
            with self.subTest(state=state):
                raw = captured_pulls()
                # Payload updates at their old index positions, including the
                # last row. The final spike must not become the oldest boundary.
                moved = (raw[35], raw[-1])
                for row in moved:
                    row.update(state='closed' if state == 'closed' else 'open',
                               updated_at=github_iso(self.clock()),
                               merged_at=github_iso(self.clock()) if state == 'merged' else None,
                               head={'sha': 'b' * 40})
                self.api.rows = {r['number']: r for r in raw}
                self.api.before = lambda req: (self.api.response(raw)
                    if req['path'].endswith('/pulls') else None)
                before = len(self.api.calls)
                with patch.object(self.producer, 'scan_pass', wraps=self.producer.scan_pass) as scan:
                    result = self.cycle()
                self.assertTrue(result['complete'], self.producer.last_error)
                self.assertEqual(scan.call_count, 2)
                pulls = [c for c in self.api.calls[before:] if c['path'].endswith('/pulls')]
                self.assertEqual([c['query']['page'] for c in pulls], [['1'], ['1'], ['1']])
                index = self.loaded()
                for row in moved:
                    if state == 'open':
                        self.assertEqual(index.prs[row['number']]['head_sha'], 'b' * 40)
                    else:
                        self.assertNotIn(row['number'], index.prs)

    def test_recent_spikes_do_not_reset_ordered_boundary(self):
        raw = captured_pulls()[:5]
        boundary = heads.timestamp(raw[0]['updated_at']) + 10
        offsets = (-20, 0, 1, -30, 2)
        for row, offset in zip(raw, offsets):
            row['updated_at'] = github_iso(boundary + offset)
        rows, observations = {}, {}
        with patch.object(self.producer.api, 'pulls', return_value=(raw, None)):
            page, updates, _, ordered = self.producer.read_page(rows, observations, 1, boundary)
        self.assertEqual(page, raw)
        self.assertEqual(updates, [boundary + t for t in offsets])
        self.assertEqual(ordered, [boundary - 20, boundary - 30])
        self.assertEqual(set(observations), {r['number'] for r in raw})

    def test_historical_inversion_behind_recent_spike_is_still_a_gap(self):
        raw = captured_pulls()[:4]
        boundary = heads.timestamp(raw[0]['updated_at']) + 10
        for row, offset in zip(raw, (-20, -120, 0, -60)):
            row['updated_at'] = github_iso(boundary + offset)
        with patch.object(self.producer.api, 'pulls', return_value=(raw, None)), \
                patch('sys.stderr', new_callable=io.StringIO) as stderr:
            with self.assertRaisesRegex(heads.Gap, 'no ordered update boundary'):
                self.producer.read_page({}, {}, 50, boundary)
        diagnostic = json.loads(stderr.getvalue().split(': ', 1)[1])
        self.assertEqual(diagnostic, {'page': 50, 'rows': [[r['number'], r['updated_at']] for r in raw]})

    def test_inversion_uses_current_pass_start_not_older_coverage_cutoff(self):
        for tail in (False, True):
            with self.subTest(tail=tail):
                raw = captured_pulls()[:3]
                boundary = heads.timestamp(raw[0]['updated_at']) + 10
                for row, offset in zip(raw, (-60, -120, -30)):
                    row['updated_at'] = github_iso(boundary + offset)
                pages = [(raw, None)]
                if tail:
                    pages.insert(0, (sorted(raw, key=lambda r: r['updated_at'], reverse=True), None))
                # The spike is newer than the coverage cutoff but older than
                # this pass's start. Neither the initial nor tail pass accepts it.
                first_boundary = boundary - 50 if tail else boundary
                with patch.object(self.producer.api, 'pulls', side_effect=pages), \
                        patch.object(self.producer.api, 'cutoff', return_value=boundary), \
                        patch('sys.stderr', new_callable=io.StringIO):
                    with self.assertRaisesRegex(heads.Gap, 'no ordered update boundary'):
                        self.producer.incremental({}, boundary - 200, first_boundary)

    def test_recent_last_row_does_not_hide_split_tie_rereads(self):
        for stable in (False, True):
            with self.subTest(stable=stable):
                raw = captured_pulls()[:6]
                boundary = heads.timestamp(raw[0]['updated_at']) + 10
                for row, offset in zip(raw, (-10, -20, 0, -20, -30, -20)):
                    row['updated_at'] = github_iso(boundary + offset)
                left, right = raw[:3], raw[3:5]
                reread = right if stable else [raw[5], raw[4]]
                pages = [(left, 2), (right, None), (left, 2), (reread, None)]
                with patch.object(self.producer.api, 'pulls', side_effect=pages) as pulls:
                    if stable:
                        page, _, oldest, _ = self.producer.scan_pass({}, {}, boundary - 100, boundary)
                        self.assertEqual((page, oldest), (2, boundary - 30))
                    else:
                        with self.assertRaisesRegex(heads.Gap, 'unstable timestamp tie membership'):
                            self.producer.scan_pass({}, {}, boundary - 100, boundary)
                self.assertEqual([c.args[0] for c in pulls.call_args_list], [1, 2, 1, 2])

    def leading_spike_closure_race(self, page_size, trailing_spike):
        # Codex: boundary 100, 98 rows at 90, A at 80, R at 100.
        # Neon: boundary 1000, page ending at 950, next begins [1005, 950].
        self.api.page_size = page_size
        filler_count = page_size - (2 if trailing_spike else 1)
        a, r, d, c, older = 1001, 1002, 1003, 1004, 1005
        numbers = list(range(1, filler_count + 1)) + [a, d, c, older]
        if trailing_spike:
            numbers.append(r)
        self.api.rows = {n: pr(n, self.clock() - 1000 - n) for n in numbers}
        before = self.cycle()
        self.assertTrue(before['complete'], self.producer.last_error)
        self.clock.advance(240)
        boundary = self.clock() - heads.TIMESTAMP_MARGIN
        tied = boundary - (20 if trailing_spike else 50)
        fillers = [pr(n, boundary - 10) for n in range(1, filler_count + 1)]
        first = fillers + [pr(a, tied)]
        moved = pr(a, boundary + (1 if trailing_spike else 5))
        tail = [moved] + fillers
        if trailing_spike:
            first.append(pr(r, boundary))
            tail.insert(1, pr(r, boundary))
        second = [moved, pr(c, tied), pr(older, tied - 10)]
        closed = pr(d, tied, state='closed')
        self.assertEqual(len(first), page_size)
        self.assertEqual(len(tail), page_size)
        calls = []

        def pulls(page):
            calls.append(page)
            if len(calls) == 1:
                self.assertEqual(page, 1)
                return deepcopy(first), 2
            if len(calls) == 2:
                self.assertEqual(page, 2)
                # The historical order A,[R,]D,C becomes D,[R,]A,C.
                # D closes in the skipped offset while A's payload spikes.
                return deepcopy(second), None
            if page == 1:
                # A stable one-page tail crosses the boundary above D.
                return deepcopy(tail), 2
            return [closed, pr(c, tied), pr(older, tied - 10)], None

        with patch.object(self.producer.api, 'pulls', side_effect=pulls):
            result = self.cycle()
        if result['complete']:
            self.assertNotIn(d, self.loaded().prs, 'certified a skipped historical closure')
        else:
            self.assertIsNotNone(self.producer.last_error)
            self.assertEqual(result['watermark'], before['watermark'])
            self.assertFalse(self.loaded().usable(Mock(pr=d, head='%040x' % d)))

    def test_codex_100_row_leading_spike_cannot_hide_split_tie_closure(self):
        self.leading_spike_closure_race(100, trailing_spike=True)

    def test_neon_cross_page_leading_spike_cannot_hide_closure(self):
        self.leading_spike_closure_race(3, trailing_spike=False)

    def test_leading_spike_uses_first_in_order_row_for_split_tie_rereads(self):
        for stable in (False, True):
            with self.subTest(stable=stable):
                first = [pr(1, 990), pr(2, 980)]
                left = [pr(3, 1005), pr(4, 970), pr(5, 950)]
                right = [pr(6, 1006), pr(7, 950), pr(8, 940)]
                reread = right if stable else [pr(6, 1006), pr(9, 950), pr(8, 940)]
                pages = [(first, 2), (left, 3), (right, None),
                         (left, 3), (reread, None)]
                rows = {}
                with patch.object(self.producer.api, 'pulls', side_effect=pages) as pulls:
                    if stable:
                        page, _, oldest, _ = self.producer.scan_pass(rows, {}, 900, 1000)
                        self.assertEqual((page, oldest), (3, 940))
                        self.assertEqual(set(rows), set(range(1, 9)))
                    else:
                        with self.assertRaisesRegex(heads.Gap, 'unstable timestamp tie membership'):
                            self.producer.scan_pass(rows, {}, 900, 1000)
                self.assertEqual([c.args[0] for c in pulls.call_args_list], [1, 2, 3, 2, 3])

    def test_cross_page_leading_spike_cannot_hide_historical_disorder(self):
        pages = [([pr(1, 950)], 2), ([pr(2, 1005), pr(3, 980), pr(4, 940)], None)]
        with patch.object(self.producer.api, 'pulls', side_effect=pages), \
                patch('sys.stderr', new_callable=io.StringIO) as stderr:
            with self.assertRaisesRegex(heads.Gap, 'no ordered update boundary'):
                self.producer.scan_pass({}, {}, 900, 1000)
        self.assertEqual(json.loads(stderr.getvalue().split(': ', 1)[1])['page'], 2)

    def test_nonempty_page_with_only_cross_page_spikes_is_a_gap(self):
        pages = [([pr(1, 950)], 2), ([pr(2, 1005), pr(3, 1000)], None)]
        with patch.object(self.producer.api, 'pulls', side_effect=pages), \
                patch('sys.stderr', new_callable=io.StringIO):
            with self.assertRaisesRegex(heads.Gap, 'no ordered update boundary'):
                self.producer.scan_pass({}, {}, 900, 1000)

    def test_repeated_pr_with_new_timestamp_is_detected_across_pages(self):
        for later_page in (2, 3):
            with self.subTest(later_page=later_page):
                pages = [([pr(1, 900), pr(2, 850)], 2)]
                if later_page == 3:
                    pages.append(([pr(3, 800), pr(4, 750)], 3))
                pages.append(([pr(1, 1005), pr(5, 700)], None))
                with patch.object(self.producer.api, 'pulls', side_effect=pages):
                    with self.assertRaises(heads.Gap):
                        self.producer.scan_pass({}, {}, 600, 1000)

    def test_growing_anchor_rtt_cannot_relax_tail_inversion_boundary(self):
        for during_reread in (False, True):
            with self.subTest(during_reread=during_reread):
                self.producer.api.anchor = (1002, self.clock.monotonic())
                self.producer.api.anchor_rtt = 0
                boundary = self.producer.api.cutoff()
                self.assertEqual(boundary, 1000)
                ordered = [pr(1, 990), pr(2, 970), pr(3, 940)]
                inverted = [pr(1, 990), pr(3, 940), pr(2, 970)]
                calls = []

                def pulls(page):
                    calls.append(page)
                    # The refreshed anchor's larger RTT drops cutoff to 900.
                    self.producer.api.anchor_rtt = 100
                    return (inverted if len(calls) >= (3 if during_reread else 2)
                            else ordered), None

                with patch.object(self.producer.api, 'pulls', side_effect=pulls), \
                        patch('sys.stderr', new_callable=io.StringIO):
                    with self.assertRaisesRegex(heads.Gap, 'no ordered update boundary'):
                        self.producer.incremental({}, 800, boundary)
                self.assertEqual(self.producer.api.cutoff(), 900)
                self.assertEqual(calls, [1] * (3 if during_reread else 2))

    def test_read_page_rejects_bad_rows_and_logs_only_safe_fields(self):
        for change in ('historical', 'null', 'missing', 'invalid', 'duplicate',
                       'number', 'state', 'nonobject'):
            with self.subTest(change=change):
                raw = captured_pulls()
                boundary = heads.timestamp(raw[0]['updated_at']) + 10
                if change == 'historical':
                    raw[1], raw[-1] = raw[-1], raw[1]
                elif change == 'null':
                    raw[1]['updated_at'] = None
                elif change == 'missing':
                    del raw[1]['updated_at']
                elif change == 'invalid':
                    raw[1]['updated_at'] = 'offline-token\nprivate body'
                elif change == 'duplicate':
                    raw[-1]['number'] = raw[0]['number']
                elif change == 'number':
                    raw[1]['number'] = 'offline-token'
                elif change == 'state':
                    raw[0]['state'] = 'unknown'
                else:
                    raw[1] = None
                raw[0].update(body='private body', token='offline-token')
                with patch.object(self.producer.api, 'pulls', return_value=(raw, None)), \
                        patch('sys.stderr', new_callable=io.StringIO) as stderr:
                    with self.assertRaises(heads.Gap):
                        self.producer.read_page({}, {}, 50, boundary)
                log = stderr.getvalue()
                self.assertNotIn('private body', log)
                self.assertNotIn('offline-token', log)
                diagnostic = json.loads(log.split(': ', 1)[1])
                self.assertEqual(diagnostic['page'], 50)
                self.assertEqual(len(diagnostic['rows']), len(raw))
                self.assertTrue(all(len(pair) == 2 for pair in diagnostic['rows']))

    def test_read_page_request_gap_logs_unavailable_rows(self):
        with patch.object(self.producer.api, 'pulls', side_effect=heads.Gap('API backoff active')), \
                patch('sys.stderr', new_callable=io.StringIO) as stderr:
            with self.assertRaisesRegex(heads.Gap, 'API backoff active'):
                self.producer.read_page({}, {}, 50, self.clock())
        self.assertEqual(json.loads(stderr.getvalue().split(': ', 1)[1]), {'page': 50, 'rows': None})

    def test_stale_payload_does_not_replace_page_times_with_observations(self):
        raw = captured_pulls('p50.json')
        boundary = heads.timestamp(raw[0]['updated_at']) + 10
        n = raw[20]['number']
        rows = {n: heads.normalized(pr(n, boundary + 10, head={'sha': 'c' * 40}))}
        observations = {raw[40]['number']: boundary + 20}
        with patch.object(self.producer.api, 'pulls', return_value=(raw, None)):
            _, updates, _, ordered = self.producer.read_page(rows, observations, 50, boundary)
        self.assertEqual(updates, [heads.timestamp(r['updated_at']) for r in raw])
        self.assertEqual(ordered, updates)
        self.assertEqual(rows[n]['head_sha'], 'c' * 40)
        self.assertEqual(observations[raw[40]['number']], boundary + 20)

    def test_55k_baseline_fits_consumer_and_uses_separate_budgets(self):
        self.seed(55_000)
        self.api.page_size = 100
        self.producer.api.transport = self.api
        document = self.cycle()
        self.assertTrue(document['complete'])
        self.assertEqual(len(self.loaded().prs), 55_000)
        self.assertLess(self.config.output_file.stat().st_size, heads.MAX_BYTES)
        rest = sum(c['path'] != '/graphql' for c in self.api.calls)
        graphql = sum(c['path'] == '/graphql' for c in self.api.calls)
        self.assertEqual((rest, graphql), (5, 550))
        usage = dict(self.producer.state.db.execute('SELECT kind,sum(cost) FROM budget GROUP BY kind'))
        self.assertEqual(usage, {'rest': 5, 'graphql': 550})
        # The same daily reconcile fits after the rolling-hour receipts expire.
        before = len(self.api.calls)
        self.assertTrue(self.cycle(heads.FULL_INTERVAL)['complete'])
        self.assertEqual(sum(c['path'] == '/graphql' for c in self.api.calls[before:]), 550)
        usage = dict(self.producer.state.db.execute('SELECT kind,sum(cost) FROM budget GROUP BY kind'))
        self.assertEqual(usage, {'rest': 5, 'graphql': 550})

    def test_run_holds_lock_across_ticks_and_waits_for_interval(self):
        def cycle():
            with self.assertRaises(heads.Gap):
                with heads.locked(self.config.state):
                    self.fail('run released its lock')
            return {'complete': True}
        producer = Mock(last_error=None)
        producer.cycle.side_effect = cycle
        stop = Mock()
        stop.is_set.side_effect = [False, False, True]
        with patch.object(heads.Config, 'from_env', return_value=self.config), \
                patch.object(heads, 'Producer', return_value=producer), \
                patch.object(heads.threading, 'Event', return_value=stop), \
                patch.object(heads.signal, 'signal'), \
                patch.object(heads.time, 'monotonic', side_effect=[10, 11, 20, 22]):
            self.assertEqual(heads.main(['run']), 0)
        self.assertEqual([c.args[0] for c in stop.wait.call_args_list], [239, 238])
        self.assertEqual(producer.cycle.call_count, 2)
        producer.state.close.assert_called_once()

    def test_empty_and_populated_output_use_real_publisher_schema(self):
        for count in (0, 4):
            with self.subTest(rows=count):
                self.seed(count)
                self.producer.state.begin_full(self.clock() - 2, self.clock() - 122)
                document = self.cycle(240)
                self.assertTrue(document['complete'])
                index = mirror.HeadIndex(document)
                self.assertEqual(len(index.prs), count)
                for row in index.prs.values():
                    self.assertEqual(set(row), set(heads.ROW_FIELDS))
                    self.assertEqual(row['state'], 'ok')
                self.assertEqual(self.loaded().document, document)

    def test_inline_rest_rows_need_no_extra_requests(self):
        self.cycle()
        self.clock.advance()
        self.seed(121, age=1)
        self.api.page_size = 100
        self.api.rows[121]['head']['sha'] = 'invalid'
        start = len(self.api.calls)
        self.cycle()
        index = self.assert_synced(range(1, 121))
        self.assertTrue(all(set(row) == set(heads.ROW_FIELDS) for row in index.prs.values()))
        calls = self.api.calls[start:]
        self.assertEqual(len(calls), 5)  # One ref, two pages, one tail + its reread.
        self.assertTrue(all(c['path'] in ('/repos/example/project/git/ref/heads/main',
                                         '/repos/example/project/pulls') for c in calls))
        tables = {r[0] for r in self.producer.state.db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        self.assertEqual(tables, {'meta', 'active', 'shadow', 'budget', 'backoff', 'budget_clock'})

    def test_graphql_failure_has_no_rest_reconcile_fallback(self):
        self.seed()
        self.api.before = lambda req: self.api.response({}, 503) if req['path'] == '/graphql' else None
        result = self.cycle()
        self.assertFalse(result['complete'])
        self.assertEqual([c['path'] for c in self.api.calls],
                         ['/repos/example/project/git/ref/heads/main', '/graphql'])

    def test_token_file_rotation_between_cycles(self):
        self.seed()
        auth = self.producer.api.auth
        with patch.object(auth, 'refresh', wraps=auth.refresh) as refresh:
            self.assertTrue(self.cycle()['complete'])
            self.token_file.write_text('rotated-token\n')
            self.api.expected_token = 'rotated-token'
            self.assertTrue(self.cycle(240)['complete'])
        self.assertEqual(refresh.call_count, 2)
        self.assertIsNone(auth.token)
        self.assertNotIn('rotated-token', repr(dict(os.environ)))

    def test_401_rereads_file_and_retries_once_charging_both_requests(self):
        self.seed(1)
        def rotate(_):
            self.token_file.write_text('replacement-token\n')
            self.api.expected_token = 'replacement-token'
            self.api.before = None
            # Even malformed timing or retry headers on an unauthenticated
            # bucket must not prevent rereading and retrying the credential.
            return self.api.response({'message': 'offline-token'}, 401,
                                     {'Date': 'bad date', 'Retry-After': 'bad retry'})
        self.api.before = rotate
        auth = self.producer.api.auth
        with patch.object(auth, 'refresh', wraps=auth.refresh) as refresh:
            result = self.cycle()
        self.assertTrue(result['complete'])
        self.assertEqual(refresh.call_count, 2)
        self.assertEqual(self.api.calls[0], self.api.calls[1])
        used = dict(self.producer.state.db.execute('SELECT kind,sum(cost) FROM budget GROUP BY kind'))
        self.assertEqual(used, {'rest': 6, 'graphql': 1})
        self.assertEqual(list(self.producer.state.db.execute('SELECT * FROM backoff')), [])

    def test_repeated_401_stops_after_one_retry_per_cycle(self):
        self.api.before = lambda _: self.api.response({'message': 'offline-token'}, 401)
        auth = self.producer.api.auth
        with patch.object(auth, 'refresh', wraps=auth.refresh) as refresh:
            self.assertIsNone(self.cycle())
        self.assertEqual(refresh.call_count, 2)
        self.assertEqual(len(self.api.calls), 2)
        self.assertEqual(self.producer.last_error, 'API request failed')
        self.assertEqual(list(self.producer.state.db.execute('SELECT * FROM backoff')), [])
        # A later cycle gets its own single refresh/retry opportunity.
        self.assertIsNone(self.cycle(240))
        self.assertEqual(len(self.api.calls), 4)

    def test_401_retry_limit_is_shared_across_endpoints(self):
        def reject(req):
            if len(self.api.calls) == 1 or req['path'] == '/graphql':
                return self.api.response({}, 401)
        self.api.before = reject
        result = self.cycle()
        self.assertFalse(result['complete'])
        self.assertEqual(len(self.api.calls), 3)  # Two ref attempts, one GraphQL attempt.

    def test_401_retry_cannot_bypass_rest_budget(self):
        self.config.rest_max = 1
        self.api.before = lambda _: self.api.response({}, 401)
        self.assertIsNone(self.cycle())
        self.assertEqual(len(self.api.calls), 1)
        self.assertEqual(self.producer.last_error, 'hourly API budget exhausted')

    def test_missing_or_invalid_token_does_not_reuse_previous_cycle(self):
        self.seed()
        previous = self.cycle()
        count = len(self.api.calls)
        self.token_file.unlink()
        failed = self.cycle(240)
        self.assertFalse(failed['complete'])
        self.assertEqual(failed['watermark'], previous['watermark'])
        self.assertEqual(len(self.api.calls), count)
        self.token_file.write_text('first-line\nsecond-line\n')
        self.cycle()
        self.assertEqual(len(self.api.calls), count)
        self.token_file.write_text('offline-token\n')
        self.assertTrue(self.cycle()['complete'])

    def test_token_absent_from_logs_state_output_exceptions_and_children(self):
        secret = 'fixture-never-disclose-this-token'
        self.token_file.write_text(secret + '\n')
        self.api.expected_token = secret
        self.seed()
        self.assertTrue(self.cycle()['complete'])
        self.clock.advance()
        self.api.before = lambda _: self.api.response({'message': secret}, 503)
        output, errors = io.StringIO(), io.StringIO()
        with patch.object(heads.Config, 'from_env', return_value=self.config), \
                patch.object(heads, 'Producer', return_value=self.producer), \
                patch('sys.stdout', output), patch('sys.stderr', errors):
            self.assertEqual(heads.main(['once']), 1)
        self.producer = self.create_producer()
        self.assertIn('API request failed', errors.getvalue())
        self.clock.advance(240)
        self.producer.api.transport = Mock(side_effect=OSError(secret))
        try:
            self.producer.api.main_tip()
        except heads.Gap as error:
            diagnostic = traceback.format_exc()
            self.assertIsNone(error.__context__)
            self.assertIsNone(error.__cause__)
        else:
            self.fail('transport error did not fail closed')
        for text in (output.getvalue(), errors.getvalue(), diagnostic,
                     repr(self.api.calls), repr(dict(os.environ)), repr(sys.argv)):
            self.assertNotIn(secret, text)
        for path in self.root.rglob('*'):
            if path.is_file() and path != self.token_file:
                self.assertNotIn(secret.encode(), path.read_bytes(), str(path))
        child_calls = self.no_process.target.Popen.call_args_list
        self.assertNotIn(secret, repr(child_calls))
        self.assertEqual(child_calls, [])  # No child argv, stdin, or environment exists.

    def test_rest_remaining_floor_stops_cycle_and_survives_restart(self):
        self.seed()
        self.api.headers = {'X-RateLimit-Remaining': '500'}
        previous = self.cycle()
        self.assertTrue(previous['complete'])
        self.api.headers = {'X-RateLimit-Remaining': '499',
                            'X-RateLimit-Reset': str(self.clock() + 700)}
        start = len(self.api.calls)
        failed = self.cycle(240)
        self.assertFalse(failed['complete'])
        self.assertEqual(failed['watermark'], previous['watermark'])
        self.assertEqual(len(self.api.calls), start + 1)
        self.assertEqual(self.producer.last_error, 'REST rate limit reserve reached')
        self.restart()
        self.api.headers = {}
        self.cycle(240)
        self.assertEqual(len(self.api.calls), start + 1)
        self.assertTrue(self.cycle(221)['complete'])

    def test_remaining_floor_on_list_page_holds_old_snapshot(self):
        self.seed(2)
        old = self.cycle()
        def reserve(req):
            if req['path'].endswith('/pulls'):
                return self.api.response([pr(3, self.clock())], headers={'X-RateLimit-Remaining': '1'})
        self.api.before = reserve
        result = self.cycle(240)
        self.assertFalse(result['complete'])
        self.assertEqual(result['prs'], old['prs'])
        until = self.producer.state.db.execute("SELECT until FROM backoff WHERE kind='rest'").fetchone()[0]
        self.assertGreaterEqual(until, self.clock.monotonic() + 3600)

    def test_default_rest_cap_leaves_200_requests_headroom(self):
        self.assertEqual(self.config.rest_max, 800)
        for _ in range(805):
            try:
                self.producer.api.main_tip()
            except heads.Gap:
                pass
        self.assertEqual(len(self.api.calls), 800)

    def test_upgrade_drops_obsolete_state_and_keeps_budget(self):
        self.seed(1)
        self.cycle()
        db = self.producer.state.db
        row = self.producer.state.rows('active')[1]
        row.update(state='unread', files_count=12)
        with db:
            db.execute('PRAGMA user_version=0')
            db.execute('CREATE TABLE hydration(number INTEGER, files INTEGER)')
            db.execute('INSERT INTO hydration VALUES (1,12)')
            db.execute('UPDATE active SET data=? WHERE number=1', (json.dumps(row),))
        self.producer.state.meta['full'] = dict(mode='rest', page=2, cursor=None,
                                                started=self.clock(), done=False)
        self.producer.state.save()
        before = list(db.execute('SELECT * FROM budget'))
        self.restart()
        self.assertEqual(list(self.producer.state.db.execute('SELECT * FROM budget')), before)
        self.assertIsNone(self.producer.state.meta['full'])
        self.assertEqual(set(self.producer.state.rows('active')[1]), set(heads.ROW_FIELDS))
        self.assertEqual(self.producer.state.rows('active')[1]['state'], 'ok')
        self.assertIsNone(self.producer.state.db.execute(
            "SELECT name FROM sqlite_master WHERE name='hydration'").fetchone())
        self.assertTrue(self.cycle(240)['complete'])

    def test_output_0644_under_private_umask_in_configurable_directory(self):
        self.config.out = self.root / 'custom-public'
        old_umask = os.umask(0o077)
        try:
            document = self.cycle()
            self.assertTrue(document['complete'])
            self.assertEqual(self.config.output_file.stat().st_mode & 0o777, 0o644)
            os.chmod(self.config.output_file, 0o600)
            self.cycle(240)
            self.assertEqual(self.config.output_file.stat().st_mode & 0o777, 0o644)
        finally:
            os.umask(old_umask)


class TransportAndAuthTest(unittest.TestCase):
    def test_environment_defaults_and_output_directory(self):
        with patch.dict(os.environ, {'HEADS_REPO': 'example/project'}, clear=True):
            config = heads.Config.from_env()
        self.assertEqual(config.token_file, Path('/etc/lts/github-rest.token'))
        self.assertEqual(config.output_file, Path('/var/lib/oma-heads-public/heads.json'))
        self.assertEqual((config.rest_max, config.rest_floor), (800, 500))
        with patch.dict(os.environ, {'HEADS_REPO': 'example/project', 'HEADS_OUT': '/tmp/heads-public',
                                     'HEADS_TOKEN_FILE': '/tmp/token-file'}, clear=True):
            config = heads.Config.from_env()
        self.assertEqual(config.output_file, Path('/tmp/heads-public/heads.json'))
        self.assertEqual(config.token_file, Path('/tmp/token-file'))

    def test_configuration_rejects_overallocation_and_public_private_files(self):
        for changes in ({'rest_max': 1001}, {'rest_floor': 499},
                        {'state': '/tmp/public/state.sqlite'}, {'token_file': '/tmp/public/token'}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                heads.Config(**dict(dict(repo='example/project', state='/tmp/state.sqlite',
                                         out='/tmp/public'), **changes))

    def test_token_file_is_required_even_with_environment_token(self):
        with TemporaryDirectory() as directory, patch.dict(os.environ, {'GITHUB_TOKEN': 'ignored-token'}):
            with self.assertRaisesRegex(heads.Gap, '^GitHub token file unavailable or invalid$'):
                heads.Auth(Path(directory) / 'missing').begin_cycle()

    def test_token_file_format_and_fixed_errors(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'token'
            for invalid in (b'', b'one\ntwo', b'one\n\n', b' space ', b'bad\x00token',
                            b'bad\xfftoken', b'x' * 4097):
                path.write_bytes(invalid)
                auth = heads.Auth(path)
                with self.assertRaisesRegex(heads.Gap, '^GitHub token file unavailable or invalid$'):
                    auth.begin_cycle()
                self.assertIsNone(auth.token)
            for valid in (b'fixture-token', b'fixture-token\n', b'fixture-token\r\n'):
                path.write_bytes(valid)
                self.assertEqual(heads.Auth(path).get(), 'fixture-token')

    def test_service_keeps_state_private_and_serving_optional(self):
        unit = (ROOT / 'deploy/oma-heads.service').read_text()
        for setting in ('User=root', 'Group=root', 'UMask=0077', 'ProtectSystem=strict',
                        'ProtectHome=true', 'PrivateTmp=true', 'NoNewPrivileges=true',
                        'MemoryMax=512M', 'StateDirectoryMode=0700',
                        'ReadWritePaths=/var/lib/oma-heads /var/lib/oma-heads-public',
                        'HEADS_TOKEN_FILE=/etc/lts/github-rest.token',
                        'HEADS_OUT=/var/lib/oma-heads-public'):
            self.assertIn(setting, unit)
        for obsolete in ('APP_ID', 'APP_KEY', 'HEADS_FILES', 'GITHUB_TOKEN', 'openssl'):
            self.assertNotIn(obsolete, unit)
        state_dirs = re.findall(r'^StateDirectory=(.*)$', unit, re.MULTILINE)
        self.assertEqual(state_dirs, ['oma-heads'])
        self.assertIn('install -d -m 0755 /var/lib/oma-heads-public', unit)
        tmpfiles = (ROOT / 'deploy/oma-heads.conf').read_text()
        self.assertIn('d /var/lib/oma-heads-public 0755 root root -', tmpfiles)
        snippet = (ROOT / 'deploy/oma-heads-nginx.conf').read_text()
        self.assertIn('OPTIONAL', snippet)
        self.assertIn('alias /var/lib/oma-heads-public/heads.json;', snippet)
        readme = (ROOT / 'deploy/README.md').read_text()
        for requirement in ('157-180-12-53.sslip.io', 'lts-api gateway', 'Host decides',
                            'must use HTTPS', 'must not redirect', 'contain userinfo'):
            self.assertIn(requirement, readme)

    def test_http_transport_request_and_bound_without_sockets(self):
        class Reply(io.BytesIO):
            code = 200
            headers = {'Date': formatdate(usegmt=True)}
        transport = heads.HTTPTransport()
        with patch.object(transport.opener, 'open', return_value=Reply(b'{"ok":true}')) as opened:
            response = transport('POST', 'http://127.0.0.1:1/graphql',
                                 {'Authorization': 'Bearer fixture'}, b'{}')
        self.assertEqual(response.status, 200)
        request = opened.call_args.args[0]
        self.assertEqual(request.method, 'POST')
        self.assertEqual(request.data, b'{}')
        self.assertEqual(request.get_header('Authorization'), 'Bearer fixture')
        with patch.object(heads, 'MAX_BYTES', 8), \
                patch.object(transport.opener, 'open', return_value=Reply(b'x' * 9)):
            with self.assertRaises(heads.Gap):
                transport('GET', 'http://127.0.0.1:1/', {}, None)



if __name__ == '__main__':
    unittest.main()
