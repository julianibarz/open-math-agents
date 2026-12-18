"""Offline PR intake ledger regressions: mocked GitHub and store, real temporary Git repositories.

No network or database; the SQL suite is tests/test_pr_ingest_store.py.
"""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import pr_ingest as ingest

GIT_ENV = dict(GIT_AUTHOR_NAME='Intake fixture', GIT_AUTHOR_EMAIL='intake@example.invalid',
               GIT_COMMITTER_NAME='Intake fixture', GIT_COMMITTER_EMAIL='intake@example.invalid')


def connection(nodes, more=False, cursor=None, total=None):
    value = dict(nodes=nodes, pageInfo=dict(hasNextPage=more, endCursor=cursor))
    if total is not None:
        value['totalCount'] = total
    return value


def node(number=1, head='a' * 40, files=None, created='2026-12-01T00:00:00Z', **kwargs):
    files = files if files is not None else [dict(path='proofs/new.lean', changeType='ADDED')]
    return dict(number=number, headRefOid=head, isDraft=False, createdAt=created,
                files=connection(files, total=len(files)), **kwargs)


def listing(nodes, more=False, cursor=None):
    edges = [dict(cursor=f"c{n['number']}", node=n) for n in nodes]
    return dict(pullRequests=dict(edges=edges, pageInfo=dict(hasNextPage=more, endCursor=cursor)))


class GitHub:
    """GraphQL stand-in that spends the budget like ingest.graphql."""
    def __init__(self, response, files=None):
        self.response, self.files, self.calls = response, files or {}, []

    def __call__(self, repo, query, variables, root, budget):
        budget.request()
        self.calls.append(variables)
        if 'number' in variables:
            return dict(pullRequest=self.files[variables['number'], variables['cursor']])
        return deepcopy(self.response)


class Store:
    """Only the client protocol is mocked; transactions and ranks are tested in PostgreSQL."""
    def __init__(self, failures=0, cursor=None):
        self.state = dict(generation=7, sweep=3, cursor=cursor, scan_started='2026-12-17T00:00:00Z',
                          last_created=None, failures=failures)
        self.pages, self.calls, self.fails = [], [], []
        self.lose = False

    def __call__(self, query, **kwargs):
        self.calls.append(query)
        if 'row_to_json(s) FROM merger_handoff.pr_ingest_state' in query:
            return json.dumps(self.state)
        if 'pr_ingest_begin' in query:
            self.state.update(generation=8, scan_started='2026-12-17T00:00:00Z')
            return json.dumps(self.state)
        if 'pr_ingest_fail' in query:
            self.fails.append(int(re.search(r'pr_ingest_fail\((\d+)\)', query)[1]))
            return json.dumps(self.state)
        if 'pr_ingest_page' in query:
            if self.lose:
                raise RuntimeError('lost acknowledgement')
            value = json.loads(bytes.fromhex(re.search(r"decode\('([0-9a-f]+)'", query)[1]).decode())
            self.pages.append(value)
            return 'complete' if value['complete'] else 'page'
        if 'through_at' in query:
            return '10'
        raise AssertionError(query)


def ok_file(base, main, head, item, extra):
    if not ingest.wants_blob(item):
        return dict(path=item['path'], reason='unsupported-change')
    return dict(path=item['path'], blob='b' * 40, mode='new')


class ClientTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'base/.github').mkdir(parents=True)
        self.switch = self.root / 'base/.github/pr-ingest'
        self.switch.write_text('shadow\n')
        self.store = Store()
        self.fetch = Mock(return_value=({}, set()))
        self.github = GitHub(listing([node()]))
        git = patch.object(ingest, 'git', return_value='f' * 40)
        git.start()
        self.addCleanup(git.stop)

    def page(self, budget=None, prepare=ok_file):
        return ingest.run_page(self.root, 'fixture/repo', budget or ingest.Budget(), self.github, self.store,
                               self.fetch, prepare)

    def recorded(self):
        return self.store.pages[-1]['prs']

    def test_ascending_listing_and_saved_cursor(self):
        self.store.state['cursor'] = 'saved opaque cursor'
        self.github.response['pullRequests']['pageInfo'] = dict(hasNextPage=True, endCursor='next')
        self.assertEqual(self.page(), 'page')
        self.assertEqual(self.github.calls, [dict(cursor='saved opaque cursor')])
        self.assertIn('baseRefName:"main",first:100', ingest.QUERY)
        self.assertIn('field:CREATED_AT,direction:ASC', ingest.QUERY)
        page = self.store.pages[0]
        self.assertEqual((page['cursor'], page['next_cursor'], page['generation'], page['complete']),
                         ('saved opaque cursor', 'next', 7, False))
        self.assertEqual(self.recorded()[0]['files'], [dict(path='proofs/new.lean', blob='b' * 40, mode='new')])

    def test_scan_start_is_saved_before_first_listing(self):
        self.store.state['scan_started'] = None
        self.page()
        self.assertIn('pr_ingest_begin(7)', self.store.calls[1])
        self.assertEqual(self.store.pages[0]['generation'], 8)

    def test_off_absent_malformed_and_use_read_nothing(self):
        # Blockers 2 and 3: off is a no-op; 'use' is refused until a consumer exists.
        for raw, code in ((b'off\n', 0), (b'use extra\n', 0), (b'\xff', 0), (b'', 0), (b'USE', 0), (b'use\n', 2)):
            self.switch.write_bytes(raw)
            with patch.object(ingest, 'run') as run, patch.object(sys, 'argv', ['x', str(self.root), 'o/r']):
                self.assertEqual(ingest.main(), code, raw)
            run.assert_not_called()
        self.switch.unlink()
        with patch.object(ingest, 'run') as run, patch.object(sys, 'argv', ['x', str(self.root), 'o/r']):
            self.assertEqual(ingest.main(), 0)
        run.assert_not_called()

    def test_publisher_and_admission_do_not_know_the_ledger(self):
        # Blocker 3: no probe query, mode sync or marker in the publisher's loop; 11: drain/waiting untouched.
        for name in ('writer_publish.py', 'writer_admission.py'):
            self.assertNotIn('pr_ingest', (ROOT / 'tools' / name).read_text())
        self.assertNotIn('pr_ingest.py', (ROOT / 'tools/merger_loop.sh').read_text())

    def test_unordered_or_malformed_listings_never_checkpoint(self):
        cases = [listing([node(created='2026-12-02T00:00:00Z'), node(2)]), listing([node(), node()]),
                 dict(pullRequests=dict(edges=[], pageInfo=dict(hasNextPage=True, endCursor='next'))),
                 dict(pullRequests=dict(nodes=[node()])), listing([node(number=None)])]
        for bad in cases:
            self.github.response = bad
            with self.assertRaises(ValueError):
                self.page()
        self.assertEqual(self.store.pages, [])
        self.assertEqual(self.store.fails, [7] * len(cases))

    def test_too_many_files_is_recorded_without_reading_them(self):
        # Blocker 1: > 10,000 (here > 1,000) files froze the page; now the PR is recorded as excluded.
        big = node(2, 'c' * 40)
        big['files'] = connection([dict(path='proofs/p.lean', changeType='ADDED')], True, 'f1', 10001)
        self.github.response = listing([big, node(3, 'd' * 40)])
        self.assertEqual(self.page(), 'complete')
        self.assertEqual(len(self.github.calls), 1)
        self.assertEqual([(p['pr'], p.get('reason'), len(p['files'])) for p in self.recorded()],
                         [(2, 'too-many-files', 0), (3, None, 1)])

    def test_file_list_github_cuts_short_is_recorded(self):
        # Blocker 1: GitHub stops listing at 3,000 files while totalCount says more.
        files = [dict(path=f'proofs/p{i}.lean', changeType='ADDED') for i in range(130)]
        first = node(2, 'c' * 40)
        first['files'] = connection(files[:100], True, 'f100', 150)
        rest = dict(number=2, headRefOid='c' * 40, state='OPEN', files=connection(files[100:], total=150))
        self.github = GitHub(listing([first]), {(2, 'f100'): rest})
        self.assertEqual(self.page(), 'complete')
        self.assertEqual(self.recorded()[0]['reason'], 'files-incomplete')

    def test_more_than_100_files_are_read_in_full_and_head_pinned(self):
        files = [dict(path=f'proofs/p{i}.lean', changeType='ADDED') for i in range(101)]
        first = node(2, 'c' * 40)
        first['files'] = connection(files[:100], True, 'f100', 101)
        rest = dict(number=2, headRefOid='c' * 40, state='OPEN', files=connection(files[100:], total=101))
        self.github = GitHub(listing([first]), {(2, 'f100'): rest})
        self.page()
        self.assertEqual(len(self.recorded()[0]['files']), 101)
        rest['headRefOid'] = 'e' * 40
        self.page()
        self.assertEqual(self.recorded()[0]['reason'], 'changed-while-read')

    def test_invalid_head_and_unfetchable_head_are_recorded(self):
        # Blocker 1: a deleted PR's ref, or one head of the page that cannot be fetched, is an exclusion.
        self.github.response = listing([node(1, head=None), node(2, 'c' * 40), node(3, 'd' * 40)])
        self.fetch.return_value = ({2: 'head-unfetchable'}, set())
        self.assertEqual(self.page(), 'complete')
        rows = self.recorded()
        self.assertEqual((rows[0]['reason'], rows[0]['head']), ('invalid-pr', None))
        self.assertEqual(rows[1]['files'], [dict(path='proofs/new.lean', reason='head-unfetchable')])
        self.assertEqual(rows[2]['files'][0]['blob'], 'b' * 40)
        self.assertEqual(self.fetch.call_args.args[1], [(2, 'c' * 40), (3, 'd' * 40)])

    def test_transient_failures_are_strict_then_lenient(self):
        # Blocker 1: the first attempts at a cursor fail (counted); from the 3rd, unreadable files are recorded.
        def broken(*args):
            raise subprocess.CalledProcessError(128, 'git')
        with self.assertRaises(subprocess.CalledProcessError):
            self.page(prepare=broken)
        self.assertEqual((self.store.pages, self.store.fails), ([], [7]))
        self.store.state['failures'] = 3
        self.assertEqual(self.page(prepare=broken), 'complete')
        self.assertEqual(self.recorded()[0]['files'], [dict(path='proofs/new.lean', reason='check-error')])
        self.assertTrue(self.fetch.call_args.args[3])   # lenient fetch too

    def test_lost_store_reply_is_counted_and_retried(self):
        self.store.lose = True
        with self.assertRaises(RuntimeError):
            self.page()
        self.assertEqual(self.store.fails, [7])

    def test_request_budget_truncates_at_an_edge_cursor(self):
        # Blocker 12: overflow reads are budgeted; the page ends at the last whole PR.
        nodes, files = [], {}
        for n in (1, 2, 3):
            first = node(n, f'{n:x}' * 40)
            first['files'] = connection([dict(path=f'proofs/p{n}_{i}.lean', changeType='ADDED') for i in range(100)],
                                        True, 'f0', 950)
            nodes.append(first)
            for k in range(9):
                more = k < 8
                files[n, f'f{k}'] = dict(number=n, headRefOid=f'{n:x}' * 40, state='OPEN', files=connection(
                    [dict(path=f'proofs/p{n}_{100 * (k + 1) + i}.lean', changeType='ADDED')
                     for i in range(100 if more else 50)], more, f'f{k + 1}' if more else None, 950))
        self.github = GitHub(listing(nodes, True, 'c3'), files)
        budget = ingest.Budget(requests=15)
        self.assertEqual(self.page(budget), 'page')
        self.assertEqual(len(self.github.calls), 15)
        page = self.store.pages[0]
        self.assertEqual(([p['pr'] for p in page['prs']], page['next_cursor'], page['complete']), ([1], 'c1', False))
        self.assertEqual(len(page['prs'][0]['files']), 950)

    def test_fetch_budget_truncates_before_unresolved_heads(self):
        self.github.response = listing([node(1), node(2, 'c' * 40)], True, 'c2')
        self.fetch.return_value = ({}, {2})
        self.assertEqual(self.page(), 'page')
        self.assertEqual(([p['pr'] for p in self.recorded()], self.store.pages[0]['next_cursor']), ([1], 'c1'))

    def test_invocation_stops_before_the_budget_runs_out(self):
        self.github.response = listing([node()], True, 'next')
        with patch.object(ingest, 'fetch_heads', self.fetch):
            answers = ingest.run(self.root, 'fixture/repo', 5, self.github, self.store, self.fetch,
                                 ingest.Budget(requests=12))
        self.assertEqual(answers, ['page', 'page', 'page', 'budget'])

    def test_rate_limits_and_refusals_stay_out_of_the_review_throttles(self):
        # r3 blocker 2: a shadow tool's refusals never throttle live admissions: ingest-only files, and a stop.
        run = subprocess.CompletedProcess([], 1, '{}', 'gh: gitmon refuses to schedule us')
        with patch.object(ingest.subprocess, 'run', return_value=run):
            with self.assertRaises(ingest.Throttled):
                ingest.graphql('fixture/repo', ingest.QUERY, {}, self.root, ingest.Budget())
        self.assertRegex((self.root / 'pr-ingest-429').read_text(), r'^\d+\n$')
        self.assertRegex((self.root / 'pr-ingest-failfast.tsv').read_text(), r'^\d+\n$')
        self.assertFalse((self.root / 'intake-429').exists() or (self.root / 'gh-failfast.tsv').exists())
        (self.root / 'pr-ingest-429').unlink()
        (self.root / 'pr-ingest-failfast.tsv').unlink()
        run = subprocess.CompletedProcess([], 0, json.dumps(dict(errors=[dict(type='RATE_LIMITED')])), '')
        with patch.object(ingest.subprocess, 'run', return_value=run):
            with self.assertRaises(ingest.Throttled):
                ingest.graphql('fixture/repo', ingest.QUERY, {}, self.root, ingest.Budget())
        self.assertEqual(len((self.root / 'pr-ingest-429').read_text().split()), 1)
        self.assertFalse((self.root / 'intake-429').exists())
        (self.root / 'pr-ingest-429').unlink()
        with self.assertRaises(ingest.OverBudget):
            ingest.graphql('fixture/repo', ingest.QUERY, {}, self.root, ingest.Budget(requests=0))

    def test_shared_pause_signals_are_read_not_written(self):
        # r3 blocker 2: the dispatcher's recent 429 / fail-fast lines and budget_low pause the next request.
        now = int(ingest.datetime.now(ingest.timezone.utc).timestamp())
        for name, line in (('intake-429', now - 10), ('gh-failfast.tsv', now - 10), ('budget_low', '')):
            (self.root / name).write_text(f'{line}\n')
            before = (self.root / name).read_text()
            with patch.object(ingest.subprocess, 'run') as run:
                with self.assertRaises(ingest.Throttled):
                    ingest.graphql('fixture/repo', ingest.QUERY, {}, self.root, ingest.Budget())
            run.assert_not_called()
            self.assertEqual((self.root / name).read_text(), before)
            (self.root / name).unlink()
        (self.root / 'intake-429').write_text(f'{now - 3600}\n')   # an old line does not pause
        ingest.paused(self.root)

    def test_throttle_stops_the_run_without_counting_a_failure(self):
        # r3 blocker 2: the first limited answer ends the invocation; nothing is recorded or counted.
        self.github.response = listing([node()], True, 'next')

        def limited(*args):
            raise ingest.Throttled('limited')
        answers = ingest.run(self.root, 'fixture/repo', 5, self.github, self.store, limited)
        self.assertEqual(answers, ['throttled'])
        self.assertEqual((self.store.pages, self.store.fails), ([], []))
        self.assertTrue(any('through_at' in q for q in self.store.calls))   # alert still ran

    def test_budget_low_is_rechecked_between_pages(self):
        self.github.response = listing([node()], True, 'next')
        store = self.store

        def db(query, **kwargs):
            answer = store(query, **kwargs)
            if 'pr_ingest_page' in query:
                (self.root / 'budget_low').touch()
            return answer
        self.assertEqual(ingest.run(self.root, 'fixture/repo', 5, self.github, db, self.fetch), ['page', 'budget_low'])

    def test_failed_run_still_alerts(self):
        self.store.lose = True
        with self.assertRaises(RuntimeError):
            ingest.run(self.root, 'fixture/repo', 5, self.github, self.store, self.fetch)
        self.assertIn('through_at', self.store.calls[-1])

    def test_one_run_at_a_time(self):
        with (self.root / 'pr-ingest.lock').open('a') as held:
            ingest.fcntl.flock(held, ingest.fcntl.LOCK_EX)
            self.assertEqual(ingest.run(self.root, 'fixture/repo', 5, self.github, self.store, self.fetch), ['busy'])
        self.assertEqual(self.github.calls, [])


class GitTest(unittest.TestCase):
    """Real repositories: an origin with refs/pull/<n>/head and a base clone of its main."""
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.origin = self.root / 'origin.git'
        self.sh('git', 'init', '-q', '--bare', '-b', 'main', str(self.origin))
        work = self.root / 'work'
        self.sh('git', 'init', '-q', '-b', 'main', str(work))
        (work / 'tools').mkdir()
        shutil.copy(ROOT / 'tools/prooflen.py', work / 'tools/prooflen.py')
        (work / 'proofs').mkdir()
        (work / 'proofs/existing.lean').write_text('theorem e : True := trivial\n')
        self.sh('git', '-C', str(work), 'add', '-A')
        self.sh('git', '-C', str(work), 'commit', '-qm', 'main')
        # r3 blocker 1: main has history, so base (depth 1, as in production) is shallow.
        for i in range(3):
            (work / f'proofs/old{i}.lean').write_text(f'theorem o{i} : True := trivial\n')
            self.sh('git', '-C', str(work), 'add', '-A')
            self.sh('git', '-C', str(work), 'commit', '-qm', f'main {i}')
        self.main = self.sh('git', '-C', str(work), 'rev-parse', 'HEAD')
        self.sh('git', '-C', str(work), 'push', '-q', str(self.origin), 'main')
        (work / 'proofs/new.lean').write_text('theorem n : True := trivial\n')
        os.symlink('existing.lean', work / 'proofs/link.lean')
        self.sh('git', '-C', str(work), 'add', '-A')
        self.sh('git', '-C', str(work), 'commit', '-qm', 'pr 1')
        self.head = self.sh('git', '-C', str(work), 'rev-parse', 'HEAD')
        self.sh('git', '-C', str(work), 'push', '-q', str(self.origin), 'HEAD:refs/pull/1/head')
        self.sh('git', 'clone', '-q', '--depth=1', f'file://{self.origin}', str(self.root / 'base'))
        assert (self.root / 'base/.git/shallow').is_file()
        self.work = work

    def sh(self, *args):
        return subprocess.check_output(args, text=True, env=dict(os.environ, **GIT_ENV)).strip()

    def base_snapshot(self):
        base = self.root / 'base'
        objects = sorted(str(p.relative_to(base)) for p in (base / '.git/objects').rglob('*') if p.is_file())
        return (self.sh('git', '-C', str(base), 'for-each-ref'), self.sh('git', '-C', str(base), 'rev-parse', 'HEAD'),
                (base / '.git/FETCH_HEAD').exists(), (base / '.git/config').read_text(), objects)

    def test_pr_heads_never_enter_base(self):
        # Blocker 7: no fetch into base, no FETCH_HEAD, no ref or object of a PR there; a concurrent
        # `reset --hard FETCH_HEAD` in base can never land on a PR head.
        before = self.base_snapshot()
        self.assertEqual(ingest.fetch_heads(self.root, [(1, self.head)], ingest.Budget(), False), ({}, set()))
        self.assertEqual(self.base_snapshot(), before)
        bare = self.root / 'pr-ingest.git'
        self.assertEqual(self.sh('git', '-C', str(bare), 'rev-parse', 'refs/ingest/pr/1'), self.head)
        self.assertFalse((bare / 'FETCH_HEAD').exists())
        self.assertNotEqual(subprocess.run(['git', '-C', str(self.root / 'base'), 'cat-file', '-e', self.head],
                                           capture_output=True).returncode, 0)
        # a second invocation keeps the ref (negotiation) and does not fetch a head it still has
        budget = ingest.Budget()
        self.assertEqual(ingest.fetch_heads(self.root, [(1, self.head)], budget, False), ({}, set()))
        self.assertEqual(budget.fetches, ingest.FETCHES)
        self.assertEqual(self.sh('git', '-C', str(bare), 'rev-parse', 'refs/ingest/pr/1'), self.head)

    def test_ingest_repository_is_self_contained(self):
        # r3 blocker 1: no alternates into shallow, gc --prune=now'd base; every PR object is its own.
        second = self.push_pr(2, 'proofs/second.lean')
        self.assertEqual(ingest.fetch_heads(self.root, [(1, self.head)], ingest.Budget(), False), ({}, set()))
        self.assertEqual(ingest.fetch_heads(self.root, [(2, second)], ingest.Budget(), False), ({}, set()))
        bare = self.root / 'pr-ingest.git'
        self.assertFalse((bare / 'objects/info/alternates').exists())
        shutil.rmtree(self.root / 'base')   # base's gc can no longer take anything from us
        for ref in ('refs/ingest/pr/1', 'refs/ingest/pr/2'):
            self.sh('git', '-C', str(bare), 'rev-list', '--objects', ref)
        self.sh('git', '-C', str(bare), 'fsck', '--connectivity-only', '--no-dangling')

    def test_repository_with_alternates_is_rebuilt(self):
        bare = self.root / 'pr-ingest.git'
        self.sh('git', 'init', '-q', '--bare', str(bare))
        (bare / 'objects/info/alternates').write_text(str(self.root / 'base/.git/objects') + '\n')
        self.assertEqual(ingest.fetch_heads(self.root, [(1, self.head)], ingest.Budget(), False), ({}, set()))
        self.assertFalse((bare / 'objects/info/alternates').exists())

    def test_refs_pruned_after_a_complete_sweep_and_gc(self):
        second = self.push_pr(2, 'proofs/second.lean')
        ingest.fetch_heads(self.root, [(1, self.head), (2, second)], ingest.Budget(), False)
        db = Mock(return_value=f'1:{self.head} 2:{"e" * 40} 3:{"f" * 40}')   # 2 moved on, 1 still open
        ingest.prune_refs(self.root, db)
        bare = self.root / 'pr-ingest.git'
        self.assertEqual(self.sh('git', '-C', str(bare), 'for-each-ref', '--format=%(refname)', 'refs/ingest/'),
                         'refs/ingest/pr/1')
        ingest.collect(self.root)
        self.assertTrue((self.root / 'pr-ingest-gc-at').exists())
        self.assertTrue(ingest.has_commit(bare, self.head))
        self.assertFalse(ingest.has_commit(bare, second))

    def push_pr(self, number, path):
        self.sh('git', '-C', str(self.work), 'checkout', '-q', self.main)
        (self.work / path).write_text('theorem s : True := trivial\n')
        self.sh('git', '-C', str(self.work), 'add', '-A')
        self.sh('git', '-C', str(self.work), 'commit', '-qm', f'pr {number}')
        head = self.sh('git', '-C', str(self.work), 'rev-parse', 'HEAD')
        self.sh('git', '-C', str(self.work), 'push', '-q', str(self.origin), f'HEAD:refs/pull/{number}/head')
        return head

    def test_one_missing_head_falls_back_per_pr(self):
        # Blocker 1: one unfetchable head in the page's single fetch no longer fails the page.
        gone = 'e' * 40
        unreadable, unresolved = ingest.fetch_heads(self.root, [(1, self.head), (9, gone)], ingest.Budget(), False)
        self.assertEqual((unreadable, unresolved), ({9: 'head-unfetchable'}, set()))
        self.assertTrue(ingest.has_commit(self.root / 'pr-ingest.git', self.head))

    def test_transient_fetch_failure_is_strict_then_lenient(self):
        self.sh('git', '-C', str(self.root / 'base'), 'remote', 'set-url', 'origin', f'file://{self.root}/nowhere')
        with self.assertRaises(RuntimeError):
            ingest.fetch_heads(self.root, [(1, self.head)], ingest.Budget(), False)
        self.assertEqual(ingest.fetch_heads(self.root, [(1, self.head)], ingest.Budget(), True),
                         ({1: 'head-unfetchable'}, set()))

    def test_fetch_budget_and_refusals(self):
        refusal = subprocess.CompletedProcess([], 128, '', 'remote: gitmon refuses to schedule us')
        real = subprocess.run

        def fake(cmd, *args, **kwargs):
            return refusal if 'fetch' in cmd else real(cmd, *args, **kwargs)
        with patch.object(ingest.subprocess, 'run', side_effect=fake):
            with self.assertRaises(ingest.Throttled):   # r3 blocker 2: even lenient, a refusal is no exclusion
                ingest.fetch_heads(self.root, [(1, self.head), (2, 'e' * 40)], ingest.Budget(fetches=2), True)
        self.assertEqual(len((self.root / 'pr-ingest-failfast.tsv').read_text().split()), 1)
        self.assertFalse((self.root / 'gh-failfast.tsv').exists())
        for name in ('pr-ingest-failfast.tsv', 'pr-ingest-429'):
            (self.root / name).unlink()
        budget = ingest.Budget(fetches=2)
        self.assertEqual(ingest.fetch_heads(self.root, [(1, self.head)], budget, True), ({}, set()))
        self.assertEqual(budget.fetches, 1)

    def test_fetch_auth_comes_from_base_config_by_environment(self):
        self.sh('git', '-C', str(self.root / 'base'), 'config', 'http.https://github.com/.extraheader',
                'AUTHORIZATION: basic c2VjcmV0')
        real, seen = subprocess.run, []

        def spy(cmd, *args, **kwargs):
            if 'fetch' in cmd:
                seen.append((cmd, kwargs['env']))
            return real(cmd, *args, **kwargs)
        with patch.object(ingest.subprocess, 'run', side_effect=spy):
            ingest.fetch_heads(self.root, [(1, self.head)], ingest.Budget(), False)
        (cmd, env), = seen
        self.assertNotIn('c2VjcmV0', ' '.join(cmd))
        self.assertIn('--no-write-fetch-head', cmd)
        keys = {env[f'GIT_CONFIG_KEY_{i}']: env[f'GIT_CONFIG_VALUE_{i}'] for i in range(int(env['GIT_CONFIG_COUNT']))}
        self.assertEqual(keys.get('http.https://github.com/.extraheader'), 'AUTHORIZATION: basic c2VjcmV0')

    def test_prepare_records_links_and_missing_paths(self):
        # Blocker 1: a symlink (or gitlink) at a .lean path, or a listed path missing at the head, is recorded.
        ingest.fetch_heads(self.root, [(1, self.head)], ingest.Budget(), False)
        extra = dict(GIT_ALTERNATE_OBJECT_DIRECTORIES=str(self.root / 'pr-ingest.git/objects'))
        base = self.root / 'base'

        def prepare(path, change='ADDED'):
            return ingest.prepare_file(base, self.main, self.head, dict(path=path, changeType=change), extra)
        self.assertEqual(prepare('proofs/link.lean'), dict(path='proofs/link.lean', reason='not-regular-file'))
        self.assertEqual(prepare('proofs/gone.lean'), dict(path='proofs/gone.lean', reason='missing-at-head'))
        self.assertEqual(prepare('proofs/new.lean')['mode'], 'new')
        self.assertEqual(prepare('proofs/existing.lean'), dict(path='proofs/existing.lean', reason='path-on-main'))
        self.assertNotIn('GIT_ALTERNATE_OBJECT_DIRECTORIES', os.environ)


class DedupeTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name) / 'base'
        self.repo.mkdir()
        self.git('init', '-q')
        (self.repo / 'tools').mkdir()
        shutil.copy(ROOT / 'tools/prooflen.py', self.repo / 'tools/prooflen.py')
        self.headers = '-- Credit: Original Author\n-- Source: Original work\n'
        self.old = self.headers + 'theorem old : True := by\n' + '  have h : True := trivial\n' * 30 + '  trivial\n'
        self.new = self.headers + 'theorem old : True := by trivial\n'
        self.main = self.commit({'proofs/existing.lean': self.old})

    def git(self, *args, data=None):
        return subprocess.check_output(['git', '-C', str(self.repo), *args], input=data, text=True,
                                       env=dict(os.environ, **GIT_ENV)).strip()

    def commit(self, contents):
        tree = {}
        for path, body in contents.items():
            directory, name = path.split('/')
            blob = self.git('hash-object', '-w', '--stdin', data=body)
            tree.setdefault(directory, []).append(f'100644 blob {blob}\t{name}\n')
        entries = [f"040000 tree {self.git('mktree', data=''.join(items))}\t{directory}\n"
                   for directory, items in tree.items()]
        return self.git('commit-tree', self.git('mktree', data=''.join(entries)), data='fixture\n')

    def prepare(self, contents, change='MODIFIED', path='proofs/existing.lean'):
        head = self.commit(contents)
        return ingest.prepare_file(self.repo, self.main, head, dict(path=path, changeType=change), {})

    def test_new_file_and_already_on_main(self):
        row = self.prepare({'proofs/new.lean': self.new}, 'ADDED', 'proofs/new.lean')
        self.assertEqual(row['mode'], 'new')
        self.assertNotIn('reason', row)
        self.assertEqual(self.prepare({'proofs/existing.lean': self.new}, 'ADDED')['reason'], 'path-on-main')

    def test_prooflen_and_credit_source_rules_match_publisher(self):
        self.assertNotIn('reason', self.prepare({'proofs/existing.lean': self.new}))
        self.assertEqual(self.prepare({'proofs/existing.lean': self.old})['reason'], 'path-on-main')
        self.assertEqual(self.prepare({'proofs/existing.lean': self.old + 'theorem extra : True := trivial\n'})['reason'],
                         'not-shorter')
        for removed in ('-- Credit: Original Author\n', '-- Source: Original work\n'):
            row = self.prepare({'proofs/existing.lean': self.new.replace(removed, '')})
            self.assertEqual(row['reason'], 'headers-removed')

    def test_unsupported_files_are_recorded_without_reads(self):
        for path, change, reason in [('README.md', 'MODIFIED', 'unsupported-path'),
                                     ('statements/a.lean', 'MODIFIED', 'unsupported-change'),
                                     ('proofs/a.lean', 'DELETED', 'unsupported-change'),
                                     ('proofs/a.lean', 'RENAMED', 'unsupported-change')]:
            row = ingest.prepare_file(self.repo, self.main, 'a' * 40, dict(path=path, changeType=change), {})
            self.assertEqual(row, dict(path=path, reason=reason))


if __name__ == '__main__':
    unittest.main()
