"""Offline PR intake regressions. Real temporary Git objects, mocked GH/store.

No network, database, or git commit; the optional SQL suite is separate.
"""
from copy import deepcopy
import json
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
import writer_admission
import writer_publish


def connection(nodes, more=False, cursor=None, total=None):
    value = dict(nodes=nodes, pageInfo=dict(hasNextPage=more, endCursor=cursor))
    if total is not None:
        value['totalCount'] = total
    return value


def pr(number=1, head='a' * 40, files=None, created='2026-12-01T00:00:00Z', **kwargs):
    files = files if files is not None else [dict(path='proofs/new.lean', changeType='ADDED')]
    return dict(number=number, headRefOid=head, baseRefName='main', isDraft=False,
                createdAt=created, files=connection(files, total=len(files)), **kwargs)


class Store:
    """Only the client protocol is mocked. SQL transaction/rank tests use PostgreSQL."""
    def __init__(self, mode='use', cursor=None):
        self.state = dict(mode=mode, generation=7, sweep=3, cursor=cursor,
                          scan_started='2026-12-17T00:00:00Z', last_created=None)
        self.pages, self.calls = [], []
        self.fail = False

    def __call__(self, query, **kwargs):
        self.calls.append(query)
        if 'pr_ingest_mode' in query:
            return json.dumps(self.state)
        if 'pr_ingest_begin' in query:
            self.state.update(generation=8, scan_started='2026-12-17T00:00:00Z')
            return json.dumps(self.state)
        if 'pr_ingest_page' in query:
            if self.fail:
                raise RuntimeError('lost acknowledgement')
            value = json.loads(bytes.fromhex(re.search(r"decode\('([0-9a-f]+)'", query)[1]).decode())
            self.pages.append(value)
            return 'complete' if value['complete'] else 'page'
        return ''


class ClientTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.base = self.root / 'base'
        (self.base / '.github').mkdir(parents=True)
        self.switch = self.base / '.github/pr-ingest'
        self.switch.write_text('use\n')
        self.store = Store()
        self.fetch = Mock()
        self.read = Mock(return_value=dict(pullRequests=connection([pr()])))
        git = patch.object(ingest, 'git', return_value='f' * 40)
        git.start()
        self.addCleanup(git.stop)
        prepare = patch.object(ingest, 'prepare_file', side_effect=lambda repo, main, head, f:
                               dict(path=f['path'], blob='b' * 40, mode='new', change=f['changeType']))
        prepare.start()
        self.addCleanup(prepare.stop)

    def run_page(self):
        return ingest.run_page(self.root, 'fixture/repo', self.read, self.store, self.fetch)

    def test_ascending_listing_and_saved_cursor(self):
        self.store.state['cursor'] = 'saved opaque cursor'
        self.read.return_value['pullRequests']['pageInfo'] = dict(hasNextPage=True, endCursor='next')
        self.assertEqual(self.run_page(), 'page')
        self.assertEqual(self.read.call_count, 1)
        _, query, variables, _ = self.read.call_args.args
        self.assertIn('baseRefName:"main",first:100', query)
        self.assertIn('field:CREATED_AT,direction:ASC', query)
        self.assertIn('files(first:100)', query)
        self.assertEqual(variables, dict(cursor='saved opaque cursor'))
        page = self.store.pages[0]
        self.assertEqual((page['cursor'], page['next_cursor'], page['generation']), ('saved opaque cursor', 'next', 7))

    def test_batch_and_single_files_share_queue_protocol(self):
        files = [dict(path=f'proofs/p{i}.lean', changeType='ADDED') for i in range(100)]
        self.read.return_value = dict(pullRequests=connection([pr(), pr(2, files=files)]))
        self.assertEqual(self.run_page(), 'complete')
        self.assertEqual([len(p['files']) for p in self.store.pages[0]['prs']], [1, 100])
        self.fetch.assert_called_once()
        self.assertEqual(len(self.fetch.call_args.args[1]), 2)

    def test_off_absent_malformed_no_external_reads(self):
        for raw in (b'off\n', b'use extra\n', b'\xff', b'use\nshadow', b'', b'USE'):
            self.switch.write_bytes(raw)
            self.assertEqual(self.run_page(), 'off')
        self.switch.unlink()
        self.assertEqual(self.run_page(), 'off')
        self.assertEqual(self.store.calls, [])
        self.read.assert_not_called()
        self.fetch.assert_not_called()

    def test_shadow_is_explicit_in_durable_mode(self):
        self.switch.write_text('shadow\n')
        self.store.state['mode'] = 'shadow'
        self.assertEqual(self.run_page(), 'complete')
        self.assertIn('736861646f77', self.store.calls[0])  # literal('shadow'), never guessed from response

    def test_new_runner_off_reconciles_store(self):
        self.switch.unlink()
        db = Mock(side_effect=['t', json.dumps(dict(mode='off'))])
        self.assertEqual(ingest.sync_mode(self.root, db, force=True), dict(mode='off'))
        self.assertEqual(db.call_count, 2)
        self.assertIn('pr_ingest_mode', db.call_args.args[0])

    def test_pre_migration_off_works_without_038(self):
        self.switch.unlink()
        db = Mock(return_value='f')
        self.assertIsNone(ingest.sync_mode(self.root, db, force=True))
        self.assertEqual(db.call_count, 1)

    def test_scan_start_is_saved_before_first_listing(self):
        self.store.state['scan_started'] = None
        self.run_page()
        self.assertIn('pr_ingest_begin', self.store.calls[1])
        self.assertEqual(self.store.pages[0]['generation'], 8)

    def test_unsorted_incomplete_and_repeated_pages_never_checkpoint(self):
        cases = [connection([pr(created='2026-12-02T00:00:00Z'), pr(2)]),
                 connection([pr(), pr()]), connection([], True, 'next'),
                 connection([pr()], True, 'old'), dict(nodes=[pr()])]
        self.store.state['cursor'] = 'old'
        for bad in cases:
            self.read.return_value = dict(pullRequests=bad)
            with self.assertRaises(ValueError):
                self.run_page()
        self.assertEqual(self.store.pages, [])

    def test_resume_order_rejects_regression_from_previous_page(self):
        self.store.state['last_created'] = '2026-12-02T00:00:00Z'
        with self.assertRaises(ValueError):
            self.run_page()
        self.assertEqual(self.store.pages, [])

    def test_failed_fetch_or_dedupe_cannot_advance_cursor(self):
        self.fetch.side_effect = RuntimeError('missing immutable head')
        with self.assertRaises(RuntimeError):
            self.run_page()
        self.fetch.side_effect = None
        with patch.object(ingest, 'prepare_file', side_effect=OSError('missing object')):
            with self.assertRaises(OSError):
                self.run_page()
        self.assertEqual(self.store.pages, [])

    def test_lost_store_reply_keeps_client_on_saved_cursor(self):
        self.store.fail = True
        with self.assertRaises(RuntimeError):
            self.run_page()
        self.assertIsNone(self.store.state['cursor'])
        self.assertEqual(self.store.pages, [])

    def test_missing_open_pr_restarts_scan_instead_of_releasing_path(self):
        state = dict(sweep=3, generation=7)
        db = Mock(side_effect=[json.dumps(dict(pr=19, head='a' * 40)), ''])
        read = Mock(return_value={'p19': dict(number=19, state='OPEN', baseRefName='main')})
        with self.assertRaises(RuntimeError):
            ingest.missing_prs(self.root, 'fixture/repo', state, set(), read, db)
        self.assertIn('pr_ingest_restart(7)', db.call_args.args[0])

    def test_only_positive_closure_releases_missing_pr(self):
        old = dict(pr=19, head='a' * 40)
        for status in ('CLOSED', 'MERGED'):
            db = Mock(return_value=json.dumps(old))
            read = Mock(return_value={'p19': dict(number=19, state=status, baseRefName='main')})
            self.assertEqual(ingest.missing_prs(self.root, 'fixture/repo', self.store.state, set(), read, db), [old])
        with self.assertRaises(ValueError):
            ingest.missing_prs(self.root, 'fixture/repo', self.store.state, set(), Mock(return_value={}), db)


class FilePaginationTest(unittest.TestCase):
    def test_more_than_100_files_is_complete_and_head_pinned(self):
        files = [dict(path=f'proofs/p{i}.lean', changeType='ADDED') for i in range(101)]
        first = pr(files=files[:100])
        first['files'] = connection(files[:100], True, 'f100', 101)
        last = deepcopy(first)
        last.update(state='OPEN', files=connection(files[100:], total=101))
        read = Mock(return_value=dict(pullRequest=last))
        self.assertEqual(ingest.all_files('fixture/repo', first, Path('/tmp'), read), files)
        self.assertEqual(read.call_args.args[2], dict(number=1, cursor='f100'))
        last['headRefOid'] = 'c' * 40
        with self.assertRaises(ValueError):
            ingest.all_files('fixture/repo', first, Path('/tmp'), read)

    def test_truncated_duplicate_and_null_file_lists_fail_closed(self):
        first = pr()
        invalid = [None, connection([None], total=1), connection([], total=1),
                   connection(first['files']['nodes'] * 2, total=2)]
        for value in invalid:
            first['files'] = value
            with self.assertRaises(ValueError):
                ingest.all_files('fixture/repo', first, Path('/tmp'), Mock())

    def test_partial_graphql_errors_are_never_coverage(self):
        replies = [dict(data=dict(repository=dict(nameWithOwner='fixture/repo')), errors=[dict(type='OTHER')]),
                   dict(data=dict(repository=dict(nameWithOwner='wrong/repo'))), [], None]
        with TemporaryDirectory() as directory:
            for reply in replies:
                run = subprocess.CompletedProcess([], 0, json.dumps(reply), '')
                with patch.object(ingest.subprocess, 'run', return_value=run):
                    with self.assertRaises((ValueError, RuntimeError)):
                        ingest.graphql('fixture/repo', ingest.QUERY, {}, Path(directory))

    def test_transport_rate_limits_reuse_intake_backoff(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            run = subprocess.CompletedProcess([], 1, '{}', 'gh: HTTP 429')
            with patch.object(ingest.subprocess, 'run', return_value=run):
                with self.assertRaises(RuntimeError):
                    ingest.graphql('fixture/repo', ingest.QUERY, {}, root)
            self.assertRegex((root / 'intake-429').read_text(), r'^\d+\n$')


class DedupeTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name) / 'base'
        self.repo.mkdir()
        self.git('init', '-q')
        self.git('config', 'user.name', 'Intake fixture')
        self.git('config', 'user.email', 'intake@example.invalid')
        (self.repo / 'tools').mkdir()
        shutil.copy(ROOT / 'tools/prooflen.py', self.repo / 'tools/prooflen.py')
        self.headers = '-- Credit: Original Author\n-- Source: Original work\n'
        self.old = self.headers + 'theorem old : True := by\n' + '  have h : True := trivial\n' * 30 + '  trivial\n'
        self.new = self.headers + 'theorem old : True := by trivial\n'
        self.main = self.commit({'proofs/existing.lean': self.old})

    def git(self, *args, data=None):
        return subprocess.check_output(['git', '-C', str(self.repo), *args], input=data, text=True).strip()

    def commit(self, contents):
        tree = {}
        for path, body in contents.items():
            directory, name = path.split('/')
            blob = self.git('hash-object', '-w', '--stdin', data=body)
            tree.setdefault(directory, []).append(f'100644 blob {blob}\t{name}\n')
        entries = [f"040000 tree {self.git('mktree', data=''.join(items))}\t{directory}\n"
                   for directory, items in tree.items()]
        root = self.git('mktree', data=''.join(entries))
        # Creates an isolated fixture object; never git commit or a worktree ref.
        return self.git('commit-tree', root, data='fixture\n')

    def prepare(self, contents, change='MODIFIED', path='proofs/existing.lean'):
        head = self.commit(contents)
        return ingest.prepare_file(self.repo, self.main, head, dict(path=path, changeType=change))

    def test_new_file_and_already_on_main(self):
        row = self.prepare({'proofs/new.lean': self.new}, 'ADDED', 'proofs/new.lean')
        self.assertEqual(row['mode'], 'new')
        self.assertNotIn('reason', row)
        row = self.prepare({'proofs/existing.lean': self.new}, 'ADDED')
        self.assertEqual(row['reason'], 'path-on-main')

    def test_prooflen_and_credit_source_rules_match_publisher(self):
        self.assertNotIn('reason', self.prepare({'proofs/existing.lean': self.new}))
        self.assertEqual(self.prepare({'proofs/existing.lean': self.old})['reason'], 'path-on-main')
        self.assertEqual(self.prepare({'proofs/existing.lean': self.old + 'theorem extra : True := trivial\n'})['reason'],
                         'not-shorter')
        for removed in ('-- Credit: Original Author\n', '-- Source: Original work\n'):
            row = self.prepare({'proofs/existing.lean': self.new.replace(removed, '')})
            self.assertEqual(row['reason'], 'headers-removed')

    def test_unsupported_files_are_recorded_not_queued(self):
        for path, change, reason in [('README.md', 'MODIFIED', 'unsupported-path'),
                                     ('statements/a.lean', 'MODIFIED', 'unsupported-change'),
                                     ('proofs/a.lean', 'DELETED', 'unsupported-change'),
                                     ('proofs/a.lean', 'RENAMED', 'unsupported-change')]:
            row = ingest.prepare_file(self.repo, self.main, 'a' * 40, dict(path=path, changeType=change))
            self.assertEqual(row['reason'], reason)
            self.assertNotIn('blob', row)

    def test_listed_head_missing_path_is_not_a_rejection(self):
        with self.assertRaises(ValueError):
            self.prepare({'proofs/another.lean': self.new}, 'ADDED', 'proofs/missing.lean')

    def test_existing_local_heads_do_not_fetch(self):
        with patch.object(ingest.subprocess, 'run', wraps=subprocess.run) as run:
            ingest.local_heads(self.repo, [pr(head=self.main)])
        self.assertFalse(any('fetch' in call.args[0] for call in run.call_args_list))


class LegacyReaderTest(unittest.TestCase):
    def test_reservations_are_not_returned_as_checked_lane_offers(self):
        rows = [dict(lane='batch', intake_pending=True, id=1), dict(lane='batch', id=2)]
        lanes = []
        with patch.object(writer_admission, 'store', return_value='\n'.join(map(json.dumps, rows))):
            self.assertEqual(writer_admission.waiting(lanes), [])
        self.assertEqual(lanes, [rows[1]])

    def test_publisher_syncs_watermark_before_selection_even_when_budget_paused(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'budget_low').touch()
            publisher = writer_publish.SolePublisher.__new__(writer_publish.SolePublisher)
            publisher.root, publisher.deadline = root, 1
            publisher.heartbeat = Mock()
            publisher.observe, publisher.turn = Mock(), Mock()
            with patch.object(writer_publish, 'publisher_control', return_value=(100, 999)), \
                 patch.object(writer_publish, 'current_plan', return_value=None), \
                 patch.object(ingest, 'sync_mode') as sync:
                self.assertEqual(publisher.step(), 10)
                sync.assert_called_once_with(root, db=writer_publish.store, force=True)
            publisher.observe.assert_not_called()
            publisher.turn.assert_not_called()


if __name__ == '__main__':
    unittest.main()
