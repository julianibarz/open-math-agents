"""Publisher credit uses local Git evidence; no HTTP, database or source fetches."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import credit_retries
import writer_credit as credit
from writer_layout import storage_path


class ShardCreditTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=ROOT)
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.repo = self.root / 'base'
        self.repo.mkdir()
        self.env = patch.dict(os.environ, OMA_PROOFS_SHARDED='1',
                              OMA_PUBLISHER_CREDIT_REPO=str(self.repo), GIT_ALLOW_PROTOCOL='file',
                              GIT_NO_LAZY_FETCH='1')
        self.env.start()
        self.addCleanup(self.env.stop)
        self.git('init', '--quiet')
        self.git('config', 'user.name', 'fixture')
        self.git('config', 'user.email', 'fixture@example.invalid')
        self.path = 'proofs/Example.foo.R12.H3.lean'
        self.storage = storage_path(self.path)
        self.data = b'example : True := by trivial\n'
        self.blob = self.git('hash-object', '-w', '--stdin', data=self.data)
        self.base = self.commit({})
        self.head = self.commit({self.path: self.blob}, self.base)
        self.merge = self.commit({self.storage: self.blob}, self.base, self.head)
        self.git('update-ref', 'refs/oma-publisher/main', self.merge)
        self.row = dict(id=1, pr=12, head=self.head, merge=self.merge)
        self.inputs = (dict(number=12, merged=True, merge_commit_sha=self.merge, base={'ref': 'main'}),
                       [dict(filename=self.path, status='added')])

    def git(self, *args, data=None):
        return subprocess.check_output(['git', '--no-lazy-fetch', '-C', str(self.repo), *args],
                                       input=data, stderr=subprocess.DEVNULL).decode().strip()

    def commit(self, files, *parents):
        with patch.dict(os.environ, GIT_INDEX_FILE=str(self.repo / '.git/fixture-index')):
            self.git('read-tree', '--empty')
            for path, blob in files.items():
                self.git('update-index', '--add', '--cacheinfo', f'100644,{blob},{path}')
            tree = self.git('write-tree')
        args = [item for parent in parents for item in ('-p', parent)]
        return self.git('commit-tree', tree, *args, '-m', 'proof (#12)')

    def replace_landing(self, files, parent=None, head=None):
        self.merge = self.commit(files, parent or self.base, head or self.head)
        self.row['merge'] = self.merge
        self.inputs[0]['merge_commit_sha'] = self.merge
        self.git('update-ref', 'refs/oma-publisher/main', self.merge)

    def test_local_source_and_both_pr_layouts_keep_logical_identity(self):
        for submitted_path in (self.path, self.storage):
            inputs = (self.inputs[0], [dict(filename=submitted_path, status='added')])
            normalized, source = credit.local_credit(self.root, self.row, inputs)
            self.assertEqual(normalized[1], [dict(filename=self.path, status='added')])
            self.assertEqual(source, (self.path, self.blob, self.data))
        sharded_head = self.commit({self.storage: self.blob}, self.base)
        self.row['head'] = sharded_head
        self.replace_landing({self.storage: self.blob}, head=sharded_head)
        with patch.object(credit, 'run_capped', side_effect=AssertionError('remote source query')):
            self.assertEqual(credit.merged_sources([self.row], {b'12': self.inputs}, root=self.root),
                             {b'12': (self.path, self.blob, self.data)})

    def test_serial_supplies_checked_source_and_logical_credit_files(self):
        real_run = subprocess.run
        seen = []

        def run(command, *args, **kwargs):
            if command[0] == 'git':
                return real_run(command, *args, **kwargs)
            env = kwargs['env']
            seen.append(json.loads(Path(env['CREDIT_FILES']).read_text()))
            self.assertEqual(Path(env['CREDIT_SOURCE_FILE']).read_bytes(), self.data)
            self.assertEqual(env['CREDIT_SOURCE_BLOB'], self.blob)
            self.assertEqual(Path(kwargs['cwd'], 'base', self.path).read_bytes(), self.data)
            return subprocess.CompletedProcess(command, 0, b'{"ok":true}', b'')

        with patch.object(credit.subprocess, 'run', side_effect=run):
            self.assertTrue(credit.settle(self.root, self.row, self.inputs))
        self.assertEqual(seen, [[dict(filename=self.path, status='added')]])

    def test_bulk_replacement_uses_incumbent_and_checked_source(self):
        old = self.git('hash-object', '-w', '--stdin', data=b'old proof\n')
        parent = self.commit({self.storage: old}, self.base)
        self.replace_landing({self.storage: self.blob}, parent=parent)
        seen = []

        def run(command, seconds, *, cwd, env):
            files = json.loads(Path(env['CREDIT_FILES']).read_text())
            seen.append(files)
            self.assertEqual(Path(env['CREDIT_SOURCE_FILE']).read_bytes(), self.data)
            payload = Path(env['CREDIT_PREPARE'])
            payload.write_text(json.dumps(dict(pr=12, files=files)))
            payload.with_name(payload.name + '.ledger').write_text('written')
            return subprocess.CompletedProcess(command, 0, b'', b'')

        with patch.object(credit, 'run_capped', side_effect=run):
            result = credit.prepare(self.root, self.row, self.inputs)
        self.assertEqual(result, dict(pr=12, files=[dict(filename=self.path, status='modified')]))
        self.assertEqual(seen, [result['files']])

    def assert_held(self):
        with patch.object(credit, 'run_capped', side_effect=AssertionError('credit/source call')):
            self.assertIsNone(credit.prepare(self.root, self.row, self.inputs))
            self.assertEqual(credit.merged_sources([self.row], {b'12': self.inputs}, root=self.root), {})
        real_run = subprocess.run

        def run(command, *args, **kwargs):
            if command[0] != 'git':
                self.fail('held serial credit invoked credit.sh')
            return real_run(command, *args, **kwargs)

        with patch.object(credit.subprocess, 'run', side_effect=run):
            self.assertFalse(credit.settle(self.root, self.row, self.inputs))

    def test_both_layouts_at_landing_never_credit(self):
        self.replace_landing({self.path: self.blob, self.storage: self.blob})
        self.assert_held()

    def test_both_layouts_on_later_main_never_credit(self):
        later = self.commit({self.path: self.blob, self.storage: self.blob}, self.merge)
        self.git('update-ref', 'refs/oma-publisher/main', later)
        self.assert_held()

    def test_missing_current_main_holds_without_source_fallback(self):
        self.git('update-ref', '-d', 'refs/oma-publisher/main')
        self.assert_held()

    def test_pure_move_and_unrelated_changes_never_credit(self):
        parent = self.commit({self.path: self.blob}, self.base)
        self.replace_landing({self.storage: self.blob}, parent=parent)
        self.assert_held()
        self.replace_landing({self.storage: self.blob, 'extra.txt': self.blob})
        self.assert_held()

    def test_mismatched_head_or_missing_local_objects_hold(self):
        other = self.git('hash-object', '-w', '--stdin', data=b'other bytes\n')
        self.replace_landing({self.storage: other})
        self.assert_held()
        self.row['merge'] = '1' * 40
        self.inputs[0]['merge_commit_sha'] = self.row['merge']
        self.assert_held()

    def test_wrong_shard_identity_holds(self):
        self.inputs[1][0]['filename'] = 'proofs/zz/' + Path(self.path).name
        self.assert_held()

    def test_switch_off_does_not_read_local_credit_evidence(self):
        with patch.dict(os.environ, OMA_PROOFS_SHARDED='0'), \
                patch.object(credit, 'local_credit', side_effect=AssertionError('enabled helper')), \
                patch.object(credit.subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, b'{"ok":true}')):
            self.assertTrue(credit.settle(self.root, self.row, self.inputs))

    def test_publisher_handoff_passes_checkout_only_when_enabled(self):
        import writer_publish
        publisher = writer_publish.SolePublisher.__new__(writer_publish.SolePublisher)
        publisher.root, publisher.repo, publisher.credit = self.root, self.repo, None
        for value in ('0', '1'):
            publisher.credit_process = None
            with patch.dict(os.environ, OMA_PROOFS_SHARDED=value), patch.object(writer_publish.subprocess, 'Popen') as start:
                publisher.hand_off_credit()
                options = start.call_args.kwargs
                if value == '1':
                    self.assertEqual(options['env']['OMA_PUBLISHER_CREDIT_REPO'], str(self.repo))
                else:
                    self.assertNotIn('env', options)

    def test_confirmation_advances_credit_ref_before_rows_become_claimable(self):
        import writer_publish as writer
        self.git('update-ref', writer.writer_finalize.MAIN_REF, self.base)
        plan = dict(main_after=self.merge, journal_before=None, journal_after='a' * 40, members=[])
        tips = {writer.MAIN: self.merge, writer.JOURNAL: 'a' * 40, writer.OWNER: None}
        def confirm(*args):
            self.assertEqual(self.git('rev-parse', writer.writer_finalize.MAIN_REF), self.merge)
            self.assertEqual(credit.local_credit(self.root, self.row, self.inputs)[1][2], self.data)
            return 't'
        for mirror in ('0', '1'):
            with patch.dict(os.environ, OMA_PUBLISHER_MIRROR=mirror), \
                    patch.object(writer, 'store_members', side_effect=confirm):
                self.assertTrue(writer.reconcile(self.repo, plan, tips, True))

    def test_nonmirror_credit_holds_until_bounded_landing_parents_are_local(self):
        import writer_publish as writer
        remote = self.root / 'remote'
        subprocess.check_call(['git', 'init', '--bare', '--quiet', str(remote)])
        self.git('remote', 'add', 'origin', str(remote))
        self.git('push', '--quiet', 'origin', self.merge + ':refs/heads/main')
        self.git('update-ref', writer.writer_finalize.MAIN_REF, self.base)
        with patch.dict(os.environ, OMA_PUBLISHER_MIRROR='0'):
            writer.fetch_refs(self.repo, [writer.MAIN])
            self.assertEqual(self.git('rev-parse', writer.writer_finalize.MAIN_REF), self.merge)
            self.assertTrue(credit.checkout_ready())
            self.assert_held()
            # Repair only this landing's immediate parents, never all history.
            writer.fetch_refs(self.repo, [self.merge], depth=2)
            self.assertEqual(self.git('show', '-s', '--format=%P', self.merge), self.base + ' ' + self.head)
            self.assertEqual(credit.local_credit(self.root, self.row, self.inputs)[1][2], self.data)

    def test_disabled_fetch_and_confirmation_keep_legacy_calls(self):
        import writer_publish as writer
        with patch.dict(os.environ, OMA_PROOFS_SHARDED='0', OMA_PUBLISHER_MIRROR='0'), \
                patch.object(writer.subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, '', '')) as run:
            writer.fetch_refs(self.repo, [writer.MAIN])
            self.assertEqual(run.call_args.args[0], ['timeout', '-k', '5', '35', 'git', '-C', str(self.repo),
                             'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', '--depth=1', 'origin', writer.MAIN])

    def test_older_fork_observation_and_pr_fetch_do_not_fetch_root(self):
        import writer_publish as writer
        remote = self.root / 'remote'
        subprocess.check_call(['git', 'init', '--bare', '--quiet', str(remote)])
        self.git('remote', 'add', 'origin', str(remote))
        history = [self.base]  # c0 through c9; the PR forks before the checkout boundary.
        for _ in range(9):
            history.append(self.commit({}, history[-1]))
        self.git('push', '--quiet', 'origin', history[9] + ':' + writer.MAIN,
                 history[2] + ':' + writer.OWNER)
        observation, pr_checkout = self.root / 'observation', self.root / 'pr'
        for checkout in (observation, pr_checkout):
            subprocess.check_call(['git', 'clone', '--quiet', '--depth=1', '--no-checkout', '--branch=main',
                                   remote.as_uri(), str(checkout)])
        head = self.commit({self.path: self.blob}, history[2])
        merge = self.commit({self.storage: self.blob}, history[9], head)
        self.git('push', '--quiet', 'origin', merge + ':' + writer.MAIN, head + ':refs/pull/13/head')

        def root_is_absent(checkout):
            result = subprocess.run(['git', '-C', str(checkout), 'cat-file', '-e', history[0]],
                                    capture_output=True, timeout=5)
            self.assertNotEqual(result.returncode, 0, 'fetch crossed the pre-startup PR fork back to c0')

        with patch.dict(os.environ, OMA_PUBLISHER_MIRROR='0', OMA_PUBLISHER_CREDIT_REPO=str(observation)):
            tips = writer.remote_tips(observation, require_owner=False)
            self.assertEqual(tips[writer.MAIN], merge)
            root_is_absent(observation)
            writer.fetch_refs(pr_checkout, ['refs/pull/13/head'])
            self.assertEqual(writer.local_commits(pr_checkout, {head}), {head})
            root_is_absent(pr_checkout)
            writer.fetch_refs(pr_checkout, [writer.OWNER])
            self.assertEqual(writer.local_commits(pr_checkout, {history[2]}), {history[2]})
            root_is_absent(pr_checkout)

            row = dict(id=2, pr=13, head=head, merge=merge)
            inputs = (dict(number=13, merged=True, merge_commit_sha=merge, base={'ref': 'main'}),
                      [dict(filename=self.path, status='added')])
            self.assertTrue(credit.checkout_ready())
            self.assertFalse(credit.settle(self.root, row, inputs))
            # This landing needs just its two parents, independent of the fork's age.
            writer.fetch_refs(observation, [merge], depth=2)
            root_is_absent(observation)
            self.assertEqual(credit.local_credit(self.root, row, inputs)[1],
                             (self.path, self.blob, self.data))

    def test_shallow_nonmirror_observes_publishes_and_holds_only_old_credit(self):
        import writer_publish as writer
        remote, checkout = self.root / 'remote', self.root / 'recovery'
        subprocess.check_call(['git', 'init', '--bare', '--quiet', str(remote)])
        self.git('remote', 'add', 'origin', str(remote))
        self.git('push', '--quiet', 'origin', self.merge + ':refs/heads/main', self.merge + ':' + writer.OWNER)
        subprocess.check_call(['git', 'clone', '--quiet', '--depth=1', '--no-checkout', '--branch=main',
                               remote.as_uri(), str(checkout)])
        self.assertTrue((checkout / '.git/shallow').is_file())
        with patch.dict(os.environ, OMA_PUBLISHER_MIRROR='0', OMA_PUBLISHER_CREDIT_REPO=str(checkout)):
            publisher = writer.SolePublisher.__new__(writer.SolePublisher)
            publisher.root, publisher.repo = self.root, checkout
            publisher.mirror, publisher.owner = None, self.merge
            with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as fetch:
                publisher.observe()
                fetch.assert_not_called()  # Existing main needs no history repair.
            self.assertEqual(publisher.tips[writer.MAIN], self.merge)
            self.assertTrue(credit.checkout_ready())
            self.assert_held()  # Its landing is the shallow boundary; parents are unavailable.

            later = self.commit({self.storage: self.blob}, self.merge)
            self.git('push', '--quiet', 'origin', later + ':refs/heads/main')
            path = 'proofs/New.lean'
            head = self.commit({self.storage: self.blob, path: self.blob}, later)
            self.git('push', '--quiet', 'origin', head + ':refs/pull/13/head')
            with patch.object(writer.subprocess, 'run', wraps=subprocess.run) as run:
                publisher.observe()  # Missing main and PR heads each get depth 1.
                writer.fetch_refs(checkout, ['refs/pull/13/head'])
            fetches = [call.args[0] for call in run.call_args_list if 'fetch' in call.args[0]]
            self.assertEqual(len(fetches), 2)
            self.assertTrue(all('--depth=1' in cmd and '--unshallow' not in cmd for cmd in fetches))
            self.assertEqual(publisher.tips[writer.MAIN], later)
            landing = writer.lane_commit(checkout, later, [dict(path=path, blob=self.blob, mode='new')],
                                         'proof (#13)', head)
            writer.git(checkout, 'push', '--quiet', 'origin', landing + ':refs/heads/main')
            publisher.observe()
            self.assertEqual(publisher.tips[writer.MAIN], landing)
            self.assertEqual(set((checkout / '.git/shallow').read_text().splitlines()),
                             {self.merge, later, head})
            row = dict(id=2, pr=13, head=head, merge=landing)
            inputs = (dict(number=13, merged=True, merge_commit_sha=landing, base={'ref': 'main'}),
                      [dict(filename=path, status='added')])
            self.assertEqual(credit.local_credit(self.root, row, inputs)[1], (path, self.blob, self.data))

            real_run = subprocess.run
            def run_credit(command, *args, **kwargs):
                if command[0] == 'git':
                    return real_run(command, *args, **kwargs)
                self.assertEqual(kwargs['env']['MERGE_SHA'], landing)
                return subprocess.CompletedProcess(command, 0, b'{"ok":true}', b'')
            with patch.dict(os.environ, OMA_CREDIT_BATCH='0'), \
                    patch.object(credit, 'claim', return_value=[self.row, row]), \
                    patch.object(credit, 'inputs_for', return_value={b'12': self.inputs, b'13': inputs}), \
                    patch.object(credit, 'store', return_value='t') as ack, \
                    patch.object(credit.subprocess, 'run', side_effect=run_credit):
                self.assertEqual(credit.process(self.root), (2, 1))
                ack.assert_called_once()
                self.assertIn('acknowledge_credit(2,', ack.call_args.args[0])

    def test_bootstrap_credit_pass_leaves_rows_unclaimed_until_checkout_is_ready(self):
        self.assertTrue(credit.checkout_ready())
        with patch.object(credit, 'claim', side_effect=AssertionError('bootstrap claimed rows')):
            with patch.dict(os.environ, OMA_PUBLISHER_CREDIT_REPO=''):
                self.assertEqual(credit.process(self.root), (0, 0))
            self.git('update-ref', '-d', 'refs/oma-publisher/main')
            self.assertEqual(credit.process(self.root), (0, 0))
            self.git('update-ref', 'refs/oma-publisher/main', self.merge)
        shallow = self.repo / '.git/shallow'
        shallow.write_text(self.merge + '\n')
        self.assertTrue(credit.checkout_ready())
        with patch.dict(os.environ, OMA_CREDIT_BATCH='0'), patch.object(credit, 'claim', return_value=[]) as claim:
            self.assertEqual(credit.process(self.root), (0, 0))
            claim.assert_called_once()
        with patch.dict(os.environ, OMA_PROOFS_SHARDED='0', OMA_CREDIT_BATCH='0'), \
                patch.object(credit, 'checkout_ready', side_effect=AssertionError('disabled checkout read')), \
                patch.object(credit, 'claim', return_value=[]):
            self.assertEqual(credit.process(self.root), (0, 0))

    def test_metadata_reader_normalizes_only_enabled_proofs(self):
        node = dict(number=12, merged=True, mergedAt='2026-12-23T00:00:00Z',
                    createdAt='2026-12-22T00:00:00Z', baseRefName='main', mergeCommit={'oid': self.merge},
                    url='https://github.com/o/r/pull/12', author={'__typename': 'User', 'login': 'alice'},
                    body='', changedFiles=1,
                    files={'totalCount': 1, 'nodes': [{'path': self.storage, 'changeType': 'ADDED'}]})
        self.assertIsNone(credit_retries.merged_input('o/r', b'12', node))
        self.assertEqual(credit_retries.merged_input('o/r', b'12', node, logical_proofs=True)[1][0]['filename'], self.path)
        node['files']['nodes'][0]['path'] = self.path
        self.assertEqual(credit_retries.merged_input('o/r', b'12', node, logical_proofs=True)[1][0]['filename'], self.path)
        node['files']['nodes'][0]['path'] = 'proofs/zz/' + Path(self.path).name
        self.assertIsNone(credit_retries.merged_input('o/r', b'12', node, logical_proofs=True))
        node['files']['nodes'][0]['path'] = self.storage
        with patch.dict(os.environ, OMA_PROOFS_SHARDED='0'):
            self.assertIsNone(credit_retries.merged_input('o/r', b'12', node, logical_proofs=True))
        for value in ('0', '1'):
            with patch.dict(os.environ, OMA_PROOFS_SHARDED=value), patch.object(credit, 'batch_inputs', return_value={}) as read:
                credit.inputs_for([self.row])
                self.assertEqual(read.call_args.kwargs.get('logical_proofs', False), value == '1')


if __name__ == '__main__':
    unittest.main()
