"""Logical main snapshots, conflict isolation and the 81,000-proof bulk move."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import main_sync as sync
from writer_layout import storage_path


class ShardSyncTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=ROOT)
        self.addCleanup(tmp.cleanup)
        self.repo = tmp.name
        env = patch.dict(os.environ, OMA_PROOFS_SHARDED='1', GIT_ALLOW_PROTOCOL='file', GIT_NO_LAZY_FETCH='1')
        env.start()
        self.addCleanup(env.stop)
        self.git('init', '-q')
        self.git('config', 'user.name', 'Fixture')
        self.git('config', 'user.email', 'fixture@example.invalid')
        self.blob = self.git('hash-object', '-w', '--stdin', data=b'example : True := by trivial\n')

    def git(self, *args, data=None):
        return subprocess.check_output(['git', '--no-lazy-fetch', '-C', self.repo, *args],
                                       input=data, stderr=subprocess.DEVNULL).decode().strip()

    def commit(self, paths, parent=None):
        # Build trees in memory, never materialize the synthetic proof files.
        root = {}
        for path in paths:
            node = root
            for component in path.split('/')[:-1]:
                node = node.setdefault(component, {})
            node[path.split('/')[-1]] = self.blob
        def tree(node):
            records = [f'040000 tree {tree(value)}\t{name}\n' if isinstance(value, dict)
                       else f'100644 blob {value}\t{name}\n' for name, value in sorted(node.items())]
            return self.git('mktree', data=''.join(records).encode())
        return self.git('commit-tree', tree(root), *(['-p', parent] if parent else []), '-m', 'fixture')

    def test_81000_name_pure_move_has_no_logical_delta_and_bounded_argv(self):
        paths = [f'proofs/Synthetic_{i:05d}.R12.H3.lean' for i in range(81000)]
        base = self.commit(paths)
        moved = self.commit(map(storage_path, paths), base)
        with patch.object(sync, 'git', wraps=sync.git) as read:
            self.assertEqual(sync.delta(self.repo, base, moved), ({}, {}, []))
        trees = [call.args for call in read.call_args_list if call.args[1] == 'ls-tree']
        self.assertEqual(len(trees), 2)
        self.assertTrue(all(len(args) < 520 and sum(len(str(a)) + 1 for a in args) < 65000 for args in trees))

    def test_conflicts_keep_presence_without_lengths_and_recover_independently(self):
        a, b = 'proofs/A.lean', 'proofs/B.lean'
        base = self.commit([a])
        conflict = self.commit([a, storage_path(a), storage_path(b)], base)
        files = sync.files_of(self.repo, conflict)
        self.assertEqual(files.conflicts, {a})
        with patch.object(sync, 'norm_lens', return_value={self.blob: 17}):
            _, _, added, removed = sync.plan(self.repo, conflict, base)
        self.assertEqual(removed, [])
        self.assertEqual({row['path']: row['normLen'] for row in added}, {a: None, b: 17})
        fixed = self.commit([storage_path(a), storage_path(b)], conflict)
        self.assertEqual(sync.delta(self.repo, conflict, fixed), ({}, {a: self.blob}, []))
        with patch.object(sync, 'norm_lens', return_value={self.blob: 17}):
            self.assertEqual(sync.plan(self.repo, conflict, conflict, backfill=[(a, self.blob)])[2], [])

    def test_misplaced_paths_added_then_deleted_do_not_affect_canonical_stems(self):
        a, b = 'proofs/A.lean', 'proofs/B.lean'
        wrong = '00' if storage_path(a).split('/')[1] != '00' else 'ff'
        invalid = [f'proofs/{wrong}/A.lean', 'proofs/tmp/A.lean', 'proofs/bad name.lean',
                   'proofs/é.lean', 'proofs/00/bad name.lean', 'proofs/tmp/x.lean/child.lean']
        base = self.commit([storage_path(a)])
        added = self.commit([storage_path(a), storage_path(b), *invalid], base)
        deleted = self.commit([storage_path(a), storage_path(b)], added)
        for commit in (added, deleted):
            files = sync.files_of(self.repo, commit)
            self.assertEqual(files, {a: self.blob, b: self.blob})
            self.assertEqual(files.conflicts, set())
            with patch.object(sync, 'norm_lens', return_value={self.blob: 17}):
                rows = sync.plan(self.repo, commit, None)[2]
            self.assertEqual({row['path']: row['normLen'] for row in rows}, {a: 17, b: 17})
        self.assertEqual(sync.delta(self.repo, base, added), ({b: self.blob}, {}, []))
        self.assertEqual(sync.delta(self.repo, added, deleted), ({}, {}, []))

    def test_off_snapshot_delta_and_payload_match_starting_commit(self):
        baseline = types.ModuleType('main_sync_baseline')
        baseline.__file__ = str(ROOT / 'tools/main_sync.py')
        source = subprocess.check_output(['git', '--no-lazy-fetch', '-C', str(ROOT),
                                          'show', '5cb9ea8:tools/main_sync.py'])
        exec(compile(source, baseline.__file__, 'exec'), baseline.__dict__)
        base = self.commit(['proofs/A.lean'])
        tip = self.commit(['proofs/B.lean'], base)
        for value in ('', '0', 'true'):
            with patch.dict(os.environ, OMA_PROOFS_SHARDED=value, OMA_SHARD_READ='1'), \
                    patch.object(sync, 'git', wraps=sync.git) as actual, \
                    patch.object(baseline, 'git', wraps=baseline.git) as original:
                self.assertEqual(sync.files_of(self.repo, tip), baseline.files_of(self.repo, tip))
                self.assertEqual(sync.delta(self.repo, base, tip), baseline.delta(self.repo, base, tip))
                now = sync.plan(self.repo, tip, base, end=1)
                old = baseline.plan(self.repo, tip, base, end=1)
                self.assertEqual(sync.chunks(*now), baseline.chunks(*old))
                self.assertEqual(actual.call_args_list, original.call_args_list)

    def test_directory_alternate_holds_only_its_stem_even_with_lean_children(self):
        a, b = 'proofs/A.lean', 'proofs/B.lean'
        base = self.commit([a])
        conflict = self.commit([a, storage_path(a) + '/child.lean', storage_path(b)], base)
        self.assertEqual(sync.files_of(self.repo, conflict).conflicts, {a})
        _, _, rows, removed = sync.plan(self.repo, conflict, base, end=1)
        self.assertEqual({row['path'] for row in rows}, {a, b})
        self.assertIsNone(next(row['normLen'] for row in rows if row['path'] == a))
        self.assertEqual(removed, [])


if __name__ == '__main__':
    unittest.main()
