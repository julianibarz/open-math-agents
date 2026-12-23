"""Offline publisher-ON base-path regressions using sparse Git trees and real lint policy."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_publish as writer


class PublisherOnTests(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory(dir=ROOT)
        self.addCleanup(temporary.cleanup)
        self.repo = Path(temporary.name)
        self.git('init', '--quiet')
        (self.repo / 'tools').mkdir()
        shutil.copyfile(ROOT / 'tools/lint.py', self.repo / 'tools/lint.py')
        (self.repo / 'data').mkdir()
        (self.repo / 'data/twins.json').write_text(json.dumps({'pairs': [['A', 'B']]}))
        self.env = patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '1', 'GIT_NO_LAZY_FETCH': '1'})
        self.env.start()
        self.addCleanup(self.env.stop)
        self.empty = self.git('mktree', data=b'')
        self.blob = self.git('hash-object', '-w', '--stdin', data=b'fixture\n')

    def git(self, *args, data=None):
        return subprocess.check_output(['git', '--no-lazy-fetch', '-C', str(self.repo), *args],
                                       input=data, stderr=subprocess.DEVNULL).decode().strip()

    def tree(self, paths):
        groups = {}
        for path in paths:
            directory, name = path.split('/')
            groups.setdefault(directory, []).append(f'100644 blob {self.blob}\t{name}\n')
        entries = []
        for directory, files in sorted(groups.items()):
            tree = self.git('mktree', data=''.join(sorted(files)).encode())
            entries.append(f'040000 tree {tree}\t{directory}\n')
        return self.git('mktree', data=''.join(entries).encode())

    def row(self, path, lane='site', base=None):
        return dict(id=1, lane=lane, head='a' * 40, checked_base=base or self.empty,
                    landing={'claim': 'c1'}, files=[dict(path=path, blob=self.blob, mode='new')])

    def test_new_twin_step_and_reduction_rechecked_even_when_policy_unchanged(self):
        for lane in ('batch', 'site'):
            for path, proved in [('proofs/B.lean', 'proofs/A.lean'),
                                 ('proofs/A.R1.H1.R2.H2.lean', 'proofs/B.lean'),
                                 ('reductions/A.R1.lean', 'proofs/A.lean')]:
                with self.subTest(lane=lane, path=path):
                    main = self.tree([proved])
                    row = self.row(path, lane)
                    real_git = writer.git
                    with patch.object(writer, 'git', side_effect=lambda repo, *args, **kw:
                                      '' if args[0] == 'diff' else real_git(repo, *args, **kw)), \
                            patch.object(writer, 'relint', side_effect=AssertionError('full relint')):
                        reason = writer.lane_inputs_problem(self.repo, main, row, {}, set())
                    self.assertEqual(reason, f'already-proved {path}')
                    self.assertFalse((self.repo / proved).exists(), 'must read sparse base tree')
                    # A rejection goes through the normal whole-row lane requeue.
                    with patch.object(writer, 'store', return_value='t') as store:
                        writer.return_lane([row], reason)
                    self.assertIn(writer.literal(reason), store.call_args.args[0])

    def test_same_base_still_rechecks_already_proved(self):
        main = self.tree(['proofs/A.lean'])
        row = self.row('proofs/B.lean', base=main)
        self.assertEqual(writer.lane_inputs_problem(self.repo, main, row, {}, set()),
                         'already-proved proofs/B.lean')

    def test_statement_rows_do_not_abort_batch_or_site_siblings(self):
        for lane in ('batch', 'site'):
            with self.subTest(lane=lane):
                rows = [self.row('statements/X.lean', lane), self.row('proofs/B.lean', lane)]
                self.assertEqual([writer.lane_inputs_problem(self.repo, self.empty, row, {}, set())
                                  for row in rows], [None, None])

    def test_prior_member_in_same_push_counts_as_proved(self):
        row = self.row('proofs/B.lean')
        self.assertEqual(writer.lane_inputs_problem(self.repo, self.empty, row,
                                                   {'proofs/A.lean': self.blob}, set()),
                         'already-proved proofs/B.lean')

    def test_shorter_replacement_keeps_existing_file_exemption(self):
        main = self.tree(['proofs/A.lean', 'proofs/B.lean'])
        row = self.row('proofs/B.lean', base=main)
        row['files'][0]['mode'] = 'shorter'
        self.assertIsNone(writer.lane_inputs_problem(self.repo, main, row, {}, set()))

    def test_off_skips_new_check_byte_for_byte(self):
        row = self.row('proofs/B.lean', base=self.empty)
        with patch.dict(os.environ, {'OMA_PUBLISHER_MIRROR': '0'}), \
                patch.object(writer, 'lane_already_proved', side_effect=AssertionError('new check')):
            self.assertIsNone(writer.lane_inputs_problem(self.repo, self.empty, row, {}, set()))

    def test_missing_lint_policy_fails_closed(self):
        (self.repo / 'tools/lint.py').unlink()
        with self.assertRaises(subprocess.CalledProcessError):
            writer.lane_inputs_problem(self.repo, self.empty, self.row('proofs/B.lean'), {}, set())


if __name__ == '__main__':
    unittest.main()
