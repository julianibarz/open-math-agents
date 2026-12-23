"""Offline proof-layout admission and logical filing-order regressions."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_admission as admission
import writer_layout as layout
import writer_paths as paths
import writer_publish as publisher
from merger_turn import WriterTurn, writer_turn_clear


class Admission(unittest.TestCase):
    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.repo), *args], text=True,
                                       stderr=subprocess.PIPE).strip()

    def setUp(self):
        temporary = TemporaryDirectory(prefix='.shard-admission-', dir=ROOT)
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        self.repo = self.work / 'base'
        self.repo.mkdir()
        self.env = patch.dict(os.environ, OMA_PROOFS_SHARDED='1', GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='file')
        self.env.start()
        self.addCleanup(self.env.stop)
        self.git('init', '-q')
        self.git('config', 'user.name', 'Fixture')
        self.git('config', 'user.email', 'fixture@example.invalid')
        (self.repo / 'tools').mkdir()
        (self.repo / 'tools/lint.py').write_text('# fixture\n')
        (self.repo / 'data').mkdir()
        (self.repo / 'data/catalog.json').write_text('{}\n')
        self.git('add', 'tools', 'data')
        self.git('commit', '-qm', 'base')
        self.base = self.git('rev-parse', 'HEAD')
        self.logical = 'proofs/Erdos.example.R12.H3.lean'
        self.physical = layout.storage_path(self.logical)
        target = self.repo / self.physical
        target.parent.mkdir(parents=True)
        target.write_text('-- checked fixture\n')
        self.git('add', self.physical)
        self.git('commit', '-qm', 'head')
        self.head = self.git('rev-parse', 'HEAD')
        self.blob = self.git('rev-parse', f'{self.head}:{self.physical}')
        self.git('reset', '-q', '--mixed', self.base)
        (self.work / 'artifact').mkdir()
        (self.work / 'artifact/pr.txt').write_text('19\n')
        (self.work / 'artifact/verdict.json').write_text('{"verdict":"accepted"}\n')
        (self.work / 'writer-lint-base').write_text(self.base + '\n')
        self.lint = self.work / 'lint.json'
        self.lint.write_text(json.dumps(dict(ok=True, file=self.physical)))
        self.row = self.work / '50.1'
        self.save_row()

    def save_row(self):
        self.queue_row = f'50\t{self.head}\t1\turl\ttime\tsuccess\tFixture'
        self.row.write_text(self.queue_row + '\n')

    def request(self, path=None):
        return admission.checked_request(self.work, self.row, '19', self.head,
                                         path or self.logical, 'new', self.lint)

    def test_logical_admission_reads_sharded_head_and_trusted_lint(self):
        request = self.request()
        self.assertEqual((request['path'], request['blob'], request['queue_row']),
                         (self.logical, self.blob, self.queue_row))

    def test_physical_admission_emits_only_logical_identity(self):
        request = self.request(self.physical)
        self.assertEqual(request['path'], self.logical)
        self.assertNotIn(self.physical, json.dumps(request))

    def test_head_with_both_layouts_holds_identical_blobs(self):
        (self.repo / self.logical).write_text('-- checked fixture\n')
        self.git('add', self.logical, self.physical)
        self.git('commit', '-qm', 'dual head')
        self.head = self.git('rev-parse', 'HEAD')
        self.save_row()
        self.git('reset', '-q', '--mixed', self.base)
        (self.repo / self.logical).unlink()
        with self.assertRaisesRegex(admission.Refusal, 'conflicting proof storage'):
            self.request()

    def test_checked_base_with_both_layouts_holds(self):
        (self.repo / self.logical).write_text('-- old fixture\n')
        self.git('add', self.logical, self.physical)
        self.git('commit', '-qm', 'dual checked base')
        checked = self.git('rev-parse', 'HEAD')
        (self.work / 'writer-lint-base').write_text(checked + '\n')
        self.git('reset', '-q', '--mixed', self.base)
        (self.repo / self.logical).unlink()
        with self.assertRaisesRegex(admission.Refusal, 'conflicting proof storage'):
            self.request()

    def test_worktree_opposite_symlink_holds(self):
        (self.repo / self.logical).symlink_to('missing')
        with self.assertRaisesRegex(admission.Refusal, 'conflicting proof storage'):
            self.request()

    def test_sharded_linted_bytes_must_match_head(self):
        (self.repo / self.physical).write_text('-- changed after lint\n')
        with self.assertRaisesRegex(admission.Refusal, 'differs from the head blob'):
            self.request()

    def test_wrong_shard_is_refused(self):
        wrong = self.physical.replace('/' + self.physical.split('/')[1] + '/', '/ff/')
        if wrong == self.physical:
            wrong = wrong.replace('/ff/', '/00/')
        with self.assertRaisesRegex(admission.Refusal, 'invalid proof storage'):
            self.request(wrong)

    def test_review_state_accepts_either_layout_and_queries_logical_path(self):
        for path in (self.logical, self.physical):
            with patch.object(admission, 'store', return_value='pending') as query:
                self.assertEqual(admission.review_state(19, self.head, path), 'pending')
                self.assertIn(admission.literal(self.logical), query.call_args.args[0])
                self.assertNotIn(self.physical, query.call_args.args[0])
        with patch.object(admission, 'store', side_effect=AssertionError('invalid path queried')):
            with self.assertRaises(admission.Refusal):
                admission.review_state(19, self.head, 'proofs/zz/' + Path(self.logical).name)
            with patch.dict(os.environ, OMA_PROOFS_SHARDED='0'), self.assertRaises(admission.Refusal):
                admission.review_state(19, self.head, self.physical)

    def test_intake_and_api_evidence_match_either_candidate(self):
        self.head = '1' * 40  # A missing immutable head: use the checked local blob.
        self.save_row()
        for name in ('intake-evidence', 'api-evidence'):
            evidence = self.work / name
            for offered, recorded in ((self.logical, self.physical), (self.physical, self.logical)):
                evidence.write_text(f'{self.head}\t{recorded}\t{self.blob}\n')
                self.assertEqual(self.request(offered)['path'], self.logical)
            evidence.write_text(f'{self.head}\tproofs/zz/{Path(self.logical).name}\t{self.blob}\n')
            with self.assertRaises(admission.Refusal):
                self.request()
            evidence.unlink()

    def test_switch_off_matches_original_request_and_git_trace(self):
        # Compare against the untouched starting HEAD, including command order.
        original = subprocess.check_output(['git', '-C', str(ROOT), 'show',
                                            '5cb9ea8:tools/writer_admission.py'], text=True,
                                           env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'})
        baseline = types.ModuleType('writer_admission_baseline')
        baseline.__file__ = str(ROOT / 'tools/writer_admission.py')
        exec(compile(original, baseline.__file__, 'exec'), baseline.__dict__)
        (self.repo / self.physical).rename(self.repo / self.logical)
        self.lint.write_text(json.dumps(dict(ok=True, file=self.logical)))
        self.git('add', self.logical)
        self.git('commit', '-qm', 'flat head')
        self.head = self.git('rev-parse', 'HEAD')
        self.save_row()
        self.git('reset', '-q', '--mixed', self.base)
        args = (self.work, self.row, '19', self.head, self.logical, 'new', self.lint)
        with patch.dict(os.environ, OMA_PROOFS_SHARDED='0', OMA_SHARD_READ='1'), \
                patch.object(admission, 'git', wraps=admission.git) as actual_git, \
                patch.object(baseline, 'git', wraps=baseline.git) as old_git:
            self.assertEqual(admission.checked_request(*args), baseline.checked_request(*args))
            self.assertEqual(actual_git.call_args_list, old_git.call_args_list)


class Ordering(unittest.TestCase):
    def setUp(self):
        enabled = patch.dict(os.environ, OMA_PROOFS_SHARDED='1')
        enabled.start()
        self.addCleanup(enabled.stop)
        self.head = '1' * 40
        self.logical = 'proofs/Erdos.example.R12.H3.lean'
        self.physical = layout.storage_path(self.logical)
        self.turn = WriterTurn(1, '', head=self.head)
        self.row = dict(pr=2, path=self.logical)

    def refresh(self, answer):
        presence, requests = {}, []
        def read(repo, pairs):
            requests.append(pairs)
            return answer
        paths.refresh('fixture/repo', [self.turn], [self.row], presence, read)
        self.assertEqual(requests, [[(self.head, self.physical), (self.head, self.logical)]])
        return presence

    def test_sharded_only_head_reserves_logical_path(self):
        presence = self.refresh({(self.head, self.physical): True, (self.head, self.logical): False})
        self.assertEqual(presence, {(self.head, self.logical): True})
        self.assertFalse(writer_turn_clear([self.turn], 2, self.logical, presence))

    def test_flat_only_head_reserves_logical_path(self):
        self.assertEqual(self.refresh({(self.head, self.physical): False, (self.head, self.logical): True}),
                         {(self.head, self.logical): True})

    def test_both_absent_releases_logical_path(self):
        presence = self.refresh({(self.head, self.physical): False, (self.head, self.logical): False})
        self.assertTrue(writer_turn_clear([self.turn], 2, self.logical, presence))

    def test_partial_negative_does_not_release_order(self):
        presence = self.refresh({(self.head, self.logical): False})
        self.assertEqual(presence, {})
        self.assertFalse(writer_turn_clear([self.turn], 2, self.logical, presence))

    def test_dual_layout_head_still_reserves_one_logical_key(self):
        self.assertEqual(self.refresh({(self.head, self.physical): True, (self.head, self.logical): True}),
                         {(self.head, self.logical): True})

    def test_request_allowance_counts_physical_lookups_and_caches_logically(self):
        rows = [dict(pr=2, path=f'proofs/P{i}.lean') for i in range(20)]
        requests, presence = [], {}
        def read(repo, pairs):
            requests.append(pairs)
            return dict.fromkeys(pairs, False)
        paths.refresh('fixture/repo', [self.turn], rows, presence, read)
        self.assertEqual(len(requests[0]), paths.MAX_LOOKUPS)
        self.assertEqual(len(presence), paths.MAX_LOOKUPS // 2)
        self.assertTrue(all(path.count('/') == 1 for _, path in presence))
        paths.refresh('fixture/repo', [self.turn], rows, presence, read)
        self.assertEqual(len(requests[1]), 16)
        self.assertEqual(len(presence), 20)

    def test_switch_off_uses_original_single_lookup(self):
        requested, presence = [], {}
        def read(repo, pairs):
            requested.extend(pairs)
            return dict.fromkeys(pairs, False)
        with patch.dict(os.environ, OMA_PROOFS_SHARDED='0', OMA_SHARD_READ='1'):
            paths.refresh('fixture/repo', [self.turn], [self.row], presence, read)
        self.assertEqual(requested, [(self.head, self.logical)])
        self.assertEqual(presence, {(self.head, self.logical): False})

    def test_known_sharded_worker_lease_blocks_logical_candidate(self):
        turn = self.turn._replace(path=self.physical)
        self.assertFalse(publisher.writer_turn_clear([turn], 2, self.logical))
        blocker = publisher.first_writer_blocker([turn], 2, self.logical, {})
        self.assertEqual(blocker.path, self.logical)
        self.assertTrue(publisher.writer_turn_clear([turn], 2, 'proofs/unrelated.lean'))

    def test_invalid_shard_lease_holds_despite_cached_absence(self):
        wrong = self.physical.replace('/' + self.physical.split('/')[1] + '/', '/xx/')
        turn = self.turn._replace(path=wrong, problem='unrelated')
        presence = {(self.head, self.logical): False}
        self.assertIs(publisher.first_writer_blocker([turn], 2, self.logical, presence), turn)
        self.assertFalse(publisher.writer_turn_clear([turn], 2, self.logical, presence))
        self.assertTrue(publisher.writer_turn_clear([turn._replace(number=3)], 2, self.logical, presence))

    def test_candidate_scan_and_final_check_share_normalized_ownership(self):
        row = dict(self.row, head='2' * 40)
        turn = self.turn._replace(path=self.physical)
        selected, scanned, blocked, _ = publisher.scan_candidates([row], 1, [turn], set())
        self.assertEqual((selected, scanned, blocked), ([], 1, 1))
        self.assertFalse(publisher.writer_turn_clear([turn], row['pr'], row['path']))

    def test_switch_off_ownership_calls_legacy_comparators(self):
        turn = self.turn._replace(path=self.physical)
        with patch.dict(os.environ, OMA_PROOFS_SHARDED='0'), \
                patch.object(publisher, '_first_writer_blocker', wraps=publisher._first_writer_blocker) as block, \
                patch.object(publisher, '_writer_turn_clear', wraps=publisher._writer_turn_clear) as clear:
            self.assertIsNone(publisher.first_writer_blocker([turn], 2, self.logical, {}))
            self.assertTrue(publisher.writer_turn_clear([turn], 2, self.logical))
            block.assert_called_once_with([turn], 2, self.logical, {}, use_checked_problem=True)
            clear.assert_called_once_with([turn], 2, self.logical, None)

    def test_saved_and_live_storage_turns_normalize_without_rewriting_files(self):
        with TemporaryDirectory(dir=ROOT) as directory:
            root = Path(directory)
            (root / 'writer-turns').mkdir()
            (root / 'review-rows').mkdir()
            order = root / 'order'
            order.mkdir()
            saved = root / 'writer-turns/50.1'
            saved.write_text(f'1\t{self.physical}\n')
            turns = publisher.writer_blockers(root, order, [])
            self.assertEqual([(t.number, t.path, t.source) for t in turns], [(1, self.logical, 'handoff')])
            (order / '01.lock').touch()
            (order / '01.lock.row').write_text('50.1\n')
            (order / '01.lock.path').write_text(self.physical + '\n')
            turns = publisher.writer_blockers(root, order, [])
            self.assertEqual([(t.number, t.path, t.source) for t in turns], [(1, self.logical, 'live')])
            self.assertFalse(publisher.writer_turn_clear(turns, 2, self.logical))
            self.assertTrue(publisher.writer_turn_clear(turns, 2, 'proofs/other.lean'))
            self.assertEqual(saved.read_text(), f'1\t{self.physical}\n')
            with patch.dict(os.environ, OMA_PROOFS_SHARDED='0'), \
                    patch.object(publisher, '_writer_blockers', return_value=['legacy']) as old:
                self.assertEqual(publisher.writer_blockers(root, order, []), ['legacy'])
                old.assert_called_once_with(root, order, [])


if __name__ == '__main__':
    unittest.main()
