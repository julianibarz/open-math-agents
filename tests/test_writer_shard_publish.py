"""Publisher sharding regressions using only disposable, local Git objects."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / 'tools'
sys.path.insert(0, str(TOOLS))
import writer_layout as layout
import writer_publish as writer

PROOF = 'import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n'
LONG = PROOF + '  skip\n' * 100


class ShardPublisherTests(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, {
            'OMA_PROOFS_SHARDED': '1', 'OMA_PUBLISHER_MIRROR': '0',
            'GIT_ALLOW_PROTOCOL': 'file', 'GIT_NO_LAZY_FETCH': '1',
            'GIT_AUTHOR_DATE': '2026-12-22T12:00:00+00:00',
            'GIT_COMMITTER_DATE': '2026-12-22T12:00:00+00:00',
        })
        env.start()
        self.addCleanup(env.stop)
        temporary = TemporaryDirectory(dir=ROOT)
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.repo = self.root / 'base'
        self.repo.mkdir()
        self.git('init', '-q', '-b', 'main')
        self.git('config', 'user.name', 'Shard test')
        self.git('config', 'user.email', 'shard@example.test')
        (self.repo / 'tools').mkdir()
        for name in ('lint.py', 'prooflen.py', 'group_commits.py', 'writer_layout.py'):
            shutil.copy(TOOLS / name, self.repo / 'tools' / name)
        self.write('data/catalog.json', json.dumps({'problems': [
            dict(id=f'known{i}', kind='known', module='Example', decl='Example.target')
            for i in (1, 2, 3)]}))
        self.write('data/twins.json', json.dumps({'pairs': [['known1', 'known2']]}))
        self.main = self.commit('fixture')
        self.count = 0

    def git(self, *args, data=None):
        return subprocess.check_output(['git', '-C', str(self.repo), *map(str, args)],
                                       input=data, text=True, stderr=subprocess.PIPE).strip()

    def write(self, path, content):
        target = self.repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content)

    def commit(self, message):
        self.git('add', '-A')
        self.git('commit', '-qm', message)
        return self.git('rev-parse', 'HEAD')

    def add_main(self, path, content=LONG):
        self.git('switch', '-q', '--detach', self.main)
        self.write(path, content)
        self.main = self.commit('main file ' + path)
        return self.main

    def source(self, path='proofs/known1.lean', *, sharded=False, content=PROOF, mode='new'):
        self.count += 1
        self.git('switch', '-q', '--detach', self.main)
        physical = layout.storage_path(path) if sharded else path
        self.write(physical, content)
        head = self.commit('source ' + str(self.count))
        blob = self.git('rev-parse', f'{head}:{physical}')
        self.git('switch', '-q', '--detach', self.main)
        return dict(id=self.count, pr=self.count, head=head, path=path, mode=mode,
                    blob=blob, checked_base=self.main, policy_tree=self.git('rev-parse', f'{self.main}:tools'))

    def sparse(self):
        self.git('sparse-checkout', 'set', '--no-cone', '/*', '!/proofs/')

    def build_group(self, rows):
        spool = self.root / 'requests'
        spool.mkdir(exist_ok=True)
        names = []
        for index, row in enumerate(rows):
            name = str(index)
            names.append(name)
            message = base64.b64encode(f"Logical {row['path']} (#{row['pr']})".encode()).decode()
            (spool / name).write_text(
                f"{row['pr']}\t{row['head']}\t{row['path']}\t{row['mode']}\t1\t{message}\t-\n")
        result = subprocess.run([sys.executable, '-B', '-I', str(self.repo / 'tools/group_commits.py'),
                                 self.main, str(spool), *names], cwd=self.root, text=True,
                                capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        return [line.split('\t') for line in result.stdout.splitlines()]

    def test_new_lane_commit_stores_shard_and_keeps_logical_receipt(self):
        row = self.source()
        message = f"[site] 1 files\n\nReceipt: 12 {row['path']} author {'a' * 64}\n"
        original = dict(row)
        commit = writer.lane_commit(self.repo, self.main, [row], message)
        physical = layout.storage_path(row['path'])
        self.assertEqual(self.git('diff-tree', '-r', '--name-status', self.main, commit), 'A\t' + physical)
        self.assertEqual(self.git('rev-parse', f'{commit}:{physical}'), row['blob'])
        self.assertEqual(self.git('ls-tree', commit, '--', row['path']), '')
        self.assertIn(f"Receipt: 12 {row['path']} author", self.git('show', '-s', '--format=%B', commit))
        self.assertNotIn(physical, self.git('show', '-s', '--format=%B', commit))
        self.assertEqual(row, original)

    def test_flat_and_sharded_incumbents_are_replaced_in_place(self):
        for logical, sharded in (('proofs/known1.lean', False), ('proofs/known3.lean', True)):
            physical = layout.storage_path(logical) if sharded else logical
            self.add_main(physical)
            row = self.source(logical, sharded=sharded, mode='replace')
            commit = writer.lane_commit(self.repo, self.main, [row], 'shorter proof', row['head'])
            self.assertEqual(self.git('diff-tree', '-r', '--name-status', self.main, commit), 'M\t' + physical)
            self.assertEqual(self.git('show', '-s', '--format=%P', commit), self.main + ' ' + row['head'])
            opposite = logical if sharded else layout.storage_path(logical)
            self.assertEqual(self.git('ls-tree', commit, '--', opposite), '')

    def test_file_problem_and_tree_cache_read_sharded_incumbent(self):
        logical = 'proofs/known1.lean'
        self.add_main(layout.storage_path(logical))
        row = self.source(logical, sharded=True, mode='replace')
        cache = writer.TreeCache(self.repo)
        cache.retain(self.main)
        self.assertIsNone(writer.file_problem(self.repo, self.main, row, cache))
        self.assertEqual(writer.file_problem(self.repo, self.main, dict(row, mode='new'), cache), 'path-on-main')
        entry = writer.ls_entry(self.repo, self.main, logical, cache)
        self.assertTrue(entry.endswith('\t' + logical))
        calls = cache.calls
        self.assertEqual(writer.ls_entry(self.repo, self.main, logical, cache), entry)
        self.assertEqual(cache.calls, calls)

    def test_both_layouts_hold_all_tree_and_input_checks(self):
        logical = 'proofs/known1.lean'
        row = self.source(logical, mode='replace')
        self.add_main(logical)
        self.add_main(layout.storage_path(logical))
        cache = writer.TreeCache(self.repo)
        for check in (
            lambda: writer.ls_entry(self.repo, self.main, logical, cache),
            lambda: writer.file_problem(self.repo, self.main, row, cache),
            lambda: writer.inputs_match(self.repo, self.main, row),
            lambda: writer.files_tree(self.repo, self.main, [row]),
            lambda: writer.lane_commit(self.repo, self.main, [row], 'must hold'),
        ):
            with self.subTest(check=check), self.assertRaises(layout.LayoutConflict):
                check()

    def test_sharded_pr_source_is_read_for_logical_offer(self):
        row = self.source(sharded=True)
        self.assertTrue(writer.inputs_match(self.repo, self.main, row))
        self.assertFalse((self.repo / row['path']).exists())
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_conflicting_source_layouts_hold_even_when_main_is_empty(self):
        row = self.source(sharded=True)
        self.git('switch', '-q', '--detach', row['head'])
        self.write(row['path'], PROOF)
        row['head'] = self.commit('conflicting source')
        self.git('switch', '-q', '--detach', self.main)
        with self.assertRaises(layout.LayoutConflict):
            writer.inputs_match(self.repo, self.main, row)
        self.assertEqual(self.build_group([row])[0][1], 'RULE')

    def test_sparse_sharded_incumbent_replacement_uses_its_bytes(self):
        logical = 'proofs/known1.lean'
        self.add_main(layout.storage_path(logical))
        row = self.source(logical, sharded=True, mode='replace')
        self.sparse()
        self.assertTrue(writer.inputs_match(self.repo, self.main, row))
        self.assertFalse(writer.inputs_match(self.repo, self.main, dict(row, mode='new')))
        same = dict(row, head=self.main, blob=self.git('rev-parse', f'{self.main}:{layout.storage_path(logical)}'))
        self.assertFalse(writer.inputs_match(self.repo, self.main, same))
        self.assertFalse((self.repo / logical).exists())
        self.assertFalse((self.repo / layout.storage_path(logical)).exists())
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_pre_move_flat_pr_replaces_sharded_main(self):
        logical = 'proofs/known1.lean'
        physical = layout.storage_path(logical)
        self.add_main(logical)
        row = self.source(logical, mode='replace')
        target = self.repo / physical
        target.parent.mkdir(parents=True, exist_ok=True)
        (self.repo / logical).rename(target)
        self.main = self.commit('move incumbent without changing its bytes')
        self.sparse()
        self.assertTrue(writer.inputs_match(self.repo, self.main, row))
        lane = writer.lane_commit(self.repo, self.main, [row], 'shorter', row['head'])
        group = self.build_group([row])[0]
        self.assertEqual(group[1], 'OK')
        for commit in (lane, group[2]):
            self.assertEqual(self.git('diff-tree', '-r', '--name-status', self.main, commit), 'M\t' + physical)
            self.assertEqual(self.git('ls-tree', commit, '--', logical), '')

    def test_sharded_twin_and_ancestor_block_new_proofs(self):
        self.add_main(layout.storage_path('proofs/known1.lean'))
        self.sparse()
        cache = writer.TreeCache(self.repo)
        for path in ('proofs/known2.lean', 'proofs/known1.R1.H2.R3.H1.lean', 'reductions/known1.R2.lean'):
            row = {'files': [dict(path=path, blob='a' * 40, mode='new')]}
            self.assertEqual(writer.lane_already_proved(self.repo, self.main, row, {}, cache), 'already-proved ' + path)

    def test_conflicted_twin_is_already_proved_and_unrelated_pr_still_lands(self):
        self.add_main('proofs/known1.lean')
        self.add_main(layout.storage_path('proofs/known1.lean'))
        twin = self.source('proofs/known2.lean', sharded=True)
        unrelated = self.source('proofs/known3.lean')
        self.sparse()
        for cache in (None, writer.TreeCache(self.repo)):
            self.assertEqual(writer.lane_already_proved(self.repo, self.main, {'files': [twin]}, {}, cache),
                             'already-proved ' + twin['path'])
        with writer.logical_lint_env(self.repo, self.main, [twin]) as env:
            self.assertIn('proofs/known1.lean', Path(env['OMA_LINT_BASE_FILES']).read_text().splitlines())
        self.assertFalse(writer.inputs_match(self.repo, self.main, twin))
        self.assertIs(writer.check_inputs(self.repo, self.main, twin, sync=False), False)
        self.assertTrue(writer.inputs_match(self.repo, self.main, unrelated))
        self.assertEqual([record[1] for record in self.build_group([twin, unrelated])], ['RULE', 'OK'])

    def test_prior_chain_and_twins_in_same_batch_are_blocked(self):
        first = dict(path='proofs/known1.lean', blob='a' * 40, mode='new')
        second = dict(path='proofs/known2.lean', blob='b' * 40, mode='new')
        self.assertEqual(writer.lane_already_proved(self.repo, self.main, {'files': [second]},
                         {first['path']: first['blob']}), 'already-proved ' + second['path'])
        self.assertEqual(writer.lane_already_proved(self.repo, self.main, {'files': [first, second]}, {}),
                         'already-proved ' + second['path'])
        # Full proposed chains include a row's own files; own presence must not
        # exempt its other twin when both are in a single batch offer.
        chain = {item['path']: item['blob'] for item in (first, second)}
        self.assertEqual(writer.lane_already_proved(self.repo, self.main, {'files': [first, second]}, chain),
                         'already-proved ' + second['path'])

    def test_group_builder_maps_flat_and_sharded_heads(self):
        rows = [self.source('proofs/known1.lean'), self.source('proofs/known3.lean', sharded=True)]
        records = self.build_group(rows)
        previous = self.main
        for record, row in zip(records, rows, strict=True):
            self.assertEqual(record[1], 'OK')
            commit = record[2]
            self.assertEqual(self.git('diff-tree', '-r', '--name-status', previous, commit),
                             'A\t' + layout.storage_path(row['path']))
            self.assertIn(row['path'], self.git('show', '-s', '--format=%B', commit))
            previous = commit

    def test_group_builder_holds_twin_in_same_push(self):
        rows = [self.source('proofs/known1.lean', sharded=True), self.source('proofs/known2.lean')]
        records = self.build_group(rows)
        self.assertEqual([r[1] for r in records], ['OK', 'RULE'])
        self.assertEqual(self.git('ls-tree', records[0][2], '--', layout.storage_path(rows[1]['path'])), '')

    def test_group_builder_holds_both_layouts_without_landing(self):
        row = self.source(mode='replace')
        self.add_main(row['path'])
        self.add_main(layout.storage_path(row['path']))
        records = self.build_group([row])
        self.assertEqual(records[0][1], 'RULE')

    def test_reservations_remain_logical_and_hold_every_owner(self):
        logical = 'proofs/known1.lean'
        rows = [dict(lane='pr', path=logical), dict(lane='site', path=logical, ref_key='c7:12')]
        calls = []

        def reserve(command, **kwargs):
            calls.append(command)
            Path(command[4]).write_text(logical + '\treserved\n')
            return subprocess.CompletedProcess(command, 1)

        with patch.object(writer.subprocess, 'run', side_effect=reserve):
            held, answered = writer.reserve_paths(rows)
        self.assertTrue(answered)
        self.assertEqual(held, rows)
        self.assertEqual(calls[0][5:], [logical])
        self.assertNotIn(layout.storage_path(logical), calls[0])
        with patch.object(writer.subprocess, 'run', side_effect=reserve):
            self.assertEqual(writer.reserve_paths(rows[1:]), (rows[1:], True))
        self.assertEqual(calls[1][5:], [logical + '#12'])

    def baseline(self):
        source = subprocess.check_output(
            ['git', '--no-lazy-fetch', '-C', str(ROOT), 'show', '5cb9ea8:tools/writer_publish.py'], text=True)
        name = 'writer_publish_shard_off_baseline'
        module = types.ModuleType(name)
        module.__file__ = str(TOOLS / 'writer_publish.py')
        sys.modules[name] = module
        self.addCleanup(sys.modules.pop, name, None)
        exec(compile(source, module.__file__, 'exec'), module.__dict__)
        return module

    def test_switch_off_inputs_have_identical_git_calls_to_baseline(self):
        row = self.source()
        baseline = self.baseline()
        popen = subprocess.Popen

        def check(module):
            calls = []

            def trace(args, *positional, **kwargs):
                if args and args[0] == 'git':
                    calls.append(tuple(map(str, args)))
                return popen(args, *positional, **kwargs)

            with patch.object(subprocess, 'Popen', side_effect=trace):
                result = module.inputs_match(self.repo, self.main, row)
            return result, calls

        with patch.dict(os.environ, {'OMA_PROOFS_SHARDED': '0', 'OMA_SHARD_READ': '1'}):
            expected = check(baseline)
            actual = check(writer)
        self.assertTrue(expected[0])
        self.assertEqual(actual, expected)

    def test_switch_off_trees_and_commit_bytes_match_baseline(self):
        row = self.source()
        baseline = self.baseline()
        message = f"[site] 1 files\n\nReceipt: 12 {row['path']} author {'a' * 64}\n"
        with patch.dict(os.environ, {'OMA_PROOFS_SHARDED': '0', 'OMA_SHARD_READ': '1'}):
            self.assertEqual(writer.files_tree(self.repo, self.main, [row]), baseline.files_tree(self.repo, self.main, [row]))
            current = writer.lane_commit(self.repo, self.main, [row], message, row['head'])
            old = baseline.lane_commit(self.repo, self.main, [row], message, row['head'])
        self.assertEqual(current, old)
        self.assertEqual(self.git('diff-tree', '-r', '--name-status', self.main, current), 'A\t' + row['path'])

    def test_nonmirror_fetch_defaults_bound_pr_heads_and_owner(self):
        with patch.object(writer.subprocess, 'run',
                          return_value=subprocess.CompletedProcess([], 0, '', '')) as run:
            for ref in ('refs/pull/13/head', writer.OWNER):
                writer.fetch_refs(self.repo, [ref])
                self.assertEqual(run.call_args.args[0],
                                 ['timeout', '-k', '5', '35', 'git', '-C', str(self.repo), 'fetch', '--quiet',
                                  '--no-tags', '--no-write-fetch-head', '--depth=1', 'origin', ref])

    def test_nonmirror_landed_fetches_keep_first_and_recovery_caps(self):
        plan = dict(main_after='a' * 40, journal_before=None, journal_after='b' * 40)
        tips = {writer.MAIN: 'c' * 40, writer.JOURNAL: 'd' * 40}
        for deep, found in ((False, False), (True, False), (True, True)):
            with self.subTest(deep=deep, found=found):
                def log(repo, *args, **kwargs):
                    self.assertEqual(args[:2], ('log', '--first-parent'))
                    depth = int(args[2].split('=')[1])
                    self.assertIn(depth, (512, 2048))
                    chain = [args[-1]] * depth
                    if found and depth == 2048:
                        chain[-1] = plan['main_after' if args[-1] == tips[writer.MAIN] else 'journal_after']
                    return '\n'.join(chain)

                with patch.object(writer, 'git', side_effect=log), \
                        patch.object(writer.subprocess, 'run',
                                     return_value=subprocess.CompletedProcess([], 0, '', '')) as run:
                    self.assertEqual(writer.landed(self.repo, plan, tips, deep=deep), found)
                commands = [call.args[0] for call in run.call_args_list]
                expected = [(512, 25)] + ([(2048, 60)] if deep else [])
                if found:
                    expected *= 2  # Both main and journal are bounded.
                self.assertEqual(len(commands), len(expected))
                for command, (depth, timeout) in zip(commands, expected, strict=True):
                    self.assertEqual(command[:4], ['timeout', '-k', '5', str(timeout)])
                    self.assertEqual([arg for arg in command if arg.startswith('--depth')], [f'--depth={depth}'])
                    self.assertNotIn('--unshallow', command)

    def test_switch_off_observation_and_fetch_calls_match_baseline(self):
        baseline = self.baseline()
        (self.repo / '.git/shallow').write_text(self.main + '\n')
        raw = f'{self.main}\t{writer.MAIN}\n' + f'{"a" * 40}\t{writer.OWNER}'
        def check(module):
            with patch.object(module, 'git', return_value=raw) as git, \
                    patch.object(module.subprocess, 'run',
                                 return_value=subprocess.CompletedProcess([], 0, '', '')) as run:
                tips = module.remote_tips(self.repo)
                for refs, depth, timeout in (([writer.MAIN], 2, 35), (['refs/pull/13/head'], 1, 35),
                                             ([writer.OWNER], 1, 35), ([writer.MAIN], 512, 25),
                                             ([writer.JOURNAL], 2048, 60)):
                    module.fetch_refs(self.repo, refs, depth=depth, timeout=timeout)
                return tips, git.call_args_list, run.call_args_list
        for value in ('', '0', 'true'):
            with patch.dict(os.environ, OMA_PROOFS_SHARDED=value, OMA_SHARD_READ='1', OMA_PUBLISHER_MIRROR='0'):
                self.assertEqual(check(writer), check(baseline))


if __name__ == '__main__':
    unittest.main()
