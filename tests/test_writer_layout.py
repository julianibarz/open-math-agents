"""Publisher storage mapping without changing logical receipt identities."""
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import writer_layout as layout


class MappingTests(unittest.TestCase):
    def test_full_ascii_stem_vectors(self):
        for stem, shard in (
            ('abc', 'ba'), ('hello', '2c'),
            ('Erdos503.erdos_503.variants.R2', 'ff'),
            ('Erdos1052.erdos_1052.R3.H10.R11.H2', '5f'),
            ("A_B-c.'d", 'e5'), ('Root', '44'), ('Root.R1.H1', '75'),
        ):
            for kind in ('proofs', 'statements', 'reductions'):
                with self.subTest(stem=stem, kind=kind):
                    logical = f'{kind}/{stem}.lean'
                    storage = f'{kind}/{shard}/{stem}.lean'
                    self.assertEqual(layout.storage_path(logical), storage)
                    self.assertEqual(layout.storage_path(storage), storage)
                    self.assertEqual(layout.logical_path(storage), logical)
                    self.assertEqual(layout.logical_path(logical), logical)

    def test_metadata_untouched(self):
        for path in ('proofs/README.md', 'statements/README.md', 'reductions/README.md',
                     'tools/lint.py', 'other/abc.lean'):
            with self.subTest(path=path):
                self.assertEqual(layout.logical_path(path), path)
                self.assertEqual(layout.storage_path(path), path)

    def test_invalid_shard_and_non_ascii_paths_refused(self):
        for path in ('proofs/ff/abc.lean', 'proofs/BA/abc.lean', 'proofs/b/abc.lean',
                     'proofs/baf/abc.lean', 'proofs/ba/x/abc.lean', 'proofs/café.lean',
                     'proofs/α.lean', 'proofs/a b.lean', 'proofs/../abc.lean',
                     'proofs/.lean', 'proofs/a\n.lean', 'proofs/a\\b.lean'):
            for fn in (layout.logical_path, layout.storage_path):
                with self.subTest(path=path, fn=fn.__name__):
                    with self.assertRaises(layout.LayoutConflict):
                        fn(path)


class EnabledTests(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, {'OMA_PROOFS_SHARDED': '1'})
        env.start()
        self.addCleanup(env.stop)
        self.logical, self.storage = 'proofs/abc.lean', 'proofs/ba/abc.lean'

    def test_shard_first_even_for_explicit_storage_input(self):
        self.assertEqual(layout.candidates(self.logical), (self.storage, self.logical))
        self.assertEqual(layout.candidates(self.storage), (self.storage, self.logical))

    def test_new_file_uses_shard(self):
        read = Mock(return_value='')
        self.assertEqual(layout.resolve(self.logical, read), (self.storage, ''))
        self.assertEqual([c.args[0] for c in read.call_args_list], [self.storage, self.logical])
        self.assertEqual(layout.write_path(self.logical, read), self.storage)

    def test_both_single_layouts_resolve_and_replace_in_place(self):
        for present in (self.logical, self.storage):
            read = lambda path: '100644 blob oid\t' + path if path == present else ''
            with self.subTest(present=present):
                self.assertEqual(layout.resolve(self.logical, read), (present, read(present)))
                self.assertEqual(layout.write_path(self.logical, read), present)

    def test_duplicate_layout_holds_even_identical_or_nonregular(self):
        for mode in ('100644 blob', '100755 blob', '120000 blob', '040000 tree', '160000 commit'):
            entries = {self.storage: '100644 blob same\t' + self.storage,
                       self.logical: mode + ' same\t' + self.logical}
            for fn in (layout.resolve, layout.write_path):
                with self.subTest(mode=mode, fn=fn.__name__):
                    with self.assertRaises(layout.LayoutConflict):
                        fn(self.logical, entries.get)

    def test_unknown_read_never_falls_back(self):
        read = Mock(side_effect=OSError('unavailable tree'))
        with self.assertRaises(OSError):
            layout.resolve(self.logical, read)
        read.assert_called_once_with(self.storage)

    def test_other_kinds_and_metadata_stay_in_place(self):
        for path in ('statements/abc.lean', 'reductions/abc.R1.lean', 'proofs/README.md'):
            with self.subTest(path=path):
                self.assertEqual(layout.candidates(path), (path,))
                read = Mock(return_value='entry')
                self.assertEqual(layout.write_path(path, read), path)
                read.assert_not_called()
                self.assertEqual(layout.resolve(path, read), (path, 'entry'))
                read.assert_called_once_with(path)

    def test_invalid_explicit_proof_storage_cannot_bypass_resolution(self):
        read = Mock(return_value='')
        with self.assertRaises(layout.LayoutConflict):
            layout.resolve('proofs/ff/abc.lean', read)
        read.assert_not_called()


class DisabledTests(unittest.TestCase):
    def test_only_exact_one_enables_switch_and_old_switch_does_nothing(self):
        with patch.dict(os.environ, {'OMA_SHARD_READ': '1'}, clear=True):
            self.assertFalse(layout.enabled())
            for value in ('', '0', 'true', 'yes', '01', '1 ', '1'):
                os.environ['OMA_PROOFS_SHARDED'] = value
                self.assertEqual(layout.enabled(), value == '1')

    def test_off_identity_preserves_path_and_probe_exactly(self):
        with patch.dict(os.environ, {'OMA_PROOFS_SHARDED': '0', 'OMA_SHARD_READ': '1'}):
            for path in ('proofs/abc.lean', 'proofs/ff/abc.lean', 'proofs/café.lean',
                         'proofs/README.md', 'statements/abc.lean'):
                with self.subTest(path=path):
                    self.assertEqual(layout.candidates(path), (path,))
                    read = Mock(return_value='exact legacy entry')
                    self.assertEqual(layout.resolve(path, read), (path, 'exact legacy entry'))
                    read.assert_called_once_with(path)
                    read.reset_mock()
                    self.assertEqual(layout.write_path(path, read), path)
                    read.assert_not_called()


if __name__ == '__main__':
    unittest.main()
