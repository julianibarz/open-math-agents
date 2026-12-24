#!/usr/bin/env python3
"""Offline hz1 delivery metadata tests; transport and receipt verification are stubbed."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(REPO / 'tools'))
import merger_hz1 as hz1

HEAD, MAIN, FILE = 'a' * 40, 'b' * 40, 'proofs/example.lean'


class DeliveryTests(unittest.TestCase):
    def run_pass(self, module, *, enabled=True, case='emitted'):
        with tempfile.TemporaryDirectory() as temp, contextlib.ExitStack() as stack:
            root = Path(temp)
            (root / 'base/.github').mkdir(parents=True)
            if enabled: (root / 'base/.github/merger-retry').touch()
            if case == 'audit-stop': (root / 'base/.github/land-audit-stop').touch()
            if case == 'settled':
                (root / 'done').mkdir()
                (root / f'done/pr.12.{HEAD}').touch()
            stack.enter_context(patch.dict(os.environ, ROOT=temp, LEANFAST_SECRET='fixture',
                MERGER_CHECK_MODE='shadow' if case == 'shadow' else 'hz1', MERGER_HZ1_TOPUP='0',
                REPO='' if case == 'no-repo' else 'o/r', GITHUB_RUN_ID='' if case == 'no-run' else '777'))
            data = b'theorem example : True := trivial\n'
            receipt = {'env_commit': MAIN}
            def follow(cfg, flight, on_result, between):
                result = dict(verdict='accepted', receipt=receipt)
                flight.results['s12'] = result
                on_result('s12', result)
            stubs = dict(cancel_inflight=None, prune_held=None, answered={}, tries={}, skipped={}, held={},
                         hz1_candidates=[(12, HEAD, FILE)], shadow_candidates=[(12, HEAD, FILE)],
                         store_ready=True, has=True, fetch=True, git=None, accepted_open=({}, {}),
                         repeat_timeouts=set(), tree_blob=module.AL.git_blob(data), capacity_room=1,
                         blob_bytes=data, next_claim='fixture', receipt_ok=(True, 'ok', receipt))
            for name, value in stubs.items():
                stack.enter_context(patch.object(module, name, return_value=value))
            stack.enter_context(patch.object(module, 'follow', side_effect=follow))
            stack.enter_context(patch.object(module.subprocess, 'run',
                return_value=subprocess.CompletedProcess([], 0, MAIN + '\n', '')))
            transport = stack.enter_context(patch.object(module.LF, 'call',
                return_value={'status': 200, 'body': {'batch_id': 'fixture'}}))
            stack.enter_context(patch.object(module.time, 'time', return_value=1800000000))
            output, log = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(output), contextlib.redirect_stderr(log):
                self.assertEqual(module.do_pass(module.Cfg()), 0)
            self.assertEqual(transport.call_count, 1)
            # Every generated artifact byte, including the append-only result.
            files = {str(p.relative_to(root)): p.read_bytes() for folder in ('hz1', 'batch')
                     for p in (root / folder).rglob('*') if p.is_file()}
            return output.getvalue(), files

    def test_emit_marks_only_accepts_awaiting_delivery(self):
        for case in ('emitted', 'audit-stop', 'no-run', 'no-repo', 'settled', 'shadow'):
            with self.subTest(case=case):
                output, files = self.run_pass(hz1, case=case)
                result = json.loads(files['hz1/results.jsonl'])
                self.assertEqual(result['hz1'], 'accepted')
                self.assertIs(result['emit'], case == 'emitted')
                self.assertEqual(bool(output), case == 'emitted')
                self.assertEqual(any(p.startswith('batch/') for p in files), case == 'emitted')

    def test_retry_off_is_byte_identical_to_head(self):
        old = types.ModuleType('hz1_before_fix')
        old.__file__ = str(REPO / 'tools/merger_hz1.py')
        source = subprocess.check_output(['git', 'show', 'HEAD:tools/merger_hz1.py'], cwd=REPO, text=True)
        exec(compile(source, old.__file__, 'exec'), old.__dict__)
        for case in ('emitted', 'audit-stop', 'no-run', 'no-repo', 'settled', 'shadow'):
            with self.subTest(case=case):
                expected = self.run_pass(old, enabled=False, case=case)
                actual = self.run_pass(hz1, enabled=False, case=case)
                self.assertEqual(actual, expected)
                self.assertNotIn('emit', json.loads(actual[1]['hz1/results.jsonl']))


if __name__ == '__main__':
    unittest.main(verbosity=2)
