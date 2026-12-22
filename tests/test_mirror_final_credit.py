#!/usr/bin/env python3
"""Offline Build C audit and mirror-hook tests; no network, Postgres or git mutations."""
import copy
import hashlib
import importlib.util
import os
from pathlib import Path
import sqlite3
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]

def module(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'tools' / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

cc, mirror = module('credit_check'), module('accept_mirror')
SINCE, NOW = '2026-12-20T00:00:00.000Z', '2026-12-22T00:00:00.000Z'
OLD, SHA = '2026-12-01T00:00:00.000Z', 'a' * 40


def row(stage, seq=1, **extra):
    state, credit, ms = {'provisional': ('accepted', 'provisional', 'pending'),
                        'final': ('landed', 'ok', 'done'),
                        'revoked': ('rejected', 'revoked', 'revoked'),
                        None: ('accepted', 'ok', 'done')}[stage]
    return dict(seq=seq, path='proofs/A.lean', would_credit=1, accepted_at=NOW, credit_at=NOW,
                state=state, credit=credit, credit_stage=stage, mirror_state=ms,
                mirror_sha=SHA if stage == 'final' else None, landed_sha=SHA if stage == 'final' else None,
                credit_expires_at='2026-12-29T00:00:00.000Z', n_total=1, base_tables=3, **extra)


def award(seq=1, name='log:1'):
    return (name, seq, 'proofs/A.lean', 'new', f'https://lefttosolve.com/r/{seq}#proofs/A.lean')


def check(rows, awards):
    rows = copy.deepcopy(rows)
    for r in rows:
        r['n_total'] = len(rows)
    return cc.run_check(rows, awards, SINCE)


class Audit(unittest.TestCase):
    def setUp(self):
        self.env = patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '1'})
        self.env.start()
        self.addCleanup(self.env.stop)

    def test_provisional_zero_and_premature_award(self):
        rows = check([row('provisional')], [])
        self.assertTrue(all(r['expected'] == 0 and r['status'] == 'pending' and not r['bad'] for r in rows))
        self.assertTrue(all(r['bad'] for r in check([row('provisional')], [award()])))
        # An unrelated PR winning this path before finalization is a conflict, not a clean pending path.
        self.assertTrue(next(r for r in check([row('provisional')], [award(None)]) if r['scope'] == 'path')['bad'])

    def test_final_exactly_once_and_retryable_payout(self):
        self.assertTrue(all(r['status'] == 'ok' for r in check([row('final')], [award()])))
        self.assertTrue(all(r['bad'] for r in check([row('final')], [])))
        self.assertTrue(all(r['bad'] for r in check([row('final')], [award(), award(name='log:2')])))
        owed = row('final'); owed['credit'] = 'owed'
        self.assertTrue(all(r['status'] == 'pending' for r in check([owed], [])))

    def test_revocation_is_zero_not_missing_credit_or_negative_balance(self):
        self.assertTrue(all(r['status'] == 'revoked' and not r['bad'] for r in check([row('revoked')], [])))
        self.assertTrue(all(r['bad'] for r in check([row('revoked')], [award()])))
        # A different identity can legitimately earn this path after withdrawal.
        self.assertTrue(all(not r['bad'] for r in check([row('revoked')], [award(None)])))
        self.assertTrue(all(not r['bad'] for r in check([row('revoked'), row('final', 2)], [award(2)])))

    def test_malformed_or_partial_state_fails_closed(self):
        for key in ('credit_stage', 'mirror_sha', 'landed_sha', 'credit_expires_at'):
            r = row('provisional'); r.pop(key)
            with self.assertRaises(cc.CheckInputError):
                check([r], [])
        r = row('final'); r['mirror_sha'] = 'b' * 40
        with self.assertRaises(cc.CheckInputError):
            check([r], [award()])
        r = row('provisional'); r['credit_stage'] = None
        with self.assertRaises(cc.CheckInputError):
            check([r], [])

    def test_d1_window_retains_old_pending_and_late_final_or_revoked(self):
        con = sqlite3.connect(':memory:'); con.row_factory = sqlite3.Row
        self.addCleanup(con.close)
        con.executescript((ROOT / 'migrations/submissions/0002_sub_accept.sql').read_text())
        con.executescript((ROOT / 'migrations/submissions/0022_mirror_final_credit.sql').read_text())
        for column in ('credit_stage', 'credit_expires_at', 'credit_reason'):
            con.execute(f'ALTER TABLE sub_accept ADD COLUMN {column} TEXT')
        con.executescript('CREATE TABLE sub_accept_double(seq INTEGER, credit_at TEXT); '
                          'CREATE TABLE sub_queue(seq INTEGER, state TEXT, credit TEXT, landed_sha TEXT);')
        for n, stage in enumerate(('provisional', 'final', 'revoked'), 1):
            r = row(stage, n)
            con.execute('''INSERT INTO sub_accept(seq,path,sha256,accepted_at,updated_at,would_credit,would_credit_sans_ledger,
              credit_stage,credit_expires_at,mirror_state,mirror_sha) VALUES (?,?,?,?,?,1,1,?,?,?,?)''',
              (n,r['path'],'0'*64,OLD,NOW,stage,r['credit_expires_at'],r['mirror_state'],r['mirror_sha']))
            con.execute('INSERT INTO sub_queue VALUES (?,?,?,?)',(n,r['state'],r['credit'],r['landed_sha']))
        rows = [dict(r) for r in con.execute(cc.d1_sql(SINCE))]
        self.assertEqual(len(rows), 3)
        self.assertEqual(len(check(rows, [award(2)])), 4)
        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0'}):
            self.assertEqual(list(con.execute(cc.d1_sql(SINCE))), [])
            self.assertEqual(cc.d1_sql(SINCE), cc.D1_SQL.format(since_ms=cc.since_ms(SINCE)))

    def test_041_log_and_042_read_shape_unchanged(self):
        sql = cc.awards_sql({'proofs/A.lean'})
        self.assertIn('public.oma_credit_awards', sql)
        self.assertIn('log_full_view', sql)
        self.assertNotIn('provisional', sql)
        self.assertNotIn('UPDATE ', sql)


class MirrorHook(unittest.TestCase):
    def page(self):
        return {'ok': True, 'files': [{'seq': 1, 'path': 'proofs/A.lean', 'gitBlob': 'b' * 40,
                                    'sha256': hashlib.sha256(b'example').hexdigest()}]}

    def git(self, *args):
        if args[0] == 'rev-parse': return (SHA + '\n').encode()
        if args[0] == 'ls-tree': return ('100644 blob ' + 'b' * 40 + '\tproofs/A.lean\n').encode()
        if args[0] == 'cat-file': return b'example'
        raise AssertionError(args)

    def test_report_is_bound_to_main_path_blob_and_bytes(self):
        with patch.object(mirror, 'git', side_effect=self.git):
            self.assertEqual(mirror.prepare(self.page(), SHA), {'action':'mirrored','seqs':[1],'mirror_sha':SHA})
            for field, value in [('path', '../outside'), ('gitBlob', 'c' * 40), ('sha256', '0' * 64), ('seq', True)]:
                p = self.page(); p['files'][0][field] = value
                with self.assertRaises(mirror.Refused): mirror.prepare(p, SHA)
            with self.assertRaises(mirror.Refused): mirror.prepare(self.page(), 'c' * 40)
            p = self.page(); p['files'] *= 2
            with self.assertRaises(mirror.Refused): mirror.prepare(p, SHA)

    def test_default_off_does_not_read_or_request(self):
        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '0'}), patch.object(mirror, 'post') as post:
            self.assertEqual(mirror.main(['expire']), 0)
            post.assert_not_called()

    def test_redirects_cannot_forward_identity(self):
        self.assertIsNone(mirror.NoRedirect().redirect_request(None, None, None, None, None, None))


if __name__ == '__main__':
    unittest.main()
