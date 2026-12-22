#!/usr/bin/env python3
"""Offline Build C audit and mirror-hook tests; no network, Postgres or worktree Git mutations."""
import copy
import contextlib
import io
import hashlib
import importlib.util
import os
from pathlib import Path
import sqlite3
import json
import subprocess
import tempfile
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
                n_total=1, base_tables=3, **extra)


def award(seq=1, name='log:1', kind='new'):
    return (name, seq, 'proofs/A.lean', kind, f'https://lefttosolve.com/r/{seq}#proofs/A.lean')


def check(rows, awards):
    rows = copy.deepcopy(rows)
    for r in rows:
        r['n_total'] = len(rows)
    return cc.run_check(rows, awards, SINCE)


class Audit(unittest.TestCase):
    def setUp(self):
        self.env = patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '1', 'OMA_PUBLISHER_MIRROR': '1', 'OMA_MAIN_WRITER': 'sole-publisher'})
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

    def test_all_award_kinds_are_forbidden_for_provisional_and_revoked_identities(self):
        for stage in ('provisional','revoked'):
            for kind in ('new','shorter','other'):
                self.assertTrue(all(r['bad'] for r in check([row(stage)],[award(kind=kind)])), (stage,kind))
        # A later replacement under another identity remains legitimate.
        self.assertTrue(all(not r['bad'] for r in check([row('final')],[award(),award(2,'log:2','shorter')])))
        self.assertTrue(all(not r['bad'] for r in check([row('revoked')],[award(2,'log:2','shorter')])))
        final = row('final'); final['mirror_sha'] = 'b'*40
        self.assertTrue(all(not r['bad'] for r in check([final],[award()])), 'index U and landing L may differ')

    def test_malformed_or_partial_state_fails_closed(self):
        for key in ('credit_stage', 'mirror_sha', 'landed_sha'):
            r = row('provisional'); r.pop(key)
            with self.assertRaises(cc.CheckInputError):
                check([r], [])
        r = row('final'); r['landed_sha'] = 'invalid'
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
        for column in ('credit_stage', 'credit_reason'):
            con.execute(f'ALTER TABLE sub_accept ADD COLUMN {column} TEXT')
        con.executescript('CREATE TABLE sub_accept_double(seq INTEGER, credit_at TEXT); '
                          'CREATE TABLE sub_queue(seq INTEGER, state TEXT, credit TEXT, landed_sha TEXT);')
        for n, stage in enumerate(('provisional', 'final', 'revoked'), 1):
            r = row(stage, n)
            con.execute('''INSERT INTO sub_accept(seq,path,sha256,accepted_at,updated_at,would_credit,would_credit_sans_ledger,
              credit_stage,mirror_state,mirror_sha) VALUES (?,?,?,?,?,1,1,?,?,?)''',
              (n,r['path'],'0'*64,OLD,NOW,stage,r['mirror_state'],r['mirror_sha']))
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

    def test_credit_check_has_no_expiry_job_or_oidc_write_permission(self):
        workflow = (ROOT / '.github/workflows/credit-check.yml').read_text()
        self.assertNotIn('expire-provisional', workflow)
        self.assertNotIn('accept_mirror.sh expire', workflow)
        self.assertNotIn('id-token:', workflow)


class MirrorHook(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='.mirror-fixture-', dir=ROOT)
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.env = patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '1', 'OMA_PUBLISHER_MIRROR': '1', 'OMA_MAIN_WRITER': 'sole-publisher'})
        self.env.start(); self.addCleanup(self.env.stop)
        self.git('init', '--bare', '-q', str(self.repo))
        self.blob = self.git('hash-object', '-w', '--stdin', data=b'example').strip().decode()
        self.base = self.commit(self.tree('before'))
        self.landing = self.commit(self.tree('before', proof=True), self.base, self.message())
        self.tip = self.commit(self.tree('unrelated change', proof=True), self.landing)
        self.git('update-ref', 'refs/remotes/origin/main', self.tip)

    def git(self, *args, data=None):
        return subprocess.run(['git', '-C', str(self.repo), *args], input=data,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True,
            env={**os.environ, 'GIT_NO_LAZY_FETCH':'1', 'GIT_CONFIG_NOSYSTEM':'1'}).stdout

    def tree(self, text, proof=False):
        readme = self.git('hash-object', '-w', '--stdin', data=text.encode()).strip().decode()
        rows = f'100644 blob {readme}\tREADME\n'
        if proof:
            subtree = self.git('mktree', data=f'100644 blob {self.blob}\tA.lean\n'.encode()).strip().decode()
            rows += f'040000 tree {subtree}\tproofs\n'
        return self.git('mktree', data=rows.encode()).strip().decode()

    def message(self):
        return '[site] 1 files (claim c1)\n\nReceipt: 1 proofs/A.lean alice ' + 'e'*64 + '\n' + mirror.PUBLISHED_BY + '\n'

    def commit(self, tree, parent=None, message='fixture', bot=True):
        # Synthetic commit objects in an isolated fixture; never git commit/push or touch the worktree index.
        body = f'tree {tree}\n' + (f'parent {parent}\n' if parent else '')
        identity = f'{mirror.BOT} <{mirror.BOT_EMAIL}>' if bot else 'Fixture <fixture@example.test>'
        body += f'author {identity} 1 +0000\ncommitter {identity} 1 +0000\n\n{message}\n'
        return self.git('hash-object', '-t', 'commit', '-w', '--stdin', data=body.encode()).strip().decode()

    def landed(self):
        return [{'seq':1,'path':'proofs/A.lean','blob':self.blob,'commit':self.landing,
                 'push_confirmed_main':self.landing,
                 'sha256':hashlib.sha256(b'example').hexdigest(),
                 'handle':'alice','entryHash':'e'*64,'claim':'c1'}]

    def batch_landing(self, parent):
        subtree = self.git('mktree', data=''.join(
            f'100644 blob {self.blob}\t{name}.lean\n' for name in ('A', 'B')).encode()).decode().strip()
        tree = self.git('mktree', data=f'040000 tree {subtree}\tproofs\n'.encode()).decode().strip()
        message = self.message().replace('1 files', '2 files').replace(mirror.PUBLISHED_BY,
            'Receipt: 2 proofs/B.lean alice ' + 'e'*64 + '\n' + mirror.PUBLISHED_BY)
        landing = self.commit(tree, parent, message)
        first = {**self.landed()[0], 'commit':landing, 'push_confirmed_main':landing}
        return [first, {**first, 'seq':2, 'path':'proofs/B.lean'}]

    def finalize(self, rows=None, tip=None, send=None):
        return mirror.finalize_landed(self.landed() if rows is None else rows, tip or self.tip,
            repo=self.repo, send=send or (lambda b: {'ok':True,'updated':1,'finalized':b['seqs']}))

    def test_confirmed_landing_10000_commits_back_finalizes_and_replays(self):
        # The landing precedes 10,000 later commits, including removal of its
        # files. Build real objects in one local import, without commit/push.
        rows = self.batch_landing(self.base)
        landing = rows[0]['commit']
        stream = f'reset refs/heads/deep\nfrom {landing}\n\n'
        for n in range(10000):
            message = f'history {n}'
            stream += (f'commit refs/heads/deep\ncommitter Fixture <fixture@example.test> {n+2} +0000\n'
                       f'data {len(message)}\n{message}\ndeleteall\n\n')
        self.git('fast-import', '--quiet', data=stream.encode())
        tip = self.git('rev-parse', 'refs/heads/deep').decode().strip()
        self.assertEqual(self.git('rev-list', '--count', f'{landing}..{tip}').strip(), b'10000')
        self.assertEqual(self.git('ls-tree', tip, '--', 'proofs'), b'')
        self.git('update-ref', 'refs/remotes/origin/main', tip)
        original, commands, sent = mirror.git, [], []
        def record(*args, **opts):
            commands.append(args)
            return original(*args, **opts)
        def send(body):
            sent.append(body)
            return {'ok':True, 'updated':int(len(sent) <= 2), 'finalized':body['seqs']}
        with patch.object(mirror, 'git', side_effect=record):
            for updated in (2, 0):
                result = self.finalize(rows, tip, send)
                self.assertTrue(result['ok'])
                self.assertEqual(result['updated'], updated)
        self.assertEqual([body['seqs'] for body in sent], [[1], [2], [1], [2]])
        self.assertEqual([c for c in commands if c[0] == 'merge-base'],
                         [('merge-base', '--is-ancestor', landing, tip)] * 2)
        self.assertEqual({c[1] for c in commands if c[0] == 'ls-tree'}, {landing, landing+'^1'})
        self.assertFalse(any(c[0] in ('rev-list', 'log') for c in commands))

    def test_direct_landing_rejects_wrong_tree_unreachable_and_attribution_only_commits(self):
        wrong_tree = self.commit(self.tree('missing proof'), self.base, self.message())
        later = self.commit(self.tree('later attribution', proof=True), self.tip, self.message())
        detached = self.commit(self.tree('unpublished', proof=True), self.base, self.message())
        for landing, tip in ((wrong_tree, wrong_tree), (later, later), (detached, self.tip)):
            with self.subTest(landing=landing):
                self.git('update-ref', 'refs/remotes/origin/main', tip)
                rows = self.landed(); rows[0].update(commit=landing, push_confirmed_main=landing)
                send = unittest.mock.Mock()
                self.assertEqual(self.finalize(rows, tip, send)['results'], [{'seq':1, 'status':'conflict'}])
                send.assert_not_called()

    def test_side_branch_ancestry_does_not_supply_push_confirmation(self):
        main = self.commit(self.tree('main advance'), self.base)
        identity = f'{mirror.BOT} <{mirror.BOT_EMAIL}>'
        # U reaches L through its second parent, but keeps A's tree. The proof
        # never landed on main. Keeping its bytes at U also cannot attribute L.
        for first, second, proof, status in ((main, self.landing, False, 'retry'),
                (main, self.landing, True, 'retry'), (self.landing, main, False, 'final')):
            with self.subTest(first_parent=first, proof_at_merge=proof):
                body = (f'tree {self.tree("main advance", proof=proof)}\nparent {first}\nparent {second}\n'
                        f'author {identity} 2 +0000\ncommitter {identity} 2 +0000\n\nmerge\n')
                tip = self.git('hash-object', '-t', 'commit', '-w', '--stdin', data=body.encode()).decode().strip()
                self.git('update-ref', 'refs/remotes/origin/main', tip)
                self.git('merge-base', '--is-ancestor', self.landing, tip)
                send = unittest.mock.Mock(return_value={'ok':True, 'updated':1, 'finalized':[1]})
                rows = self.landed()
                if first != self.landing:
                    # F never observed remote main == L after pushing this side branch.
                    rows[0].pop('push_confirmed_main')
                result = self.finalize(rows, tip, send)
                self.assertEqual(result['results'][0]['status'], status)
                self.assertEqual(send.call_count, int(status == 'final'))

    def test_push_confirmation_must_name_the_exact_landing(self):
        for confirmation, status in ((None, 'retry'), (self.tip, 'conflict'),
                (True, 'conflict'), ({'main':self.landing}, 'conflict')):
            rows = self.landed()
            if confirmation is None:
                rows[0].pop('push_confirmed_main')
            else:
                rows[0]['push_confirmed_main'] = confirmation
            send = unittest.mock.Mock()
            self.assertEqual(self.finalize(rows, send=send)['results'], [{'seq':1, 'status':status}])
            send.assert_not_called()
        self.assertTrue(self.finalize()['ok'])

    def test_ancestry_failures_are_cached_per_batch_and_retried_on_replay(self):
        rows = self.batch_landing(self.base)
        tip = rows[0]['commit']
        self.git('update-ref', 'refs/remotes/origin/main', tip)
        original = mirror.git
        for failure in (subprocess.TimeoutExpired('git', 30), mirror.Refused('missing commit object')):
            checks, send = [], unittest.mock.Mock()
            def unavailable(*args, **opts):
                if args[0] == 'merge-base':
                    checks.append(args)
                    raise failure
                return original(*args, **opts)
            with patch.object(mirror, 'git', side_effect=unavailable):
                result = self.finalize(rows, tip, send)
            self.assertEqual([r['status'] for r in result['results']], ['retry', 'retry'])
            self.assertEqual(len(checks), 1)
            send.assert_not_called()
            self.assertTrue(self.finalize(rows, tip)['ok'])

    def test_report_keeps_L_when_unrelated_U_is_tip(self):
        calls = []
        result = self.finalize(send=lambda body: (calls.append(body) or {'ok':True,'updated':1,'finalized':body['seqs']}))
        self.assertTrue(result['ok'])
        self.assertEqual(result['results'], [{'seq':1,'status':'final','updated':1}])
        self.assertEqual(calls, [{'action':'mirrored','seqs':[1],'mirror_sha':self.tip,
            'landings':[{'seq':1,'path':'proofs/A.lean','blob':self.blob,'commit':self.landing,
                'attribution':{'handle':'alice','entryHash':'e'*64,'claim':'c1'}}]}])
        self.assertEqual(self.git('ls-tree', self.landing+'^1', '--', 'proofs/A.lean'), b'')
        wrong = self.landed(); wrong[0]['commit'] = self.tip
        self.assertEqual(self.finalize(wrong)['results'][0]['status'], 'conflict')

    def test_replacement_or_removal_before_recovery_does_not_erase_landing(self):
        for replacement in (True, False):
            original = self.blob
            self.blob = self.git('hash-object','-w','--stdin',data=b'shorter').decode().strip()
            tip = self.commit(self.tree('replacement',proof=replacement),self.tip)
            self.blob = original
            self.git('update-ref','refs/remotes/origin/main',tip)
            calls = []
            self.assertTrue(self.finalize(tip=tip,send=lambda b: (calls.append(b) or {'ok':True,'updated':1,'finalized':b['seqs']}))['ok'])
            self.assertEqual(calls[0]['landings'][0]['commit'],self.landing)

    def test_foreign_attribution_cannot_be_added_after_landing(self):
        wrong_messages = [
            self.message().replace('alice','bob'), self.message().replace('e'*64,'f'*64),
            self.message().replace('claim c1','claim c2'), self.message().replace('Receipt: 1','Receipt: 2'),
            self.message().replace(mirror.PUBLISHED_BY,''),
            self.message().replace(mirror.PUBLISHED_BY,'Receipt: 2 proofs/A.lean bob ' + 'f'*64 + '\n' + mirror.PUBLISHED_BY),
            self.message() + mirror.PUBLISHED_BY + '\n',
            'manual pull request\n\n' + self.message(),
        ]
        for msg, bot in [(m,True) for m in wrong_messages] + [(self.message(),False)]:
            foreign = self.commit(self.tree('foreign',proof=True),self.base,msg,bot=bot)
            tip = self.commit(self.tree('later',proof=True),foreign,self.message())
            self.git('update-ref','refs/remotes/origin/main',tip)
            rows = self.landed(); rows[0].update(commit=foreign, push_confirmed_main=foreign)
            send = unittest.mock.Mock()
            self.assertEqual(self.finalize(rows,tip,send)['results'][0]['status'],'conflict')
            send.assert_not_called()

    def test_merge_landing_rejects_copied_attribution(self):
        identity = f'{mirror.BOT} <{mirror.BOT_EMAIL}>'
        body = (f'tree {self.tree("merge",proof=True)}\nparent {self.base}\nparent {self.landing}\n'
                f'author {identity} 2 +0000\ncommitter {identity} 2 +0000\n\n{self.message()}\n')
        merged = self.git('hash-object','-t','commit','-w','--stdin',data=body.encode()).decode().strip()
        self.git('update-ref','refs/remotes/origin/main',merged)
        rows = self.landed(); rows[0].update(commit=merged, push_confirmed_main=merged)
        self.assertEqual(self.finalize(rows,merged)['results'][0]['status'],'conflict')

    def test_conflict_missing_blob_and_transport_failure_are_per_receipt(self):
        # A real attributed B landing shares the batch with a conflicting A.
        b_blob = self.git('hash-object','-w','--stdin',data=b'other').decode().strip()
        subtree = self.git('mktree',data=f'100644 blob {self.blob}\tA.lean\n100644 blob {b_blob}\tB.lean\n'.encode()).decode().strip()
        tree = self.git('mktree',data=f'040000 tree {subtree}\tproofs\n'.encode()).decode().strip()
        msg = '[site] 1 files (claim c2)\n\nReceipt: 2 proofs/B.lean bob ' + 'f'*64 + '\n' + mirror.PUBLISHED_BY + '\n'
        tip = self.commit(tree,self.tip,msg)
        self.git('update-ref','refs/remotes/origin/main',tip)
        good = {'seq':2,'path':'proofs/B.lean','blob':b_blob,'commit':tip,
                'push_confirmed_main':tip,
                'sha256':hashlib.sha256(b'other').hexdigest(),'handle':'bob','entryHash':'f'*64,'claim':'c2'}
        bad = {**self.landed()[0],'handle':'other'}
        calls = []
        result = self.finalize([bad,good],tip,lambda b: (calls.append(b) or {'ok':True,'updated':1,'finalized':b['seqs']}))
        self.assertFalse(result['ok'])
        self.assertEqual([r['status'] for r in result['results']],['conflict','final'])
        self.assertEqual([c['seqs'] for c in calls],[[2]])
        # Failed reachability for one L must not poison a different landing at U.
        detached = self.commit(self.tree('detached', proof=True), self.base, self.message())
        bad = {**self.landed()[0], 'commit':detached, 'push_confirmed_main':detached}
        result = self.finalize([bad, good], tip)
        self.assertEqual([r['status'] for r in result['results']], ['conflict', 'final'])
        # Missing loose object, still named by the complete tree; no lazy network or working-tree fallback.
        obj = self.repo/'objects'/self.blob[:2]/self.blob[2:]
        content = obj.read_bytes(); obj.unlink()
        result = self.finalize(self.landed()+[good],tip)
        self.assertEqual([r['status'] for r in result['results']],['retry','final'])
        obj.write_bytes(content)
        def failed_first(body):
            if body['seqs'] == [1]: raise RuntimeError('private diagnostic must not escape')
            return {'ok':True,'updated':1,'finalized':body['seqs']}
        self.assertEqual([r['status'] for r in self.finalize(self.landed()+[good],tip,failed_first)['results']],['retry','final'])
        # Malformed/duplicate records also cannot block a different receipt.
        result = self.finalize([self.landed()[0],self.landed()[0],{'seq':3,'path':'../x'},good],tip)
        self.assertEqual([r['status'] for r in result['results']],['conflict','conflict','conflict','final'])

    def test_sparse_checkout_never_supplies_finalization_bytes(self):
        (self.repo/'proofs').mkdir()
        (self.repo/'proofs/A.lean').write_text('wrong working-tree bytes')
        self.assertTrue(self.finalize()['ok'])
        calls = []
        original = mirror.git
        def record(*args,**opts):
            calls.append(args)
            return original(*args,**opts)
        with patch.object(mirror,'git',side_effect=record):
            self.assertTrue(self.finalize()['ok'])
        self.assertIn(('cat-file','blob',self.blob),calls)

    def test_invalid_hash_history_or_ref_is_fail_closed(self):
        rows = self.landed(); rows[0]['sha256'] = '0'*64
        self.assertEqual(self.finalize(rows)['results'][0]['status'],'conflict')
        with self.assertRaises(mirror.Refused): self.finalize(tip=self.base)
        (self.repo/'shallow').write_text(self.base+'\n')
        with self.assertRaises(mirror.Refused): self.finalize()

    def test_journal_replay_is_idempotent_and_no_pending_pages_are_read(self):
        calls = []
        def replay(body):
            calls.append(body)
            self.assertEqual(body['action'],'mirrored')
            return {'ok':True,'updated':0,'finalized':body['seqs']}
        self.assertEqual(self.finalize(send=replay)['updated'],0)
        self.assertEqual(self.finalize(send=replay)['results'][0]['status'],'final')
        self.assertEqual(len(calls),2)

    def test_ambiguous_or_wrong_receipt_acknowledgements_remain_retryable(self):
        answers = [None, {}, {'ok':True,'updated':0}, {'ok':True,'updated':1}]
        answers += [{'ok':True,'updated':0,'finalized':value}
                    for value in (None, [], [2], [1,2], [True], ['1'], 1, True)]
        for answer in answers:
            with self.subTest(answer=answer):
                result = self.finalize(send=lambda _: answer)
                self.assertFalse(result['ok'])
                self.assertEqual(result['updated'],0)
                self.assertEqual(result['results'],[{'seq':1,'status':'retry'}])

    def test_lost_response_retains_journal_until_explicit_replay_acknowledgement(self):
        journal, finalized = self.landed(), set()
        def lost(body):
            finalized.update(body['seqs'])
            raise TimeoutError('response lost after commit')
        result = self.finalize(journal,send=lost)
        self.assertEqual(result['results'],[{'seq':1,'status':'retry'}])
        self.assertFalse(result['ok'])
        def replay(body):
            self.assertTrue(set(body['seqs']) <= finalized)
            return {'ok':True,'updated':0,'finalized':body['seqs']}
        result = self.finalize(journal,send=replay)
        self.assertTrue(result['ok'])
        self.assertEqual(result['results'],[{'seq':1,'status':'final','updated':0}])

    def test_cli_reports_partial_results_and_exit_status_without_raw_errors(self):
        path = self.repo/'landed.json'; path.write_text(json.dumps(self.landed()))
        for answer, status in [({'ok':True,'updated':1,'finalized':[1]},0),
                ({'ok':True,'updated':0},1),({'error':'mirror_not_confirmed'},1)]:
            with patch.object(mirror,'post',return_value=answer), contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(mirror.main(['finalize',str(path),self.tip,'--repo',str(self.repo)]),status)
            self.assertEqual(json.loads(out.getvalue())['ok'],status==0)

    def test_default_off_and_refused_startup_do_no_io(self):
        for config, disabled_exit in [({'OMA_MIRROR_FINAL_CREDIT':'0'},0),
                ({'OMA_PUBLISHER_MIRROR':'0'},2),({'OMA_MAIN_WRITER':''},2),
                ({'OMA_MAIN_WRITER':'mixed'},2)]:
            with patch.dict(os.environ,config), patch.object(mirror,'post') as post, patch.object(mirror,'git') as git, contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(mirror.main(['finalize','missing','invalid']),disabled_exit)
                self.assertTrue(mirror.finalize_landed(None,None)['disabled'])
                self.assertEqual(bool(err.getvalue()),disabled_exit==2)
                post.assert_not_called(); git.assert_not_called()

    def test_redirects_cannot_forward_identity(self):
        self.assertIsNone(mirror.NoRedirect().redirect_request(None,None,None,None,None,None))


class Scope(unittest.TestCase):
    def test_old_landing_and_workflow_files_are_byte_identical_to_baseline(self):
        for name in ('tools/site_batch.sh','.github/workflows/credit-check.yml','.github/workflows/batch-pr.yml'):
            expected = subprocess.check_output(['git','show','dc3e425:'+name],cwd=ROOT)
            self.assertEqual((ROOT/name).read_bytes(),expected,name)


if __name__ == '__main__':
    unittest.main()
