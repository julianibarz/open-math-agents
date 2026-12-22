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
        self.env = patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT': '1'})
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
        return '[site] 1 files (claim c1)\n\nReceipt: 1 proofs/A.lean alice ' + 'e'*64 + '\n'

    def commit(self, tree, parent=None, message='fixture', bot=True):
        # Synthetic commit objects in an isolated fixture; never git commit/push or touch the worktree index.
        body = f'tree {tree}\n' + (f'parent {parent}\n' if parent else '')
        identity = f'{mirror.BOT} <{mirror.BOT_EMAIL}>' if bot else 'Fixture <fixture@example.test>'
        body += f'author {identity} 1 +0000\ncommitter {identity} 1 +0000\n\n{message}\n'
        return self.git('hash-object', '-t', 'commit', '-w', '--stdin', data=body.encode()).strip().decode()

    def page(self, **extra):
        return {'ok': True, 'more': False, 'files': [{'seq': 1, 'path': 'proofs/A.lean', 'gitBlob': self.blob,
            'handle': 'alice', 'entryHash': 'e'*64, 'claim': 'c1',
            'sha256': hashlib.sha256(b'example').hexdigest()}], **extra}

    def landed(self):
        return [{'path':'proofs/A.lean', 'blob':self.blob, 'commit':self.landing}]

    def test_report_keeps_L_when_unrelated_U_is_tip(self):
        request = mirror.prepare(self.page(), self.landed(), self.tip, repo=self.repo)
        self.assertEqual(request, {'action':'mirrored', 'seqs':[1], 'mirror_sha':self.tip,
            'landings':[{'seq':1, **self.landed()[0], 'attribution':{'handle':'alice','entryHash':'e'*64,'claim':'c1'}}]})
        self.assertEqual(self.git('ls-tree', self.landing+'^1', '--', 'proofs/A.lean'), b'')
        self.assertNotEqual(self.git('ls-tree', self.tip+'^1', '--', 'proofs/A.lean'), b'')
        wrong = self.landed(); wrong[0]['commit'] = self.tip
        with self.assertRaises(mirror.Refused): mirror.prepare(self.page(), wrong, self.tip, repo=self.repo)

    def test_merge_landing_is_main_merge_not_branch_commit(self):
        # Even copied, otherwise-valid site metadata cannot authorize a manual merge.
        identity = f'{mirror.BOT} <{mirror.BOT_EMAIL}>'
        body = (f'tree {self.tree("merge", proof=True)}\nparent {self.base}\nparent {self.landing}\n'
                f'author {identity} 2 +0000\ncommitter {identity} 2 +0000\n\n{self.message()}\n')
        merged = self.git('hash-object', '-t', 'commit', '-w', '--stdin', data=body.encode()).strip().decode()
        self.git('update-ref', 'refs/remotes/origin/main', merged)
        landed = self.landed(); landed[0]['commit'] = merged
        self.assertEqual(mirror.first_landing('proofs/A.lean', self.blob, merged, self.repo), merged)
        with self.assertRaises(mirror.AttributionConflict):
            mirror.prepare(self.page(), landed, merged, repo=self.repo)

    def test_foreign_identical_bytes_never_finalize_or_reconcile(self):
        messages = [
            'Merge pull request #999 from bob/statement',
            self.message().replace('Receipt: 1 ', 'Receipt: 2 '),
            self.message().replace('alice', 'bob'),
            self.message().replace('e'*64, 'b'*64),
            self.message().replace('claim c1', 'claim c2'),
            self.message().replace('[site] 1 files (claim c1)', 'Merge pull request #999'),
            self.message() + 'Receipt: 2 proofs/A.lean bob ' + 'b'*64 + '\n',
            '[site] 1 files (claim c1)\n\n' + mirror.PUBLISHED_BY + '\n',
        ]
        for message, bot in [(m, True) for m in messages] + [(self.message(), False)]:
            with self.subTest(message=message, bot=bot):
                foreign = self.commit(self.tree('foreign', proof=True), self.base, message, bot)
                # Matching attribution added later cannot rewrite the first landing's identity.
                tip = self.commit(self.tree('later', proof=True), foreign, self.message())
                self.git('update-ref', 'refs/remotes/origin/main', tip)
                landed = [{'path':'proofs/A.lean','blob':self.blob,'commit':foreign}]
                for recover in (False, True):
                    calls = []
                    def send(body):
                        calls.append(body)
                        self.assertEqual(body['action'], 'mirror_pending', 'must not finalize or auto-revoke')
                        return self.page()
                    with self.assertRaises(mirror.AttributionConflict):
                        if recover: mirror.reconcile(tip, repo=self.repo, send=send)
                        else: mirror.finalize_landed(landed, tip, repo=self.repo, send=send)
                    self.assertEqual(len(calls), 1)

    def test_publisher_attribution_and_direct_site_attribution_both_work(self):
        for message in (self.message(), self.message() + mirror.PUBLISHED_BY + '\n'):
            landing = self.commit(self.tree('published', proof=True), self.base, message)
            self.git('update-ref', 'refs/remotes/origin/main', landing)
            report = mirror.prepare(self.page(), [{'path':'proofs/A.lean','blob':self.blob,'commit':landing}], landing, repo=self.repo)
            self.assertEqual(report['seqs'], [1])
            self.assertEqual(report['landings'][0]['attribution']['entryHash'], 'e'*64)

    def test_invalid_evidence_and_shallow_history_fail_closed(self):
        for field, value in [('path','../outside'), ('blob','0'*40), ('commit',self.base)]:
            landed = self.landed(); landed[0][field] = value
            with self.assertRaises(mirror.Refused): mirror.prepare(self.page(), landed, self.tip, repo=self.repo)
        for field, value in [('sha256','0'*64), ('seq',True)]:
            page = self.page(); page['files'][0][field] = value
            with self.assertRaises(mirror.Refused): mirror.prepare(page, self.landed(), self.tip, repo=self.repo)
        with self.assertRaises(mirror.Refused): mirror.prepare(self.page(), self.landed(), self.landing, repo=self.repo)
        (self.repo/'shallow').write_text(self.base+'\n')
        with self.assertRaises(mirror.Refused): mirror.prepare(self.page(), self.landed(), self.tip, repo=self.repo)

    def test_function_paginates_and_replay_is_noop(self):
        calls = []
        def send(body):
            calls.append(body)
            if body['action'] == 'mirrored': return {'ok':True,'updated':1}
            if body['after'] == 0: return self.page(more=True)
            return {'ok':True,'more':False,'files':[]}
        self.assertEqual(mirror.finalize_landed(self.landed(),self.tip,repo=self.repo,send=send),
                         {'ok':True,'matched':1,'updated':1})
        self.assertEqual([c['action'] for c in calls], ['mirror_pending','mirrored','mirror_pending'])
        self.assertEqual(calls[-1]['after'],1)
        self.assertEqual(mirror.finalize_landed(self.landed(),self.tip,repo=self.repo,
            send=lambda _: {'ok':True,'more':False,'files':[]}), {'ok':True,'matched':0,'updated':0})

    def test_reconcile_recovers_lost_notification_and_partial_failure_is_retryable(self):
        calls = []
        def send(body):
            calls.append(body)
            return self.page() if body['action']=='mirror_pending' else {'ok':True,'updated':1}
        self.assertEqual(mirror.reconcile(self.tip,repo=self.repo,send=send)['updated'],1)
        self.assertEqual(calls[-1]['landings'][0]['commit'],self.landing)
        with self.assertRaises(mirror.Refused):
            mirror.finalize_landed(self.landed(),self.tip,repo=self.repo,
                send=lambda b: self.page() if b['action']=='mirror_pending' else {'error':'mirror_not_confirmed','updated':0})

    def test_cli_prepare_emits_exact_producer_request(self):
        page, landed = self.repo/'page.json', self.repo/'landed.json'
        page.write_text(json.dumps(self.page())); landed.write_text(json.dumps(self.landed()))
        run = subprocess.run(['bash',str(ROOT/'tools/accept_mirror.sh'),'prepare',str(page),str(landed),self.tip,
            '--repo',str(self.repo)], capture_output=True, text=True, check=True)
        self.assertEqual(json.loads(run.stdout)['landings'][0]['commit'],self.landing)

    def test_cli_finalize_invokes_the_producer(self):
        path = self.repo/'landed.json'; path.write_text(json.dumps(self.landed()))
        calls = []
        def send(body):
            calls.append(body)
            return self.page() if body['action']=='mirror_pending' else {'ok':True,'updated':1}
        with patch.object(mirror,'post',side_effect=send), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(mirror.main(['finalize',str(path),self.tip,'--repo',str(self.repo)]),0)
        self.assertEqual(json.loads(out.getvalue())['updated'],1)
        self.assertEqual(calls[-1]['landings'][0]['commit'],self.landing)

    def test_default_off_does_not_read_or_request(self):
        with patch.dict(os.environ, {'OMA_MIRROR_FINAL_CREDIT':'0'}), patch.object(mirror,'post') as post, patch.object(mirror,'git') as git:
            self.assertEqual(mirror.main(['finalize','missing','invalid']),0)
            self.assertTrue(mirror.finalize_landed(None,None)['disabled'])
            self.assertTrue(mirror.reconcile(None)['disabled'])
            post.assert_not_called(); git.assert_not_called()

    def test_redirects_cannot_forward_identity(self):
        self.assertIsNone(mirror.NoRedirect().redirect_request(None,None,None,None,None,None))


class SiteBatch(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='.mirror-site-', dir=ROOT)
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.script = (ROOT/'tools/site_batch.sh').read_text()

    def run_bash(self, body, flag):
        return subprocess.run(['bash','-c','set -euo pipefail\n'+body], check=True, text=True,
            capture_output=True, env={**os.environ,'OMA_MIRROR_FINAL_CREDIT':flag,'BC':str(self.repo),
            'SITE_DEADLINE':'0'}).stdout

    def test_accept_filter_retains_provisional_only_when_enabled(self):
        code = self.script.split('accept_send() {',1)[1].split('# Build C: run only',1)[0]
        code = 'accept_send() {'+code
        body = code + r'''
          log() { :; }
          curl() { cat >/dev/null; printf '%s' "$ANSWER" > "$ao"; echo 200; }
          ANSWER='{"results":[{"seq":1,"credited":true,"creditStage":"provisional"},{"seq":2,"credited":true,"creditStage":"final"},{"seq":3,"credited":true}]}'
          ks=(0 1 2); SEQ=(1 2 3); PATHS=(proofs/a.lean proofs/b.lean proofs/c.lean)
          VERDICT=(accepted accepted accepted); REASON=(); REPORTED=()
          CLAIM=claim; files='[]'; oidc=fixture; SITE=https://example.test
          accept_send 1
          printf '%s\n' "${VERDICT[@]}"
        '''
        self.assertEqual(self.run_bash(body,'1').splitlines(),['accepted','credited','credited'])
        self.assertEqual(self.run_bash(body,'0').splitlines(),['credited']*3)

    def test_landing_integration_passes_exact_list_after_fetch_and_sync_and_off_is_noop(self):
        code = 'mirror_finalize() ('+self.script.split('mirror_finalize() (',1)[1].split('if [[ ${1:-} == --release ]]',1)[0]
        body = code + r'''
          log() { :; }
          ROOT=/fixture; WS=/fixture; MAIN_REF=refs/batch/main; G=(fixture_git)
          timeout() { shift 3; "$@"; }
          fixture_git() { if [[ $1 == fetch ]]; then echo fetch >> "$BC/trace"; else printf '%040d\n' 3; fi; }
          ms_bounded() { echo sync >> "$BC/trace"; }
          token() { echo fixture; }
          bash() { printf '%s\n' "$*" >> "$BC/trace"; }
          N=2; LANDED_AT=([0]=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
          PATHS=(proofs/A.lean proofs/B.lean); BLOB=(bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb cccccccccccccccccccccccccccccccccccccccc)
          declare -A SPLIT_GONE=()
          mirror_landings
        '''
        self.run_bash(body,'0')
        self.assertEqual(list(self.repo.iterdir()),[])
        self.run_bash(body,'1')
        self.assertEqual(json.loads((self.repo/'mirror-landed.json').read_text()),
            [{'path':'proofs/A.lean','blob':'b'*40,'commit':'a'*40}])
        trace = (self.repo/'trace').read_text().splitlines()
        self.assertEqual(trace[:2],['fetch','sync'])
        self.assertIn('accept_mirror.sh finalize',trace[2])
        self.assertIn('--main-ref refs/batch/main',trace[2])
        self.assertIn('mirror_landings || log',self.script)
        self.assertIn('mirror_finalize reconcile || log',self.script)
        self.assertIn('withProvisional: true',self.script)


if __name__ == '__main__':
    unittest.main()
