"""Exercise exact-head handoff evidence and a retry after a lost storage reply."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from uuid import uuid4

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import writer_admission
from writer_admission import (checked_request, database_environment, filing_time, lane_request, offer,
                              persistent, restore_request, review_state, snapshot, store, waiting)

PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
HANDOFF_DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'


def sql(query):
    return subprocess.check_output(PSQL, input=query, text=True).strip()


def has_035():
    return HANDOFF_DB and sql("select to_regclass('merger_handoff.review_file') is not null;") == 't'


def oid(n):
    return f'{n:040x}'


class Fixture(unittest.TestCase):
    def git(self, *args):
        return subprocess.check_output(['git', '-C', self.repo, *args], text=True).strip()

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        self.repo = self.work / 'base'
        self.repo.mkdir()
        self.git('init', '-q')
        self.git('config', 'user.name', 'Writer fixture')
        self.git('config', 'user.email', 'writer@example.invalid')
        (self.repo / 'tools').mkdir()
        (self.repo / 'tools/lint.py').write_text('# trusted lint fixture\n')
        (self.repo / 'data').mkdir()
        (self.repo / 'data/catalog.json').write_text('{"problems": []}\n')
        self.git('add', 'tools', 'data')
        self.git('commit', '-qm', 'trusted base')
        self.base = self.git('rev-parse', 'HEAD')
        self.path = 'proofs/exact.lean'
        self.proof = self.repo / self.path
        self.proof.parent.mkdir()
        self.proof.write_text('-- original checked submission\n')
        self.git('add', self.path)
        self.git('commit', '-qm', 'submitted revision')
        self.head = self.git('rev-parse', 'HEAD')
        self.git('reset', '-q', '--mixed', self.base)
        self.artifact = self.work / 'artifact'
        self.artifact.mkdir()
        (self.artifact / 'pr.txt').write_text('19\n')
        (self.artifact / 'verdict.json').write_text('{"verdict":"accepted"}\n')
        self.lint = self.work / 'relint.json'
        self.lint.write_text(json.dumps(dict(ok=True, file=self.path)))
        (self.work / 'writer-lint-base').write_text(self.base + '\n')
        self.row = self.row_path = self.work / '50.1'
        self.queue_row = f'50\t{self.head}\t1\turl\ttime\tsuccess\tReviewer’s proof'
        self.row.write_text(self.queue_row + '\n')

    def request(self):
        return checked_request(self.work, self.row, '19', self.head, self.path, 'new', self.lint)


class AdmissionTest(Fixture):
    def test_exact_blob_and_original_row(self):
        request = self.request()
        self.assertEqual(request['head'], self.head)
        self.assertEqual(request['checked_base'], self.base)
        self.assertEqual(request['blob'], self.git('rev-parse', f'{self.head}:{self.path}'))
        self.assertEqual(request['queue_row'], self.queue_row)
        self.proof.write_text('-- different content\n')
        with self.assertRaisesRegex(ValueError, 'differs from the head'):
            self.request()

    def test_rejected_or_missing_evidence(self):
        (self.artifact / 'verdict.json').write_text('{"verdict":"rejected"}\n')
        with self.assertRaisesRegex(ValueError, 'acceptance or trusted lint'):
            self.request()
        (self.artifact / 'verdict.json').write_text('{"verdict":"accepted"}\n')
        (self.work / 'writer-lint-base').unlink()
        with self.assertRaises(FileNotFoundError):
            self.request()
        self.row.write_text(self.queue_row.replace(self.head, '0' * 40) + '\n')
        with self.assertRaisesRegex(ValueError, 'original review row'):
            self.request()

    def test_changed_lint_inputs_are_deferred(self):
        (self.repo / 'data/catalog.json').write_text('{}\n')
        with self.assertRaisesRegex(ValueError, 'lint inputs differ'):
            self.request()

    def test_writer_database_requires_verified_transport(self):
        url = 'postgresql://worker%40pool:secret%3Aencoded@writer.example:6543/dedicated?sslmode=require'
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url, PGHOSTADDR='wrong', PGSERVICE='wrong'):
            env = database_environment()
        self.assertNotIn('OMA_WRITER_PG_URL', env)
        self.assertNotIn('PGHOSTADDR', env)
        self.assertNotIn('PGSERVICE', env)
        self.assertEqual((env['PGHOST'], env['PGPORT'], env['PGDATABASE'], env['PGUSER']),
                         ('writer.example', '6543', 'dedicated', 'worker@pool'))
        self.assertEqual((env['PGPASSWORD'], env['PGSSLMODE']), ('secret:encoded', 'verify-full'))
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url.replace('require', 'disable')):
            with self.assertRaisesRegex(ValueError, 'invalid dedicated writer database URL'):
                database_environment()

        ca = self.work / 'supabase-ca.pem'
        ca.touch()
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE=str(ca),
                        PGSSLROOTCERT='overridden.pem', PGSSLMODE='disable'):
            env = database_environment()
        self.assertEqual((env['PGSSLROOTCERT'], env['PGSSLMODE']), (str(ca), 'verify-full'))
        with patch.dict(os.environ, OMA_WRITER_PG_URL=url, OMA_WRITER_PG_CA_FILE='missing.pem'):
            with self.assertRaisesRegex(ValueError, 'invalid dedicated writer CA file'):
                database_environment()

    @unittest.skipUnless(HANDOFF_DB, 'requires isolated Postgres fixture')
    def test_a_store_without_035_names_no_landing_after_one_catalog_read(self):
        # Round 6: on a 028-only store (or with 035 applied) the first question reads the catalog; on 028 the answer is
        # "store 028" and nothing else is asked (the lanes then keep it for their run: no further call).
        out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                             input=oid(0x97) + '\n', capture_output=True, text=True, check=True).stdout.split('\n')[0]
        self.assertEqual(out, 'store 035' if has_035() else 'store 028')

    @unittest.skipUnless(os.environ.get('OMA_TEST_HANDOFF_DB') == '1', 'requires isolated Postgres fixture')
    def test_committed_request_survives_lost_acknowledgement(self):
        sql = "select count(*) from merger_handoff.review where pr = 19;"
        psql = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
        self.assertEqual(subprocess.check_output(psql, input=sql, text=True).strip(), '0')
        request = self.request()
        self.assertEqual(offer(request, 2), 'closed')
        subprocess.run(psql, input="SELECT merger_handoff.admission(now() + interval '1 minute');",
                       text=True, check=True, stdout=subprocess.DEVNULL)
        # Only the reply is lost. The fixture forwards the exact SQL to the real database.
        import shutil

        wrapper = self.work / 'psql'
        real_psql = shutil.which('psql')
        wrapper.write_text(f'#!{sys.executable}\nimport subprocess, sys\n'
                           f'subprocess.run([{real_psql!r}, *sys.argv[1:]], '
                           'stdin=sys.stdin, stdout=subprocess.DEVNULL, check=True)\nraise SystemExit(1)\n')
        wrapper.chmod(0o755)
        with patch.dict(os.environ, PATH=f'{self.work}:{os.environ["PATH"]}'):
            with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
                offer(request, 2)
        self.assertEqual(subprocess.check_output(psql, input=sql, text=True).strip(), '1')
        self.assertEqual(offer(request, 2), 'acknowledged')
        self.assertEqual(offer(dict(request, blob='0' * 40), 2), 'conflict')
        self.assertEqual(subprocess.check_output(psql, input=sql, text=True).strip(), '1')
        pending = 'select row_to_json(r) from merger_handoff.pending(2) r;'
        row = json.loads(subprocess.check_output(psql, input=pending, text=True))
        self.assertEqual({key: row[key] for key in request}, request)
        self.assertIsNone(row['disposition'])
        self.assertEqual(review_state(19, self.head), 'pending')
        self.assertEqual(review_state(20, self.head, self.path), 'blocked')
        self.assertEqual(review_state(20, self.head, 'proofs/different.lean'), 'ordinary')
        self.assertEqual(review_state(18, self.head, self.path), 'ordinary')
        sibling = dict(request, pr=20, queue_row=request['queue_row'].replace('50\t', '51\t', 1))
        self.assertEqual(offer(sibling, 2), 'acknowledged')
        self.assertEqual([r['pr'] for r in waiting()], [19, 20])
        cold = self.work / 'cold'
        (cold / 'review-rows').mkdir(parents=True)
        (cold / 'done').mkdir()
        snapshot(cold, restore=True)
        self.assertEqual((cold / 'review-rows/50.1').read_text(), request['queue_row'] + '\n')
        self.assertEqual((cold / 'writer-turns/50.1').read_text(), f'19\t{self.path}\n')
        self.assertIn(f'19.{self.head}\t50.1\n', (cold / 'writer-pending.tsv').read_text())
        (cold / 'review-rows/50.1').write_text('existing row\n')
        with self.assertRaisesRegex(ValueError, 'saved queue row disagree'):
            snapshot(cold, restore=True)
        self.assertEqual((cold / 'review-rows/50.1').read_text(), 'existing row\n')
        self.assertEqual(offer(dict(sibling, pr=21), 2), 'full')
        subprocess.run(psql, input="UPDATE merger_handoff.review SET disposition = 'retry' WHERE pr = 19;",
                       text=True, check=True)
        self.assertEqual(offer(request, 2), 'retry')
        self.assertEqual(review_state(19, self.head, self.path), 'ordinary')
        self.assertEqual([r['pr'] for r in waiting()], [20])


class LaneContractTest(unittest.TestCase):
    """035 request validation (no database)."""

    def test_lane_request_validation(self):
        files = [dict(path='proofs/a.lean', blob=oid(1), mode='new'),
                 dict(path='statements/b.lean', blob=oid(2), mode='new')]
        item = lane_request('site', 'claim-7', oid(9), '2026-12-13T10:00:00Z',
                            dict(files=files, receipts=[{'seq': 7}], checked_base=oid(3)))
        # A [site] row is one single-parent commit: no parents of its own (integration: phaseb-integrated).
        self.assertEqual((item['lane'], item['ref_key'], item['parents']), ('site', 'claim-7', []))
        self.assertNotIn('landing', item)
        # The lanes' landing fields (PB4): kept in `landing`, validated per lane.
        tag = f'refs/tags/oma-lane/site/c7/{oid(5)[:12]}'
        site = lane_request('site', 'c7', oid(9), '2026-12-13T10:00:00Z',
                            dict(files=files, receipts=[], parents=[], checked_base=oid(3), commit=oid(5),
                                 message='[site] 2 files (claim c7)\n\nReceipt: 1 proofs/a.lean h', claim='c7',
                                 objects_ref=tag))
        self.assertEqual(site['landing']['objects_ref'], tag)
        batch = lane_request('batch', '5', oid(9), '2026-12-13T10:00:00Z',
                             dict(files=files, parents=[oid(9)], checked_base=oid(3), commit=oid(5), pr=5,
                                  author='someone', message='[batch] 2 files from @someone (#5)',
                                  objects_ref='refs/pull/5/head'))
        self.assertEqual(batch['landing']['pr'], 5)
        for lane, key, extra in (('batch', '5', dict(objects_ref='refs/pull/6/head', message='m')),
                                 ('batch', '5', dict(objects_ref='refs/pull/5/head')),
                                 ('site', 'c7', dict(objects_ref='refs/tags/oma-lane/site/c8/0123456789ab', message='m')),
                                 ('site', 'c7', dict(objects_ref=tag, message='m', pr=5)),
                                 ('pr', '19', dict(objects_ref='refs/pull/19/head', message='m'))):
            with self.assertRaises(ValueError, msg=(lane, extra)):
                lane_request(lane, key, oid(9), '2026-12-13T10:00:00Z',
                             dict(files=files[:1], checked_base=oid(3), policy_tree=oid(4),
                                  queue_row=f'50\t{oid(9)}\t1', **extra) if lane == 'pr' else
                             dict(files=files, checked_base=oid(3), **extra))
        self.assertEqual(item['filing_at'], '2026-12-13T10:00:00+00:00')
        self.assertNotIn('pr', item)
        bad = [
            ('mail', 'claim-7', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3))),
            ('site', '-x', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3))),
            ('site', 'c', 'HEAD', '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00', dict(files=files, checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=files)),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=[], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=files + files[:1], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z',
             dict(files=[dict(files[1], mode='replace')], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z',
             dict(files=[dict(files[0], path='tools/x.lean')], checked_base=oid(3))),
            ('site', 'c', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3), extra=1)),
            ('batch', '5', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3), queue_row='x')),
            # The PR lane needs its PR number, exactly one file, the policy tree and the original row.
            ('pr', '19', oid(9), '2026-12-13T10:00:00Z', dict(files=files, checked_base=oid(3), policy_tree=oid(4),
                                                             queue_row=f'50\t{oid(9)}\t1')),
            ('pr', '19', oid(9), '2026-12-13T10:00:00Z', dict(files=files[:1], checked_base=oid(3),
                                                             queue_row=f'50\t{oid(9)}\t1')),
            ('pr', 'c7', oid(9), '2026-12-13T10:00:00Z', dict(files=files[:1], checked_base=oid(3),
                                                             policy_tree=oid(4), queue_row=f'50\t{oid(9)}\t1')),
        ]
        for args in bad:
            with self.assertRaises(ValueError, msg=args[:2]):
                lane_request(*args)
        pr = lane_request('pr', '19', oid(9), '2026-12-13T11:00:00+01:00',
                          dict(files=files[:1], checked_base=oid(3), policy_tree=oid(4),
                               queue_row=f'50\t{oid(9)}\t1'))
        self.assertEqual((pr['pr'], pr['path'], pr['blob'], pr['mode']), (19, 'proofs/a.lean', oid(1), 'new'))
        self.assertEqual(pr['filing_at'], '2026-12-13T10:00:00+00:00')
        self.assertRaises(ValueError, filing_time, '13 Dec 2026')

    def test_cli_rejects_malformed_offer_options(self):
        for options in (['--shadow', '--shadow'], ['128', '256'], ['--fast'], ['0'], ['--filing-at=yesterday']):
            result = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'offer',
                                     'w', 'r', '19', oid(1), 'proofs/a.lean', 'new', 'l', *options],
                                    capture_output=True, text=True, env=dict(os.environ, PATH='/nonexistent'))
            self.assertEqual(result.returncode, 1, options)
            self.assertEqual(result.stdout, '')


@unittest.skipUnless(has_035(), 'requires isolated Postgres fixture with migration 035')
class PublisherStoreTest(Fixture):
    """Migration 035: lanes, filing order across lanes, limits, shadow rows."""

    def setUp(self):
        super().setUp()
        self.reset()
        self.addCleanup(self.reset)

    @staticmethod
    def reset():
        sql("""TRUNCATE merger_handoff.review_file, merger_handoff.credit, merger_handoff.attempt,
                        merger_handoff.review RESTART IDENTITY;
               UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL;
               DELETE FROM merger_handoff.publisher_limits;
               INSERT INTO merger_handoff.publisher_limits DEFAULT VALUES;""")

    def open_admission(self):
        # The sole publisher's admission (publisher_limits in use).
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')

    def close_admission(self):
        self.assertEqual(sql('SELECT merger_handoff.admission(NULL);'), 't')

    def cli(self, *args):
        return subprocess.check_output([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), *args],
                                       text=True).strip()

    def lane_file(self, name, **request):
        path = self.work / name
        path.write_text(json.dumps(request))
        return str(path)

    def pending_ids(self, width=50):
        return [int(n) for n in sql(f'SELECT id FROM merger_handoff.pending({width});').split()]

    def stage(self, *members, main=None):
        main = main or members[-1][2]
        plan = dict(main_before=oid(0xa), main_after=main, journal_before=None, journal_after=oid(0xb),
                    owner_before=oid(0xc), owner_after=oid(0xd),
                    members=[dict(id=i, head=h, merge=m) for i, h, m in members])
        return sql(f"SELECT merger_handoff.stage('{json.dumps(plan)}'::jsonb);")

    def stored(self, lane, key):
        return json.loads(sql(f"SELECT row_to_json(r) FROM merger_handoff.review r "
                              f"WHERE lane = '{lane}' AND ref_key = '{key}';"))

    def test_lane_filing_order_across_lanes(self):
        self.open_admission()
        request = dict(self.request(), filing_at=filing_time('2026-12-13T10:05:00Z'))
        self.assertEqual(offer(request), 'acknowledged')
        pr_row = self.stored('pr', '19')
        self.assertEqual((pr_row['lane'], pr_row['parents'], pr_row['files']),
                         ('pr', [self.head], [dict(path=self.path, blob=request['blob'], mode='new')]))
        # A site claim filed earlier on the same path goes first, whatever lane.
        site = self.lane_file('site.json', files=[dict(path=self.path, blob=oid(0x51), mode='new'),
                                                  dict(path='statements/other.lean', blob=oid(0x52), mode='new')],
                              receipts=[dict(seq=7, handle='h')], checked_base=self.base)
        self.assertEqual(self.cli('offer-lane', 'site', 'claim-7', oid(0x50), '2026-12-13T10:00:00Z', site),
                         'acknowledged')
        self.assertEqual(self.cli('offer-lane', 'site', 'claim-7', oid(0x50), '2026-12-13T10:00:00Z', site),
                         'acknowledged')
        # Unique key (lane, ref_key, head): the same key in another lane is another row.
        batch = self.lane_file('batch.json', files=[dict(path='proofs/batch.lean', blob=oid(0x61), mode='new')],
                               parents=[oid(0x60)], checked_base=self.base)
        self.assertEqual(self.cli('offer-lane', 'batch', '19', self.head, '2026-12-13T10:10:00Z', batch),
                         'acknowledged')
        site_row = self.stored('site', 'claim-7')
        batch_row = self.stored('batch', '19')
        self.assertIsNone(site_row['pr'])
        self.assertEqual(site_row['receipts'], [dict(seq=7, handle='h')])
        self.assertEqual(sql(f"SELECT string_agg(path, ',' ORDER BY path) FROM merger_handoff.review_file "
                             f"WHERE review_id = {site_row['id']};"), f'{self.path},statements/other.lean')
        self.assertEqual(self.pending_ids(), [site_row['id'], batch_row['id']])
        self.assertEqual(review_state(19, self.head, self.path), 'pending')
        self.assertEqual(review_state(30, oid(0x30), self.path), 'blocked')
        five = "SELECT merger_handoff.review_state('pr', '31', '{}', '{}', '{}');"
        self.assertEqual(sql(five.format(oid(0x31), self.path, '2026-12-13T09:00:00Z')), 'ordinary')
        self.assertEqual(sql(five.format(oid(0x31), self.path, '2026-12-13T10:01:00Z')), 'blocked')
        self.assertEqual(sql(five.format(oid(0x31), 'proofs/free.lean', '2026-12-13T10:01:00Z')), 'ordinary')
        # stage() refuses a member with an older undecided same-path row in another lane.
        self.assertEqual(self.stage((pr_row['id'], self.head, oid(0x70))), 'f')
        self.assertEqual(self.cli('wait', 'site', 'claim-7', oid(0x50), '0'), 'timeout')
        self.assertEqual(self.stage((site_row['id'], oid(0x50), oid(0x71)),
                                    (batch_row['id'], self.head, oid(0x72))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x72)}', '{oid(0xb)}');"), 't')
        self.assertEqual(self.cli('wait', 'site', 'claim-7', oid(0x50), '5'), f'merged {oid(0x71)}')
        self.assertEqual(self.cli('wait', 'site', 'claim-8', oid(0x50), '5'), 'returned missing')
        self.assertEqual(self.pending_ids(), [pr_row['id']])
        self.assertEqual(review_state(18, oid(0x18), self.path), 'ordinary')  # the site claim has landed
        self.assertEqual(review_state(30, oid(0x30), self.path), 'blocked')  # PR 19 is still undecided
        # PR-lane credits stay with writer_credit.py; the other lanes claim their own.
        self.assertEqual(sql(f"SELECT count(*) FROM merger_handoff.claim_credit('{uuid4()}', 32);"), '0')
        claimed = sql(f"SELECT lane || ' ' || ref_key FROM merger_handoff.claim_credit_lane('site', '{uuid4()}', 32);")
        self.assertEqual(claimed, 'site claim-7')
        self.assertEqual([r['pr'] for r in waiting()], [19])

    def test_each_path_is_ordered_by_its_own_file_filing_time(self):
        self.open_admission()
        other = 'proofs/other.lean'
        # A [site] row filed at 10:00 (its earliest receipt) whose receipt for `other` was filed at 10:20.
        site = lane_request('site', 'c1', oid(0x41), '2026-12-13T10:00:00Z', dict(
            files=[dict(path=self.path, blob=oid(0x42), mode='new', filing_at='2026-12-13T10:00:00Z'),
                   dict(path=other, blob=oid(0x43), mode='new', filing_at='2026-12-13T10:20:00+00:00')],
            checked_base=self.base))
        self.assertEqual(offer(site), 'acknowledged')
        self.assertEqual(offer(site), 'acknowledged')  # the same request again (normalised times) is the same row
        request = self.request()
        # A PR on `other` filed at 10:10 goes before the receipt filed at 10:20 there (the row's 10:00 does not count) ...
        late = dict(request, pr=20, queue_row=self.queue_row.replace('50\t', '60\t', 1), path=other,
                    filing_at=filing_time('2026-12-13T10:10:00Z'))
        # ... and a PR on the first path filed at 10:05 waits behind that path's receipt (10:00).
        early = dict(request, filing_at=filing_time('2026-12-13T10:05:00Z'))
        self.assertEqual(offer(late), 'acknowledged')
        self.assertEqual(offer(early), 'acknowledged')
        ids = {key: self.stored(*key)['id'] for key in (('site', 'c1'), ('pr', '20'), ('pr', '19'))}
        frontier = [int(n) for n in sql('SELECT id FROM merger_handoff.frontier(50);').split()]
        self.assertEqual(frontier, [ids['pr', '20']])
        self.assertEqual(sql(f"SELECT filing_at = '2026-12-13T10:20:00Z' FROM merger_handoff.review_file "
                             f"WHERE review_id = {ids['site', 'c1']} AND path = '{other}';"), 't')
        five = "SELECT merger_handoff.review_state('pr', '31', '{}', '{}', '{}');"
        self.assertEqual(sql(five.format(oid(0x31), other, '2026-12-13T10:15:00Z')), 'blocked')  # PR 20 at 10:10
        self.assertEqual(sql(five.format(oid(0x31), other, '2026-12-13T10:05:00Z')), 'ordinary')  # nothing before
        with self.assertRaises(ValueError):  # the PR lane's one file has the row's own time only
            lane_request('pr', '19', self.head, '2026-12-13T10:00:00Z', dict(
                files=[dict(path=self.path, blob=oid(0x42), mode='new', filing_at='2026-12-13T10:00:00Z')],
                checked_base=self.base, policy_tree=self.base, queue_row=self.queue_row))

    def test_site_members_share_one_aggregated_commit(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        ids = []
        for n in (1, 2):
            request = dict(files=[dict(path=f'proofs/s{n}.lean', blob=oid(0x80 + n), mode='new')],
                           checked_base=self.base)
            self.assertEqual(offer(lane_request('site', f'c{n}', oid(0x90 + n), '2026-12-13T10:00:00Z', request)),
                             'acknowledged')
            ids.append(self.stored('site', f'c{n}')['id'])
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')
        pr_id = self.stored('pr', '19')['id']
        # A site commit cannot be shared with a PR member, and PR merges stay distinct.
        self.assertEqual(self.stage((ids[0], oid(0x91), oid(0x99)), (pr_id, self.head, oid(0x99))), 'f')
        self.assertEqual(self.stage((ids[0], oid(0x91), oid(0x99)), (ids[1], oid(0x92), oid(0x99))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x99)}', '{oid(0xb)}');"), 't')
        self.assertEqual(sql(f"SELECT count(*) FROM merger_handoff.credit WHERE merge = '{oid(0x99)}';"), '2')

    def test_closed_admission_keeps_a_retry_row_and_decided_rows_pass(self):
        self.close_admission()
        request = self.request()
        self.assertEqual(offer(request, 128), 'closed')
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.review;'), '0')
        # The slot keeps its decision as an ordinary retry row (review-rows plus writer-turns) and exits 75.
        root = self.work / 'state'
        (root / 'review-rows').mkdir(parents=True)
        restore_request(root, request)
        self.assertEqual((root / 'review-rows/50.1').read_text(), self.queue_row + '\n')
        self.assertEqual((root / 'writer-turns/50.1').read_text(), f'19\t{self.path}\n')
        self.open_admission()
        self.assertEqual(offer(request, 128), 'acknowledged')
        # Already decided: answered while admission is closed.
        self.close_admission()
        self.assertEqual(offer(request), 'acknowledged')
        self.assertEqual(offer(dict(request, checked_base=oid(5))), 'conflict')
        self.assertEqual(offer(dict(request, pr=20, queue_row=self.queue_row.replace('50\t', '51\t', 1))), 'closed')
        row_id = self.stored('pr', '19')['id']
        self.assertEqual(sql(f'SELECT merger_handoff.return_to_review(ARRAY[{row_id}]::bigint[]);'), 't')
        self.assertEqual(offer(request), 'retry')
        self.assertEqual(self.cli('wait', 'pr', '19', self.head, '0'), 'returned retry')
        # The sole publisher: one admission call lasts until its own end (at most admit_window_seconds).
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')
        self.assertEqual(sql("SELECT admit_until > now() + interval '9 minutes' FROM merger_handoff.publisher;"), 't')
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '2 hours', true);"), 't')
        self.assertEqual(sql("SELECT admit_until <= now() + interval '15 minutes' FROM merger_handoff.publisher;"),
                         't')
        # The dedicated writer's 028 call keeps 028's 75 s window.
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '2 hours');"), 't')
        self.assertEqual(sql("SELECT admit_until <= now() + interval '75 seconds' FROM merger_handoff.publisher;"),
                         't')

    def test_switch_off_keeps_028_limits(self):
        # Applied with the switch off (no sole publisher admission yet), or switched off again (admission(NULL), the
        # dedicated writer's admission): 028's limits whatever publisher_limits holds.
        sql('UPDATE merger_handoff.publisher_limits SET pending = 1, credit_stop = 1;')
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes');"), 't')
        request = self.request()
        sibling = lambda n: dict(request, pr=n, queue_row=self.queue_row.replace('50\t', f'{n + 40}\t', 1),
                                 path=f'proofs/p{n}.lean')
        self.assertEqual(offer(request, 128), 'acknowledged')
        self.assertEqual(offer(sibling(20), 128), 'acknowledged')  # pending 1 does not apply
        with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
            offer(sibling(21), 513)  # 028's 512 cap
        self.open_admission()
        self.assertEqual(offer(sibling(21)), 'full')  # in use: pending 1
        self.close_admission()
        self.open_admission()
        sql("SELECT merger_handoff.admission(now() + interval '10 minutes');")
        self.assertEqual(offer(sibling(21), 128), 'acknowledged')
        # A 028-era row (no createdAt) and a lane row never share a path while undecided.
        sql('UPDATE merger_handoff.publisher_limits SET pending = 20000, credit_stop = 5000;')
        sql('UPDATE merger_handoff.review SET filing_known = false WHERE pr = 19;')
        self.open_admission()
        site = lane_request('site', 'c1', oid(0x41), '2026-12-13T10:00:00Z',
                            dict(files=[dict(path=self.path, blob=oid(0x42), mode='new')], checked_base=self.base))
        self.assertEqual(offer(site), 'closed')
        self.assertEqual(offer(dict(site, files=[dict(path='proofs/elsewhere.lean', blob=oid(0x42), mode='new')])),
                         'acknowledged')
        # ... nor does a PR offer without a filing time join a path with a known one.
        late = dict(sibling(22), path='proofs/elsewhere.lean')
        self.assertEqual(offer(late), 'closed')
        self.assertEqual(offer(dict(late, filing_at=filing_time('2026-12-13T11:00:00Z'))), 'acknowledged')

    def test_a_pr_row_of_unknown_filing_time_is_never_ordered_by_time(self):
        # Round 3: review_state(pr, head, path) compared a lane row's real filing time with the PR row's own, which for a
        # 028-era row (filing_known false) is to_timestamp(pr), 1970: every lane row looked younger, so the PR passed it.
        self.open_admission()
        self.assertEqual(offer(self.request()), 'acknowledged')  # no filing time: filing_known false
        self.assertEqual(sql("SELECT filing_known FROM merger_handoff.review WHERE pr = 19;"), 'f')
        row = self.stored('pr', '19')
        self.assertEqual(sql(f"SELECT merger_handoff.return_to_review(ARRAY[{row['id']}]::bigint[]);"), 't')
        site = lane_request('site', 'c1', oid(0x41), '2026-12-13T10:00:00Z',
                            dict(files=[dict(path=self.path, blob=oid(0x42), mode='new')], checked_base=self.base))
        self.assertEqual(offer(site), 'acknowledged')  # The PR row is decided (retry): the path is free to offer on.
        self.assertEqual(review_state(19, self.head, self.path), 'blocked')
        # A row with a known filing time is still compared by time.
        sql("UPDATE merger_handoff.review SET filing_known = true, filing_at = '2026-12-13T09:00:00Z' WHERE pr = 19;")
        self.assertEqual(review_state(19, self.head, self.path), 'ordinary')

    def test_shadow_rows_are_never_staged(self):
        self.close_admission()
        request = self.request()
        self.assertEqual(offer(request, shadow=True), 'shadow')
        self.assertEqual(offer(dict(request, checked_base=oid(6)), shadow=True), 'shadow')
        row = self.stored('pr', '19')
        self.assertEqual((row['disposition'], row['checked_base']), ('shadow', oid(6)))
        self.assertEqual(waiting(), [])
        self.assertEqual(self.pending_ids(), [])
        self.assertEqual(review_state(19, self.head, self.path), 'ordinary')
        self.assertEqual(review_state(20, oid(0x20), self.path), 'ordinary')
        self.assertEqual(self.stage((row['id'], self.head, oid(0x70))), 'f')
        self.assertEqual(sql('SELECT merger_handoff.cooled_down() AND NOT EXISTS (SELECT FROM merger_handoff.waiting());'),
                         't')
        self.assertEqual(self.cli('wait', 'pr', '19', self.head, '0'), 'returned shadow')
        # The CLI form a slot runs.
        args = [str(self.work), str(self.row_path), '19', self.head, self.path, 'new', str(self.lint)]
        self.assertEqual(self.cli('offer', *args, '--shadow', '--filing-at=2026-12-13T10:00:00Z'), 'shadow')
        self.assertEqual(self.stored('pr', '19')['filing_at'][:19], '2026-12-13T10:00:00')
        # A real offer of the same head turns the shadow row into a pending one, under admission.
        self.assertEqual(offer(request, 128), 'closed')
        self.open_admission()
        self.assertEqual(offer(request, 128), 'acknowledged')
        self.assertEqual(self.stored('pr', '19')['id'], row['id'])
        self.assertIsNone(self.stored('pr', '19')['disposition'])
        # A shadow offer never changes a real row.
        self.assertEqual(offer(request, shadow=True), 'acknowledged')
        self.assertIsNone(self.stored('pr', '19')['disposition'])
        self.assertEqual(self.cli('offer', *args, '--shadow', '--filing-at=2026-12-13T10:00:00Z'), 'conflict')
        # Shadow rows do not count against the pending limit; prune removes old ones.
        sql('UPDATE merger_handoff.publisher_limits SET pending = 1;')
        site = lane_request('site', 'c1', oid(0x41), '2026-12-13T10:00:00Z',
                            dict(files=[dict(path='proofs/s.lean', blob=oid(0x42), mode='new')], checked_base=self.base))
        self.assertEqual(offer(site, shadow=True), 'shadow')
        self.assertEqual(offer(site), 'full')
        self.assertEqual(sql("SELECT merger_handoff.prune_shadow(interval '0 seconds');"), '1')

    def test_limits_come_from_publisher_limits(self):
        self.open_admission()
        sql('UPDATE merger_handoff.publisher_limits SET pending = 2, stage_members = 1, credit_stop = 1, '
            'credit_claim_batch = 1, cooldown_seconds = 0;')
        request = self.request()
        sibling = lambda n: dict(request, pr=n, queue_row=self.queue_row.replace('50\t', f'{n + 40}\t', 1),
                                 path=f'proofs/p{n}.lean')
        self.assertEqual(offer(request), 'acknowledged')
        self.assertEqual(offer(sibling(20)), 'acknowledged')
        self.assertEqual(offer(sibling(21)), 'full')
        with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
            offer(sibling(21), 3)  # A caller's limit can only tighten the table's.
        first, second = map(int, sql('SELECT id FROM merger_handoff.review ORDER BY id;').split())
        self.assertEqual(self.pending_ids(50), [first])  # stage_members caps the selection
        self.assertEqual(self.stage((first, self.head, oid(0x71)), (second, self.head, oid(0x72))), 'f')
        self.assertEqual(self.stage((first, self.head, oid(0x71))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x71)}', '{oid(0xb)}');"), 't')
        sql('UPDATE merger_handoff.publisher_limits SET pending = 20000;')
        self.assertEqual(offer(sibling(21)), 'full')  # one unacknowledged credit reaches credit_stop
        sql('UPDATE merger_handoff.publisher_limits SET credit_stop = 5000;')
        self.assertEqual(offer(sibling(21)), 'acknowledged')
        self.assertEqual(self.stage((second, self.head, oid(0x73))), 't')  # no cool-down when it is 0
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x73)}', '{oid(0xb)}');"), 't')
        self.assertEqual(sql(f"SELECT count(*) FROM merger_handoff.claim_credit('{uuid4()}', 32);"), '1')

    def stage_gap(self, *members, gap=0):
        plan = dict(main_before=oid(0xa), main_after=members[-1][2], journal_before=None, journal_after=oid(0xb),
                    owner_before=oid(0xc), owner_after=oid(0xd),
                    members=[dict(id=i, head=h, merge=m) for i, h, m in members])
        return sql(f"SELECT merger_handoff.stage('{json.dumps(plan)}'::jsonb, {gap});")

    def test_pr_row_given_back_is_offered_again_under_the_sole_publisher(self):
        # Round 2: under use a PR row the publisher gave back to review (return_to_review) is re-offered by the
        # re-review; the offer replaces it (pending again), or the slot would exit 75 on 'retry' for ever.
        self.open_admission()
        request = dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))
        self.assertEqual(offer(request), 'acknowledged')
        row_id = self.stored('pr', '19')['id']
        self.assertEqual(sql(f'SELECT merger_handoff.return_to_review(ARRAY[{row_id}]::bigint[]);'), 't')
        self.assertIsNotNone(self.stored('pr', '19')['decided_at'])
        self.assertEqual(offer(request), 'acknowledged')
        row = self.stored('pr', '19')
        self.assertEqual((row['id'], row['disposition'], row['decided_at']), (row_id, None, None))
        self.assertEqual(self.pending_ids(), [row_id])
        # With the switch off (028's semantics) a retry row stays retry.
        self.assertEqual(sql(f'SELECT merger_handoff.return_to_review(ARRAY[{row_id}]::bigint[]);'), 't')
        sql("SELECT merger_handoff.admission(now() + interval '10 minutes');")
        self.assertEqual(offer(request, 128), 'retry')

    def test_a_sole_publisher_attempt_keeps_its_310_s_fence_after_the_switch_goes_off(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')
        row_id = self.stored('pr', '19')['id']
        self.assertEqual(self.stage_gap((row_id, self.head, oid(0x70))), 't')
        self.close_admission()  # the switch goes off: in_use is cleared, the staged push may still land
        release = f"SELECT merger_handoff.release_fenced('{oid(0xe)}', NULL);"
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '100 seconds';")
        self.assertEqual(sql(release), 'f')
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '311 seconds';")
        self.assertEqual(sql(release), 't')
        # The dedicated writer's attempt (028's stage) keeps 028's 90 s.
        sql("UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL;")
        self.assertEqual(self.stage((row_id, self.head, oid(0x71))), 't')
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '100 seconds';")
        self.assertEqual(sql(release), 't')

    def test_stage_refuses_a_member_without_its_merge(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        ids = []
        for n in (1, 2):
            request = dict(files=[dict(path=f'proofs/s{n}.lean', blob=oid(0x80 + n), mode='new')],
                           checked_base=self.base)
            self.assertEqual(offer(lane_request('site', f'c{n}', oid(0x90 + n), '2026-12-13T10:00:00Z', request)),
                             'acknowledged')
            ids.append(self.stored('site', f'c{n}')['id'])
        plan = dict(main_before=oid(0xa), main_after=oid(0x99), journal_before=None, journal_after=oid(0xb),
                    owner_before=oid(0xc), owner_after=oid(0xd),
                    members=[dict(id=ids[0], head=oid(0x91)), dict(id=ids[1], head=oid(0x92), merge=oid(0x99))])
        for call in ('stage(%s::jsonb)', 'stage(%s::jsonb, 0)'):
            self.assertEqual(sql(f"SELECT merger_handoff.{call % repr(json.dumps(plan))};"), 'f')
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.attempt;'), '0')

    def test_lane_credit_is_settled_per_landed_file(self):
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        files = {'c1': ['proofs/a.lean', 'proofs/b.lean'], 'c2': ['proofs/c.lean']}
        ids = []
        for n, (claim, paths) in enumerate(files.items()):
            request = dict(files=[dict(path=p, blob=oid(0x80 + n), mode='new') for p in paths], checked_base=self.base)
            self.assertEqual(offer(lane_request('site', claim, oid(0x90 + n), '2026-12-13T10:00:00Z', request)),
                             'acknowledged')
            ids.append(self.stored('site', claim)['id'])
        merge = oid(0x99)
        self.assertEqual(self.stage_gap((ids[0], oid(0x90), merge), (ids[1], oid(0x91), merge)), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        self.assertIsNotNone(self.stored('site', 'c1')['decided_at'])
        unsettled = 'SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NULL;'
        # One file of c1 credited: c1 stays open (its other file is not credited yet).
        self.assertEqual(self.cli('settle-items', 'site', merge, 'proofs/a.lean'), 'partial')
        self.assertEqual(sql(unsettled), '2')
        self.assertEqual(self.cli('settle-items', 'site', merge, 'proofs/b.lean'), 'settled')
        self.assertEqual(sql(unsettled), '1')
        self.assertEqual(self.cli('settle-items', 'batch', merge, 'proofs/c.lean'), 'none')  # another lane's
        self.assertEqual(self.cli('settle-items', 'site', oid(0x98), 'proofs/c.lean'), 'none')  # another commit
        out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'settle-items', 'site',
                              '-'], input=f'{merge} proofs/c.lean\n', capture_output=True, text=True, check=True)
        self.assertEqual(out.stdout.strip(), f'{merge} settled')
        self.assertEqual(sql(unsettled), '0')
        self.assertEqual(self.cli('settle-items', 'site', merge, 'proofs/a.lean'), 'settled')  # again: no change
        # Round 8: a [site] settle is not final at the site (D1) until the lane says so (finalize-items, after the site
        # took the receipts' credit states); the rollback requires both.
        final = "SELECT count(*) FROM merger_handoff.credit WHERE cardinality(final_paths) > 0;"
        self.assertEqual(sql(final), '0')
        self.assertEqual(self.cli('finalize-items', 'site', merge, 'proofs/a.lean'), 'partial')
        out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'finalize-items', 'site',
                              '-'], input=f'{merge} proofs/b.lean\n{merge} proofs/c.lean\n', capture_output=True, text=True,
                             check=True)
        self.assertEqual(out.stdout.strip(), f'{merge} final')
        self.assertEqual(self.cli('finalize-items', 'batch', merge, 'proofs/c.lean'), 'none')  # another lane's
        # An unsettled lane credit older than 72 h (its runner lost with its outbox) no longer stops admission.
        sql("UPDATE merger_handoff.credit SET acknowledged_at = NULL, created_at = now() - interval '73 hours';")
        sql('UPDATE merger_handoff.publisher_limits SET credit_stop = 1;')
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')

    def test_the_store_names_the_publishers_landings_staged_and_confirmed(self):
        # Round 6: the durable record that a commit on main is the sole publisher's [batch]/[site] landing is the store
        # (publisher_landings), not a GitHub read. A landing pushed while its confirm() was lost (the attempt still
        # staged) is the publisher's too, and its settle answers none (no credit yet: the lane keeps it owed), until
        # confirm() runs; then settled. A lane's own commit, a PR-lane merge, any other commit: not named.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        ids = []
        for n, lane in enumerate(('batch', 'site')):
            key = '61' if lane == 'batch' else 'c61'
            request = dict(files=[dict(path=f'proofs/l{n}.lean', blob=oid(0x80 + n), mode='new')],
                           checked_base=self.base, **({'parents': [oid(0x90)]} if lane == 'batch' else {}))
            self.assertEqual(offer(lane_request(lane, key, oid(0x90 + n), '2026-12-13T10:00:00Z', request)),
                             'acknowledged')
            ids.append(self.stored(lane, key)['id'])
        self.assertEqual(offer(dict(self.request(), filing_at=filing_time('2026-12-13T10:00:00Z'))), 'acknowledged')
        pr_id = self.stored('pr', '19')['id']
        batch_merge, site_merge, pr_merge, other = oid(0x97), oid(0x98), oid(0x96), oid(0x95)

        def landings(*commits):
            out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                                 input=''.join(c + '\n' for c in commits), capture_output=True, text=True, check=True)
            return out.stdout.strip().splitlines()

        self.assertEqual(landings(batch_merge, site_merge, other), ['store 035'])
        self.assertEqual(self.stage_gap((pr_id, self.head, pr_merge), (ids[0], oid(0x90), batch_merge),
                                        (ids[1], oid(0x91), site_merge)), 't')
        # (pushed, confirm() lost: staged)
        self.assertEqual(landings(batch_merge, site_merge, pr_merge, other),
                         ['store 035', f'{batch_merge} staged', f'{site_merge} staged'])
        self.assertEqual(self.cli('settle-items', 'site', site_merge, 'proofs/l1.lean'), 'none')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{site_merge}', '{oid(0xb)}');"), 't')
        self.assertEqual(landings(other, site_merge, batch_merge, pr_merge),
                         ['store 035', f'{batch_merge} confirmed', f'{site_merge} confirmed'])
        self.assertEqual(self.cli('settle-items', 'site', site_merge, 'proofs/l1.lean'), 'settled')
        self.assertEqual(self.cli('settle-items', 'batch', batch_merge, 'proofs/l0.lean'), 'settled')
        self.assertEqual(landings(), ['store 035'])
        # (the CLI refuses anything but commit ids, before asking the store)
        bad = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                             input="x'; drop table merger_handoff.review; --\n", capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0)

    def test_publisher_landings_names_the_schema_explicitly(self):
        # Round 7: which schema answers is read explicitly (035's schema_version row, revision >= 7, and
        # publisher_landings()), never inferred from the function alone: a store with 035's tables but without the
        # function, the row or that revision is an earlier 035 ("store unknown"; the lanes keep such a landing's credit
        # owed), never "store 028" (a9a927c answered 028 for an earlier 035 that lacked the function).
        def first():
            out = subprocess.run([sys.executable, '-I', str(ROOT / 'tools/writer_admission.py'), 'publisher-landings'],
                                 input=oid(0x97) + '\n', capture_output=True, text=True, check=True)
            return out.stdout.split('\n')[0]

        self.assertEqual(first(), 'store 035')
        sql('ALTER FUNCTION merger_handoff.publisher_landings(text[]) RENAME TO publisher_landings_hidden;')
        try:
            self.assertEqual(first(), 'store unknown')
        finally:
            sql('ALTER FUNCTION merger_handoff.publisher_landings_hidden(text[]) RENAME TO publisher_landings;')
        try:
            sql("UPDATE merger_handoff.schema_version SET revision = 6 WHERE migration = '035';")
            self.assertEqual(first(), 'store unknown')
            sql("DELETE FROM merger_handoff.schema_version;")
            self.assertEqual(first(), 'store unknown')
            sql('ALTER TABLE merger_handoff.schema_version RENAME TO schema_version_hidden;')
            try:
                self.assertEqual(first(), 'store unknown')
            finally:
                sql('ALTER TABLE merger_handoff.schema_version_hidden RENAME TO schema_version;')
        finally:
            sql("INSERT INTO merger_handoff.schema_version VALUES ('035', 10) "
                "ON CONFLICT (migration) DO UPDATE SET revision = 10;")
        self.assertEqual(first(), 'store 035')

    def frontier_ids(self, function='frontier'):
        return [int(n) for n in sql(f'SELECT id FROM merger_handoff.{function}(50);').split()]

    def site_row(self, key, files, head, blobs=None):
        # files: (path, filing time) of one [site] row; the row's own filing time is its earliest receipt's. blobs: each
        # path's blob (a receipt offered again carries its own), else one per position.
        at = min(t for _, t in files)
        request = dict(files=[dict(path=p, blob=(blobs or {}).get(p, oid(0x400 + n)), mode='new', filing_at=t)
                              for n, (p, t) in enumerate(files)],
                       checked_base=self.base)
        self.assertEqual(offer(lane_request('site', key, head, at, request)), 'acknowledged')
        return int(sql(f"SELECT id FROM merger_handoff.review WHERE lane = 'site' AND ref_key = '{key}' AND head = '{head}';"))

    def crossed(self):
        return dict((int(i), p) for i, p in (line.split('|') for line in sql(
            'SELECT id, path FROM merger_handoff.crossed() ORDER BY id;').splitlines()))

    def give_back(self, item, path):
        self.assertEqual(sql(f"SELECT merger_handoff.return_lane(ARRAY[{item}]::bigint[], 'crossed {path}');"), 't')

    def test_crossed_filing_orders_are_resolved_per_file(self):
        # Round 8: a [site] row A {x 10:00, y 10:30} and B {x 10:10, y 10:20}: their per-file filing orders cross. Round 7
        # published the head row A whole (A.y landed before B's earlier y). Now a row lands only the files it is first
        # on: neither row is eligible, crossed() names the file each must give back (A's y, B's x), the lanes offer the
        # rest (A {x}, B {y}), both land in one turn, and the given-back files come after, each in its path's order.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y = 'proofs/x.lean', 'proofs/y.lean'
        a = self.site_row('ca', [(x, '2026-12-13T10:00:00Z'), (y, '2026-12-13T10:30:00Z')], oid(0x501))
        b = self.site_row('cb', [(x, '2026-12-13T10:10:00Z'), (y, '2026-12-13T10:20:00Z')], oid(0x502))
        for function in ('frontier', 'frontier_by_lane', 'pending'):
            self.assertEqual(self.frontier_ids(function), [], function)
        self.assertEqual(self.stage_gap((a, oid(0x501), oid(0x511))), 'f')   # (never the head's whole set)
        self.assertEqual(self.stage_gap((b, oid(0x502), oid(0x512))), 'f')
        self.assertEqual(self.crossed(), {a: y, b: x})
        self.give_back(a, y)
        self.give_back(b, x)
        self.assertEqual(self.cli('wait', 'site', 'ca', oid(0x501), '1'), f'returned crossed {y}')
        # (the lanes offer the rest at once; the given-back receipts later, with their own filing times)
        a2 = self.site_row('ca', [(x, '2026-12-13T10:00:00Z')], oid(0x521))
        b2 = self.site_row('cb', [(y, '2026-12-13T10:20:00Z')], oid(0x522))
        self.assertEqual((self.frontier_ids(), self.crossed()), ([a2, b2], {}))
        a3 = self.site_row('ca3', [(y, '2026-12-13T10:30:00Z')], oid(0x523))
        b3 = self.site_row('cb3', [(x, '2026-12-13T10:10:00Z')], oid(0x524))
        self.assertEqual(self.frontier_ids(), [a2, b2])   # (each behind the earlier filing on its path: held)
        self.assertEqual(self.crossed(), {})
        self.assertEqual(self.stage_gap((a2, oid(0x521), oid(0x530)), (b2, oid(0x522), oid(0x530))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x530)}', '{oid(0xb)}');"), 't')
        self.assertEqual(self.frontier_ids(), [b3, a3])

    def test_a_cycle_of_three_rows_and_rows_beside_it_all_progress(self):
        # Round 8: a longer cycle (A before B on x, B before C on y, C before A on z: no pair crosses) beside an unrelated
        # row E: E lands; each row of the cycle gives back the one file it is not first on (whose first row is not free
        # either), and the rest land together. A row waiting only behind a row that is free to land is held (R behind S
        # on y): the per-path order, never a split.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y, z, w = 'proofs/x.lean', 'proofs/y.lean', 'proofs/z.lean', 'proofs/w.lean'
        a = self.site_row('ca', [(x, '2026-12-13T10:00:00Z'), (z, '2026-12-13T10:50:00Z')], oid(0x601))
        b = self.site_row('cb', [(x, '2026-12-13T10:10:00Z'), (y, '2026-12-13T10:20:00Z')], oid(0x602))
        c = self.site_row('cc', [(y, '2026-12-13T10:30:00Z'), (z, '2026-12-13T10:40:00Z')], oid(0x603))
        e = self.site_row('ce', [(w, '2026-12-13T11:00:00Z')], oid(0x604))
        self.assertEqual(self.frontier_ids(), [e])
        self.assertEqual(self.crossed(), {a: z, b: x, c: y})
        for item, path in self.crossed().items():
            self.give_back(item, path)
        a2 = self.site_row('ca', [(x, '2026-12-13T10:00:00Z')], oid(0x611))
        b2 = self.site_row('cb', [(y, '2026-12-13T10:20:00Z')], oid(0x612))
        c2 = self.site_row('cc', [(z, '2026-12-13T10:40:00Z')], oid(0x613))
        self.assertEqual((self.frontier_ids(), self.crossed()), ([a2, b2, c2, e], {}))
        self.reset()
        self.open_admission()
        # R holds x (10:00) and y (10:40); S holds only y, filed at 10:20: S goes first on y, R is held (no cycle).
        r = self.site_row('cr', [(x, '2026-12-13T10:00:00Z'), (y, '2026-12-13T10:40:00Z')], oid(0x701))
        s = self.site_row('cs', [(y, '2026-12-13T10:20:00Z')], oid(0x702))
        self.assertEqual((self.frontier_ids(), self.crossed()), ([s], {}))
        self.assertEqual(self.stage_gap((r, oid(0x701), oid(0x711))), 'f')
        self.assertEqual(self.stage_gap((s, oid(0x702), oid(0x712))), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{oid(0x712)}', '{oid(0xb)}');"), 't')
        self.assertEqual(self.frontier_ids(), [r])

    def test_a_crossed_pair_is_split_whatever_backlog_is_ahead_of_it(self):
        # Round 8 (Neon): round 7 broke a cycle only at the global head row, so a crossed pair starved while any earlier
        # undecided row waited (a backlog of PR rows during a drain, or an earlier row free to land), and the site lane
        # saw none of its rows in frontier_by_lane. Now the pair is split at once, beside 40 earlier PR rows, and its
        # rows are in the site lane's own share of frontier_by_lane(1).
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        request = self.request()
        backlog = []
        for n in range(40):
            row = dict(request, pr=100 + n, queue_row=self.queue_row.replace('50\t', f'{100 + n}\t', 1),
                       path=f'proofs/backlog{n}.lean', filing_at=filing_time(f'2026-12-13T09:{n:02d}:00Z'))
            self.assertEqual(offer(row), 'acknowledged')
            backlog.append(self.stored('pr', str(100 + n))['id'])
        x, y = 'proofs/x.lean', 'proofs/y.lean'
        a = self.site_row('ca', [(x, '2026-12-13T10:00:00Z'), (y, '2026-12-13T10:30:00Z')], oid(0x801))
        b = self.site_row('cb', [(x, '2026-12-13T10:10:00Z'), (y, '2026-12-13T10:20:00Z')], oid(0x802))
        self.assertEqual(self.frontier_ids(), backlog)
        self.assertEqual(self.crossed(), {a: y, b: x})
        self.give_back(a, y)
        self.give_back(b, x)
        a2 = self.site_row('ca', [(x, '2026-12-13T10:00:00Z')], oid(0x811))
        b2 = self.site_row('cb', [(y, '2026-12-13T10:20:00Z')], oid(0x812))
        by_lane = [int(n) for n in sql('SELECT id FROM merger_handoff.frontier_by_lane(1);').split()]
        self.assertEqual(by_lane, [backlog[0], a2])
        self.assertEqual(self.stage_gap((a2, oid(0x811), oid(0x820)), (b2, oid(0x812), oid(0x820))), 't')

    def batch_row(self, key, paths, at, head, blobs=None):
        # One [batch] row: every file filed when the pull request was opened.
        request = dict(files=[dict(path=p, blob=(blobs or {}).get(p, oid(0x500 + n)), mode='new')
                              for n, p in enumerate(paths)], checked_base=self.base)
        self.assertEqual(offer(lane_request('batch', key, head, at, request)), 'acknowledged')
        return int(sql(f"SELECT id FROM merger_handoff.review WHERE lane = 'batch' AND ref_key = '{key}' "
                       f"AND head = '{head}';"))

    def held(self):
        return sorted((int(i), p, g == 't') for i, p, g in (line.split('|') for line in sql(
            'SELECT review_id, path, given_back FROM merger_handoff.review_file WHERE held;').splitlines()))

    def test_a_split_row_holds_every_file_until_its_own_filing_is_offered_again(self):
        # Round 10 (Codex P2): round 9's hold ended after 900 s and the split row was returned whole: S's lane restarting
        # (or its landing budget ending) let C {x 10:40} land x before S's earlier x came back. Now a hold never ends by
        # time: past split_until the row is only marked split-expired (its lane's sweep, or a later claim, offers its
        # receipts again) and every file of it, the given-back one too, keeps its place until that same filing is offered
        # again (the same claim, or the same receipt under another claim) or release_held().
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y = 'proofs/x.lean', 'proofs/y.lean'
        sx, sy, bx, by = oid(0x7a1), oid(0x7a2), oid(0x7b1), oid(0x7b2)
        s = self.site_row('cs', [(x, '2026-12-13T10:00:00Z'), (y, '2026-12-13T10:30:00Z')], oid(0x701),
                          blobs={x: sx, y: sy})
        b = self.site_row('cb', [(x, '2026-12-13T10:10:00Z'), (y, '2026-12-13T10:10:00Z')], oid(0x702),
                          blobs={x: bx, y: by})
        split = sql('SELECT id, path, paths FROM merger_handoff.split_crossed(600) ORDER BY id;').splitlines()
        self.assertEqual(split, [f'{s}|{y}|{{{x},{y}}}', f'{b}|{x}|{{{x},{y}}}'])
        self.assertEqual(self.held(), [(s, x, False), (s, y, True), (b, x, True), (b, y, False)])
        self.assertEqual(self.cli('wait', 'site', 'cs', oid(0x701), '1'), f'returned crossed {y}')
        c = self.site_row('cc', [(x, '2026-12-13T10:40:00Z')], oid(0x703))
        d = self.site_row('cd', [(y, '2026-12-13T10:50:00Z')], oid(0x704))
        self.assertEqual((self.frontier_ids(), self.crossed()), ([], {}))
        # (the review states see every hold: S's x, B's given-back x, B's y, S's given-back y)
        for path, at, state in ((x, '2026-12-13T10:20:00Z', 'blocked'), (x, '2026-12-13T09:00:00Z', 'ordinary'),
                                (y, '2026-12-13T10:20:00Z', 'blocked')):
            self.assertEqual(sql(f"SELECT merger_handoff.review_state('batch', '99', '{oid(0x799)}', '{path}', "
                                 f"'{at}')"), state)
        # Both lanes stay silent past split_until: marked split-expired, still holding every file. C and D still wait.
        sql("UPDATE merger_handoff.review SET split_until = clock_timestamp() - interval '1 second' "
            f"WHERE id IN ({s}, {b});")
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.split_crossed(600);'), '0')
        self.assertEqual(self.cli('wait', 'site', 'cb', oid(0x702), '1'), 'returned split-expired')
        self.assertEqual(len(self.held()), 4)
        self.assertEqual((self.frontier_ids(), self.crossed()), ([], {}))
        # S's receipts come back under a later claim (its run ended; the site queued them again): same blobs, same
        # filing times. Its x takes over S's hold and lands; its y takes over too, and waits behind B's y (10:10).
        s2 = self.site_row('cs2', [(x, '2026-12-13T10:00:00Z')], oid(0x705), blobs={x: sx})
        self.assertEqual(self.frontier_ids(), [s2])
        merge = oid(0x7f0)
        self.assertEqual(self.stage_gap((s2, oid(0x705), merge)), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        # (C: B's given-back x, filed at 10:10, still holds its place ahead of it)
        self.assertEqual(self.frontier_ids(), [])
        b2 = self.site_row('cb2', [(x, '2026-12-13T10:10:00Z')], oid(0x706), blobs={x: bx})
        self.assertEqual(self.frontier_ids(), [b2])
        merge = oid(0x7f1)
        self.assertEqual(self.stage_gap((b2, oid(0x706), merge)), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        self.assertEqual(self.frontier_ids(), [c])
        # B's claim offers its y again (the same claim, a new head): it takes over B's y; the given-back x of B was
        # offered already. S's given-back y is still held, behind B's y.
        b3 = self.site_row('cb', [(y, '2026-12-13T10:10:00Z')], oid(0x707), blobs={y: by})
        self.assertEqual(self.frontier_ids(), [b3, c])
        self.assertEqual(self.held(), [(s, y, True)])
        # S's lane will never offer its y again (the receipt was withdrawn): release_held gives the place up, D is free
        # once B's y has landed.
        self.assertEqual(self.cli('release-held', 'site', 'cs'), '1')
        self.assertEqual(self.held(), [])
        self.assertEqual(sql(f'SELECT split_until IS NULL FROM merger_handoff.review WHERE id = {s};'), 't')
        merge = oid(0x7f2)
        self.assertEqual(self.stage_gap((b3, oid(0x707), merge)), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        self.assertEqual(self.frontier_ids(), [c, d])
        # A hold outside 1..3600 s is refused.
        with self.assertRaises(subprocess.CalledProcessError):
            sql('SELECT * FROM merger_handoff.split_crossed(0);')

    def test_a_re_offer_keeps_its_same_second_tie_break(self):
        # Round 10 (Codex P2): equal filing times were ordered by review id and a re-offer gets a new id, so S (id 1)
        # split and offered again (id 4) lost its tie to C (id 3), filed in the same second (whole-second producers).
        # Each file keeps the seq of its first offer: the same claim, or the same receipt under a later claim.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        x, y = 'proofs/x.lean', 'proofs/y.lean'
        s = self.site_row('cs', [(x, '2026-12-13T10:00:00Z'), (y, '2026-12-13T10:30:00Z')], oid(0x711),
                          blobs={x: oid(0x7c1), y: oid(0x7c2)})
        b = self.site_row('cb', [(x, '2026-12-13T10:10:00Z'), (y, '2026-12-13T10:20:00Z')], oid(0x712),
                          blobs={x: oid(0x7c3), y: oid(0x7c4)})
        c = self.site_row('cc', [(x, '2026-12-13T10:00:00Z')], oid(0x713))   # (the same second as S's x)
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.split_crossed(600);'), '2')
        s2 = self.site_row('cs', [(x, '2026-12-13T10:00:00Z')], oid(0x714), blobs={x: oid(0x7c1)})
        self.assertGreater(s2, c)
        self.assertEqual(sql(f"SELECT seq FROM merger_handoff.review_file WHERE review_id = {s2};"), str(s))
        self.assertEqual(self.frontier_ids(), [s2])
        merge = oid(0x7f3)
        self.assertEqual(self.stage_gap((s2, oid(0x714), merge)), 't')
        self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        # B's given-back x (10:10) comes under a later claim: it keeps its place behind C (10:00).
        b2 = self.site_row('cb2', [(x, '2026-12-13T10:10:00Z')], oid(0x715), blobs={x: oid(0x7c3)})
        self.assertEqual(self.frontier_ids(), [c])
        self.assertEqual(sql(f"SELECT seq FROM merger_handoff.review_file WHERE review_id = {b2};"), str(b))
        # A [batch] pull request offered again under a new head keeps its place on every path too.
        self.reset()
        self.open_admission()
        early = self.batch_row('5', [x], '2026-12-13T10:00:00Z', oid(0x721))
        late = self.batch_row('6', [x], '2026-12-13T10:00:00Z', oid(0x722))
        self.assertEqual(self.frontier_ids(), [early])
        sql(f"SELECT merger_handoff.return_lane(ARRAY[{early}]::bigint[], 'lint');")
        again = self.batch_row('5', [x, y], '2026-12-13T10:00:00Z', oid(0x723))
        self.assertGreater(again, late)
        self.assertEqual(self.frontier_ids(), [again])

    def test_a_row_waiting_behind_others_is_never_crossed(self):
        # Round 10 (Codex P2): crossed() returned a file of any row first on one path and behind a non-ok row on another,
        # with no cycle: P {w 09:00}, B {w 10:00, x 10:00}, A {x 10:10, y 10:10}: A.x was returned before B was even
        # evaluated (B waits only for P), and tools/batch_pr.sh rejected that valid file. Now a row returns a file only on
        # a real cycle; here every row lands in turn, whole.
        sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
        self.open_admission()
        w, x, y = 'proofs/w.lean', 'proofs/x.lean', 'proofs/y.lean'
        p = self.site_row('cp', [(w, '2026-12-13T09:00:00Z')], oid(0x731))
        b = self.batch_row('7', [w, x], '2026-12-13T10:00:00Z', oid(0x732))
        a = self.batch_row('8', [x, y], '2026-12-13T10:10:00Z', oid(0x733))
        for item, head in ((p, oid(0x731)), (b, oid(0x732)), (a, oid(0x733))):
            self.assertEqual((self.frontier_ids(), self.crossed()), ([item], {}))
            self.assertEqual(sql('SELECT count(*) FROM merger_handoff.split_crossed(600);'), '0')
            merge = oid(0x7e0 + item)
            self.assertEqual(self.stage_gap((item, head, merge)), 't')
            self.assertEqual(sql(f"SELECT merger_handoff.confirm('{merge}', '{oid(0xb)}');"), 't')
        # Behind a held first (a split row being offered again) a row is held too, never crossed.
        self.reset()
        self.open_admission()
        self.site_row('cs', [(x, '2026-12-13T10:00:00Z'), (y, '2026-12-13T10:30:00Z')], oid(0x741))
        self.site_row('ct', [(x, '2026-12-13T10:10:00Z'), (y, '2026-12-13T10:20:00Z')], oid(0x742))
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.split_crossed(600);'), '2')
        # (R waits behind Q on w and behind the held x, Q behind the held y: waits, no cycle)
        self.site_row('cr', [(x, '2026-12-13T10:40:00Z'), (w, '2026-12-13T10:40:00Z')], oid(0x743))
        self.site_row('cq', [(w, '2026-12-13T10:30:00Z'), (y, '2026-12-13T10:50:00Z')], oid(0x744))
        self.assertEqual((self.frontier_ids(), self.crossed()), ([], {}))
        # (a real cycle of [site] and [batch] rows: only the [site] row gives a file back)
        self.reset()
        self.open_admission()
        g = self.site_row('cg', [(x, '2026-12-13T10:00:00Z'), (y, '2026-12-13T10:30:00Z')], oid(0x751))
        self.batch_row('9', [x, y], '2026-12-13T10:10:00Z', oid(0x752))
        self.assertEqual(self.crossed(), {g: y})

    def test_per_file_resolution_always_progresses_and_keeps_each_paths_order(self):
        # Rounds 8-10: progress, exact per-path filing order, no lost file and no first-solve theft over random [site]
        # and [batch] rows on a few paths, filed in whole minutes from a narrow range (many ties), with crossed pairs,
        # longer cycles and rows merely waiting behind others. Each turn, as the publisher: split_crossed() splits every
        # row on a cycle (only [site] rows ever), nothing on a split row's paths is selected in that turn, and every other
        # eligible row lands. The lanes answer LATE or never: a split row's rest comes again under its own claim 0-2 turns
        # later, or after its split_until has passed (3-8 turns), or never under that claim: its receipts then come back
        # under a later claim 6-12 turns later (a runner restart, the landing budget's end). The given-back receipt
        # comes back under a later claim 0-8 turns later. Rarely a claim is withdrawn whole (release_held) and its
        # receipts are dropped. Every receipt that is not withdrawn must land exactly once, and each path's landings must
        # be exactly its filings in (time, first offer) order: no later filing ever passes a held one, by time or by a
        # re-offer's new id. 1100477 failed it on the tie-break and on the expiry.
        import random
        generator = random.Random(10)
        paths = [f'proofs/p{n}.lean' for n in range(5)]
        hold = 3
        merges = [0]

        def at(minute):
            return f'2026-12-13T10:{minute:02d}:00Z'

        for trial in range(20):
            self.reset()
            sql('UPDATE merger_handoff.publisher_limits SET cooldown_seconds = 0;')
            self.open_admission()
            serial = [0]
            rank = {}       # receipt (path, minute, blob) -> (minute, first offer order): its place on its path
            files_of = {}   # row id -> its receipts
            keys = {}       # row id -> (lane, key)

            def offer_row(lane, key, receipts, files_of=files_of, keys=keys, trial=trial, serial=serial):
                serial[0] += 1
                head = oid(0x100000 * (trial + 1) + serial[0])
                blobs = {p: b for p, _, b in receipts}
                if lane == 'site':
                    item = self.site_row(key, [(p, at(m)) for p, m, _ in receipts], head, blobs=blobs)
                else:
                    item = self.batch_row(key, [p for p, _, _ in receipts], at(receipts[0][1]), head, blobs=blobs)
                files_of[item], keys[item] = list(receipts), (lane, key)
                return item

            for n in range(8):
                lane = 'batch' if generator.random() < 0.35 else 'site'
                chosen = generator.sample(paths, generator.randint(1, 3))
                minute = generator.randrange(12)
                receipts = [(p, minute if lane == 'batch' else generator.randrange(12),
                             oid(0x200000 + trial * 100 + n * 10 + k)) for k, p in enumerate(chosen)]
                item = offer_row(lane, f'{n + 1}' if lane == 'batch' else f'c{trial}k{n}', receipts)
                for receipt in receipts:
                    rank[receipt] = (receipt[1], item)
            later = []            # [turn due, lane, key, receipts]
            notice = {}           # split row -> the turn its split_until passes
            withdrawn = set()
            landed = {p: [] for p in paths}
            for turn in range(300):
                for entry in sorted((e for e in later if e[0] <= turn), key=lambda e: e[2]):
                    later.remove(entry)
                    offer_row(*entry[1:])
                due = [i for i, t in notice.items() if t <= turn]
                if due:
                    sql("UPDATE merger_handoff.review SET split_until = clock_timestamp() - interval '1 second' "
                        f"WHERE id IN ({','.join(map(str, due))}) AND split_until IS NOT NULL;")
                    for i in due:
                        del notice[i]
                undecided = int(sql('SELECT count(*) FROM merger_handoff.review WHERE disposition IS NULL;'))
                holding = int(sql('SELECT count(*) FROM merger_handoff.path_order() WHERE NOT live;'))
                if not undecided and not later and not holding:
                    break
                split = dict((int(i), p) for i, p in (line.split('|') for line in sql(
                    f'SELECT id, path FROM merger_handoff.split_crossed({hold * 60});').splitlines()))
                split_paths = set()
                for item, path in split.items():
                    lane, key = keys[item]
                    self.assertEqual(lane, 'site', f'trial {trial} turn {turn}: a [batch] row was split')
                    receipts = files_of.pop(item)
                    split_paths.update(p for p, _, _ in receipts)
                    rest = [f for f in receipts if f[0] != path]
                    mine = [f for f in receipts if f[0] == path]
                    notice[item] = turn + hold
                    luck = generator.random()
                    if luck < 0.05:
                        # (the claim is withdrawn whole: its lane gives every place up; those receipts never land)
                        self.assertEqual(self.cli('release-held', 'site', key), str(len(receipts)))
                        withdrawn.update(receipts)
                        continue
                    if luck < 0.6:
                        later.append([turn + generator.randint(0, 2), 'site', key, rest])
                    elif luck < 0.85:
                        later.append([turn + generator.randint(hold, hold + 5), 'site', key, rest])
                    else:
                        later.append([turn + generator.randint(6, 12), 'site', f'{key}l{turn}', rest])
                    later.append([turn + generator.randint(0, 8), 'site', f'{key}g{turn}', mine])
                eligible = [i for i in self.frontier_ids() if not split_paths & {p for p, _, _ in files_of[i]}]
                self.assertTrue(split or eligible or later, f'trial {trial} turn {turn}: rows wait and nothing moves')
                if not eligible:
                    continue
                site = [i for i in eligible if keys[i][0] == 'site']
                batch = [i for i in eligible if keys[i][0] == 'batch']
                members = []
                if site:
                    merges[0] += 1
                    members += [(i, oid(0x300000 + merges[0])) for i in site]
                for i in batch:
                    merges[0] += 1
                    members.append((i, oid(0x300000 + merges[0])))
                self.assertEqual(self.stage_gap(*[(i, sql(f'SELECT head FROM merger_handoff.review WHERE id = {i};'),
                                                   m) for i, m in members]), 't')
                self.assertEqual(sql(f"SELECT merger_handoff.confirm('{members[-1][1]}', '{oid(0xb)}');"), 't')
                for item in eligible:
                    for receipt in files_of.pop(item):
                        path = receipt[0]
                        # (no first-solve theft: every earlier filing of this path, not withdrawn, has landed already)
                        earlier = sorted(rank[r] for r in rank if r[0] == path and r not in withdrawn
                                         and rank[r] < rank[receipt] and r not in landed[path])
                        self.assertEqual(earlier, [], f'trial {trial} turn {turn}: {receipt} lands ahead of {earlier}')
                        self.assertNotIn(receipt, landed[path], f'trial {trial}: {receipt} landed twice')
                        landed[path].append(receipt)
            else:
                self.fail(f'trial {trial}: not done in 300 turns')
            for path in paths:
                expected = sorted((r for r in rank if r[0] == path and r not in withdrawn), key=rank.get)
                self.assertEqual(landed[path], expected, f'trial {trial}: {path} lost a file or landed out of order')

    def test_a_return_reason_names_a_file_of_any_accepted_length(self):
        # Round 4: the store accepts any path the lanes may offer (no length cap: 028's path check), so a returned reason
        # naming one file has no cap either. 9702379 capped the stem at 200: return_lane raised for a 201-char stem, and
        # the row failed every turn.
        self.open_admission()
        long = 'proofs/' + 'a' * 250 + '.lean'
        request = dict(files=[dict(path=long, blob=oid(0x81), mode='new')], checked_base=self.base)
        self.assertEqual(offer(lane_request('site', 'c1', oid(0x90), '2026-12-13T10:00:00Z', request)), 'acknowledged')
        row = self.stored('site', 'c1')
        self.assertEqual(sql(f"SELECT merger_handoff.return_lane(ARRAY[{row['id']}]::bigint[], 'lint {long}');"), 't')
        self.assertEqual(self.cli('wait', 'site', 'c1', oid(0x90), '1'), f'returned lint {long}')

    def test_persistent_session_reuses_one_connection(self):
        with persistent():
            first = store('SELECT pg_backend_pid();')
            self.assertEqual(store('SET synchronous_commit = on;\nSELECT pg_backend_pid();'), first)
            self.assertEqual(store("SELECT 'a\nb';"), 'a\nb')
            with self.assertRaisesRegex(RuntimeError, 'could not be confirmed'):
                store('SELECT no_such_function();')
            self.assertNotEqual(store('SELECT pg_backend_pid();'), first)
        self.assertIsNone(writer_admission._session)


if __name__ == '__main__':
    unittest.main()
