"""Ensure durable settlement only releases credits with a site acknowledgement.

Phase C1b: with OMA_CREDIT_BATCH=1 the claimed rows go through the bulk credit path (credit.sh CREDIT_PREPARE, then
credit_batch's chunks of 30 with per-item answers) and are acknowledged in one statement per chunk. The DB cases
(OMA_TEST_HANDOFF_DB=1, an isolated Postgres with migration 028 or 035) run the real claim and acknowledgement."""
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
import credit_batch
import writer_credit as credit

HANDOFF_DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']


def sql(query):
    return subprocess.check_output(PSQL, input=query, text=True).strip()


def has_store():
    return HANDOFF_DB and sql("select to_regclass('merger_handoff.credit') is not null;") == 't'


def rows_of(numbers):
    return [dict(id=n, pr=1000 + n, head=f'{n:040x}', merge=f'{n + 5000:040x}') for n in numbers]


def answer_all(states):
    """A fake /api/verdict/batch: answers each chunk item by the PR's wanted state ('ok', 'refused', 'owed' or None
    for an item the server leaves out of its answer)."""
    sent = []

    def post(items):
        sent.append([item['pr'] for item in items])
        results = []
        for index, item in enumerate(items):
            state = states.get(item['pr'], 'ok')
            if state == 'ok':
                results.append({'index': index, 'status': 200, 'body': {'ok': True}})
            elif state == 'refused':
                results.append({'index': index, 'status': 409, 'body': {'error': 'unknown_problem'}})
            elif state == 'owed':
                results.append({'index': index, 'status': 503, 'body': {'error': 'db_busy'}})
        return {'results': results}
    return post, sent


def prepared(root, row, inputs):
    return {'pr': row['pr'], 'oidc': '', 'merged': True, 'files': []}


class DurableCreditTest(unittest.TestCase):
    def setUp(self):
        for name in ('OMA_CREDIT_BATCH', 'OMA_WRITER_CREDIT_CLAIM'):
            patcher = patch.dict(os.environ)
            patcher.start()
            self.addCleanup(patcher.stop)
            os.environ.pop(name, None)

    def test_match_and_retry_are_bounded(self):
        rows = [dict(id=n, pr=n, head='a' * 40, merge=f'{n:040x}') for n in range(1, 10)]
        matched = {b'9': ({}, [])}
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            with (patch.object(credit, 'claim', return_value=rows) as claim,
                  patch.object(credit, 'batch_inputs', return_value=matched) as batch,
                  patch.object(credit, 'settle', side_effect=lambda root, row, inputs: row['pr'] == 9) as settle,
                  patch.object(credit, 'store', return_value='t') as store):
                self.assertEqual(credit.process(root), (9, 1))
                self.assertEqual(sorted(call.args[1]['pr'] for call in settle.call_args_list), [1, 2, 3, 4, 9])
                self.assertEqual(batch.call_args.kwargs['exact'][b'9'], ('a' * 40, f'{9:040x}'))
                store.assert_called_once_with(f"SELECT merger_handoff.acknowledge_credit(9, {credit.literal(claim.call_args.args[0])}::uuid);")
                self.assertEqual(claim.call_args.args[1], 32)   # switch off: today's claim
                (root / 'budget_low').touch()
                self.assertEqual(credit.process(root), (0, 0))
                claim.assert_called_once()

    def test_claim_size(self):
        self.assertEqual(credit.claim_size(), 32)
        os.environ['OMA_CREDIT_BATCH'] = '1'
        self.assertEqual(credit.claim_size(), 400)
        for value, size in (('450', 450), ('9999', 500), ('1', 1), ('0', 400), ('-5', 400), ('x', 400), ('', 400)):
            os.environ['OMA_WRITER_CREDIT_CLAIM'] = value
            self.assertEqual(credit.claim_size(), size, value)
        os.environ['OMA_CREDIT_BATCH'] = '0'
        os.environ['OMA_WRITER_CREDIT_CLAIM'] = '64'
        self.assertEqual(credit.claim_size(), 64)
        with patch.object(credit, 'store', return_value='') as store:
            credit.claim('t', 400)
        self.assertIn('claim_credit(', store.call_args.args[0])
        self.assertTrue(store.call_args.args[0].endswith('::uuid, 400) c;'))

    def test_bulk_partial_failure_keeps_each_items_own_answer(self):
        # 70 rows: three chunks of 30/30/10. Row 3 cannot be prepared, row 5 is refused, row 40 stays owed and row 64 is
        # missing from its chunk's answer: none of them is acknowledged; every other row is, one statement per chunk.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 71))
        post, sent = answer_all({1005: 'refused', 1040: 'owed', 1064: None})
        acked = []

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            acked.append(query)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            return '\n'.join(ids)
        everything = {str(row['pr']).encode(): ({}, []) for row in rows}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=store), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: everything[n] for n in numbers}), \
                patch.object(credit, 'prepare', side_effect=lambda root, row, inputs: None if row['pr'] == 1003 else prepared(root, row, inputs)), \
                patch.object(credit_batch, 'post', side_effect=post), \
                patch.object(credit, 'settle', side_effect=AssertionError('no per-row credit.sh send under bulk')):
            self.assertEqual(credit.process(Path(temporary)), (70, 70 - 4))
        self.assertEqual([len(chunk) for chunk in sent], [30, 30, 9])
        self.assertEqual(len(acked), 3)
        settled = {int(i) for query in acked for i in query.split('ARRAY[')[1].split(']')[0].split(',')}
        self.assertEqual(settled, set(range(1, 71)) - {3, 5, 40, 64})
        self.assertTrue(all('acknowledge_credit(a.i, ' in query for query in acked))

    def test_bulk_transport_error_acknowledges_nothing_and_disabled_server_falls_back(self):
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        inputs = {str(row['pr']).encode(): ({}, []) for row in rows}

        def run(post, single):
            acked = []

            def store(query):
                if 'claim_credit' in query:
                    return '\n'.join(json.dumps(row) for row in rows)
                acked.append(query)
                return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
            with TemporaryDirectory() as temporary, patch.object(credit, 'store', side_effect=store), \
                    patch.object(credit, 'batch_inputs', return_value=inputs), \
                    patch.object(credit, 'prepare', side_effect=prepared), \
                    patch.object(credit_batch, 'post', side_effect=post), \
                    patch.object(credit_batch, 'post_single', side_effect=single):
                return credit.process(Path(temporary)), acked

        def broken(items):
            raise subprocess.CalledProcessError(28, 'curl')
        (claimed, settled), acked = run(broken, AssertionError)
        self.assertEqual((claimed, settled), (3, 0))
        self.assertEqual(acked, [])
        # batch_disabled (server switch off): the single endpoint per item, per-item answers kept
        singles = []

        def single(item):
            singles.append(item['pr'])
            return (200, {'ok': True}) if item['pr'] != 1002 else (503, {'error': 'db_busy'})
        (claimed, settled), acked = run(lambda items: {'error': 'batch_disabled'}, single)
        self.assertEqual((claimed, settled), (3, 2))
        self.assertEqual(singles, [1001, 1002, 1003])
        self.assertEqual(len(acked), 1)
        self.assertIn('ARRAY[1,3]', acked[0])

    def test_bulk_stops_sending_after_its_deadline(self):
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 91))
        post, sent = answer_all({})
        inputs = {str(row['pr']).encode(): ({}, []) for row in rows}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows) if 'claim_credit' in q
                             else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', return_value=inputs), \
                patch.object(credit, 'prepare', side_effect=prepared), \
                patch.object(credit_batch, 'post', side_effect=post), patch.object(credit, 'SEND_SECONDS', -1):
            self.assertEqual(credit.process(Path(temporary)), (90, 30))
        self.assertEqual(len(sent), 1)   # the rest stays claimed until its lease ends

    def test_bulk_inputs_are_read_in_chunks_of_100(self):
        rows = rows_of(range(1, 251))
        with patch.object(credit, 'batch_inputs', return_value={}) as batch:
            credit.inputs_for(rows)
        self.assertEqual([len(call.args[0]) for call in batch.call_args_list], [100, 100, 50])
        for call in batch.call_args_list:
            self.assertEqual(set(call.kwargs['exact']), set(call.args[0]))

    def test_bulk_prepares_with_the_real_credit_sh(self):
        # credit.sh itself prepares the item (CREDIT_PREPARE, no send, no GitHub read with the batch's inputs); the item
        # goes to the batch transport, and only its own ok acknowledges the row.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        pr = lambda row: dict(number=row['pr'], merged=True, merge_commit_sha=row['merge'], base={'ref': 'main'},
                              user={'login': 'someone'}, body='Agent: a', html_url=f"https://github.com/o/r/pull/{row['pr']}",
                              created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {str(row['pr']).encode(): (pr(row), [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        post, sent = answer_all({1002: 'owed'})
        items = []

        def keep(batch):
            items.extend(batch)
            return post(batch)
        acked = []

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            acked.append(query)
            return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'base/tools').mkdir(parents=True)   # (a copy: no git repository around it, nothing to read)
            (root / 'base/tools/credit.sh').write_bytes((ROOT / 'tools/credit.sh').read_bytes())
            with patch.dict(os.environ, GIT_CEILING_DIRECTORIES=str(root)), patch.object(credit, 'store', side_effect=store), patch.object(credit, 'batch_inputs', return_value=inputs), \
                    patch.object(credit_batch, 'post', side_effect=keep):
                self.assertEqual(credit.process(root), (3, 2))
        self.assertEqual([item['pr'] for item in items], [1001, 1002, 1003])
        self.assertEqual(items[0]['files'], [{'filename': 'proofs/P1001.lean', 'status': 'added'}])
        self.assertEqual(items[0]['mergeSha'], rows[0]['merge'])
        self.assertNotIn('oidc', items[0])
        self.assertIn('ARRAY[1,3]', acked[0])


@unittest.skipUnless(has_store(), 'requires isolated Postgres fixture with migration 028 or 035')
class BulkAcknowledgementStoreTest(unittest.TestCase):
    def setUp(self):
        self.v035 = sql("select to_regclass('merger_handoff.review_file') is not null;") == 't'
        self.reset()
        self.addCleanup(self.reset)

    def reset(self):
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review RESTART IDENTITY CASCADE;')
        if self.v035:
            sql('DELETE FROM merger_handoff.publisher_limits; INSERT INTO merger_handoff.publisher_limits DEFAULT VALUES;')

    def credits(self, count):
        extra_columns = ', ref_key, filing_at, files, parents' if self.v035 else ''
        values = []
        for n in range(1, count + 1):
            head, blob = f'{n:040x}', f'{n + 7000:040x}'
            extra = (f", '{n}', now(), jsonb_build_array(jsonb_build_object('path', 'proofs/p{n}.lean', 'blob', '{blob}', "
                     f"'mode', 'new')), ARRAY['{head}']") if self.v035 else ''
            values.append(f"({n}, '{head}', '{'b' * 40}', '{'c' * 40}', '{blob}', 'proofs/p{n}.lean', 'new', "
                          f"'{n}' || chr(9) || '{head}' || chr(9) || '1'{extra})")
        sql('INSERT INTO merger_handoff.review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row'
            f"{extra_columns}) VALUES {', '.join(values)};"
            "INSERT INTO merger_handoff.credit (review_id, merge, next_attempt_at) "
            "SELECT id, lpad(to_hex(id + 90000), 40, '0'), now() - interval '1 minute' FROM merger_handoff.review;")

    def test_one_statement_acknowledges_only_our_claimed_credits(self):
        self.credits(40)
        token, other = str(uuid4()), str(uuid4())
        with credit.persistent():
            rows = credit.claim(token, 400)
            self.assertEqual(len(rows), 32)   # the store's cap while the sole publisher is not in use (028's)
            theirs = credit.claim(other, 400)
            self.assertEqual(len(theirs), 8)
            mine = [row['id'] for row in rows]
            acknowledged = credit.acknowledge(mine[:20] + [theirs[0]['id'], 999], token)
            self.assertEqual(acknowledged, set(mine[:20]))
            self.assertEqual(credit.acknowledge(mine[:5], token), set())   # already acknowledged
            self.assertEqual(credit.acknowledge([theirs[1]['id']], other), {theirs[1]['id']})
        self.assertEqual(sql('SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NOT NULL;'), '21')

    def test_claim_size_in_use_is_capped_by_the_store(self):
        if not self.v035:
            self.skipTest('publisher_limits needs migration 035')
        self.credits(450)
        self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')
        token = str(uuid4())
        with credit.persistent():
            self.assertEqual(len(credit.claim(token, 400)), 400)
            sql('UPDATE merger_handoff.publisher_limits SET credit_claim_batch = 30;')
            self.assertEqual(len(credit.claim(str(uuid4()), 400)), 30)
        sql('SELECT merger_handoff.admission(NULL);')

    def test_bulk_process_end_to_end_with_partial_failure(self):
        self.credits(45)
        if self.v035:
            self.assertEqual(sql("SELECT merger_handoff.admission(now() + interval '10 minutes', true);"), 't')
        rows_wanted = 45 if self.v035 else 32
        post, sent = answer_all({2: 'refused', 7: 'owed', 33: None})
        with patch.dict(os.environ, OMA_CREDIT_BATCH='1'), TemporaryDirectory() as temporary, \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: ({}, []) for n in numbers}), \
                patch.object(credit, 'prepare', side_effect=prepared), patch.object(credit_batch, 'post', side_effect=post):
            os.environ.pop('OMA_WRITER_CREDIT_CLAIM', None)
            claimed, settled = credit.process(Path(temporary))
        failing = {pr for pr in (2, 7, 33) if pr <= rows_wanted}
        self.assertEqual((claimed, settled), (rows_wanted, rows_wanted - len(failing)))
        self.assertEqual(sql('SELECT string_agg(r.pr::text, \',\' ORDER BY r.pr) FROM merger_handoff.credit c '
                             'JOIN merger_handoff.review r ON r.id = c.review_id WHERE c.acknowledged_at IS NULL '
                             f'AND r.pr <= {rows_wanted};'), ','.join(map(str, sorted(failing))))
        if self.v035:
            sql('SELECT merger_handoff.admission(NULL);')


if __name__ == '__main__':
    unittest.main()
