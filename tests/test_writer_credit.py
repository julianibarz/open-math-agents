"""Ensure durable settlement only releases credits with a site acknowledgement.

Phase C1b: with OMA_CREDIT_BATCH=1 the claimed rows go through the bulk credit path (credit.sh CREDIT_PREPARE, then
credit_batch's chunks of 30 with per-item answers) and are acknowledged in one statement per chunk. The DB cases
(OMA_TEST_HANDOFF_DB=1, an isolated Postgres with migration 028 or 035) run the real claim and acknowledgement."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time
from types import SimpleNamespace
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


def prepared(root, row, inputs, **_):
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
                patch.object(credit, 'prepare', side_effect=lambda root, row, inputs, **_: None if row["pr"] == 1003 else prepared(root, row, inputs)), \
                patch.object(credit_batch, 'post', side_effect=post), \
                patch.object(credit, 'settle', side_effect=AssertionError('no per-row credit.sh send under bulk')):
            self.assertEqual(credit.process(Path(temporary)), (70, 70 - 4))
        # chunks of 30 claimed rows: row 3 is not prepared, so the first chunk sends 29 items
        self.assertEqual([len(chunk) for chunk in sent], [29, 30, 10])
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
        # each single acknowledged as soon as it is confirmed (round 1), not after the whole chunk
        self.assertEqual(len(acked), 2)
        self.assertIn('ARRAY[1]', acked[0])
        self.assertIn('ARRAY[3]', acked[1])

    def test_bulk_stops_sending_after_its_deadline(self):
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 91))
        post, sent = answer_all({})
        inputs = {str(row['pr']).encode(): ({}, []) for row in rows}
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows) if 'claim_credit' in q
                             else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', return_value=inputs), \
                patch.object(credit, 'prepare', side_effect=prepared) as prepare, \
                patch.object(credit_batch, 'post', side_effect=post):
            with patch.object(credit, 'SEND_SECONDS', credit.CHUNK_ESTIMATE - 1):
                self.assertEqual(credit.process(Path(temporary)), (90, 0))   # no time for a chunk: nothing starts
            prepare.assert_not_called()
            self.assertEqual(sent, [])
            # (round 3: 70, not 60: with the server's batch switch not known yet, the reserve is a batch call and a single,
            # 35 s, and the GraphQL reads, 2 x 15 s, must end before it)
            with patch.object(credit, 'SEND_SECONDS', 70):
                self.assertEqual(credit.process(Path(temporary)), (90, 90))
        self.assertEqual(len(sent), 3)

    def clocked(self, rows, prepare_seconds, post=None, single=None, store=None):
        """Run a bulk pass on a fake clock: each preparation costs prepare_seconds of one of 8 workers, each HTTP call
        what post/single charge. Returns (result, events): ('prepare'|'send'|'single'|'ack', clock, detail)."""
        clock = [1000.0]
        events = []
        lock = threading.Lock()

        def monotonic():
            with lock:
                return clock[0]

        def advance(seconds):
            with lock:
                clock[0] += seconds

        def prepare(root, row, inputs, deadline=None, **_):
            with lock:
                events.append(('prepare', clock[0], row['id']))
                if deadline is not None:
                    self.assertLess(clock[0], deadline)
            advance(prepare_seconds / 8)
            return prepared(root, row, inputs)

        def acked(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            if store:
                store(query)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            events.append(('ack', clock[0], [int(i) for i in ids]))
            return '\n'.join(ids)
        inputs = {str(row['pr']).encode(): ({}, []) for row in rows}
        with TemporaryDirectory() as temporary, patch.object(credit.time, 'monotonic', side_effect=monotonic), \
                patch.object(credit, 'store', side_effect=acked), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: inputs[n] for n in numbers}), \
                patch.object(credit, 'prepare', side_effect=prepare), \
                patch.object(credit_batch, 'post', side_effect=lambda items: post(items, events, clock, advance)), \
                patch.object(credit_batch, 'post_single', side_effect=lambda item: single(item, events, clock, advance)):
            result = credit.process(Path(temporary))
        return result, events, clock[0] - 1000.0

    def test_bulk_400_rows_slow_preparation_settles_chunk_by_chunk_within_the_deadline(self):
        # Round 1 blocker: 400 rows prepared at ~3 s each (credit.sh reading GitHub) took 150 s before anything was
        # sent, past the callers' 130 s kill. Now each chunk of 30 is prepared, sent and acknowledged before the next,
        # and no chunk starts unless it can finish before the deadline.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 401))

        def post(items, events, clock, advance):
            events.append(('send', clock[0], [item['pr'] - 1000 for item in items]))
            advance(4)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}
        (claimed, settled), events, elapsed = self.clocked(rows, 3.0, post=post)
        kinds = [kind for kind, _, _ in events]
        self.assertEqual(kinds.index('send'), 30)                 # the first send follows the first 30 preparations
        self.assertEqual(kinds[:32], ['prepare'] * 30 + ['send', 'ack'])
        sends = [detail for kind, _, detail in events if kind == 'send']
        acks = [detail for kind, _, detail in events if kind == 'ack']
        self.assertEqual(sends, acks)                              # every chunk sent is acknowledged, before the next
        self.assertEqual(claimed, 400)
        # (round 2: a GraphQL read must end by the reserve point too; round 5: every 100-row group is read, at once,
        # before the first chunk, so that the whole claim can be ordered)
        self.assertEqual(settled, sum(len(sent) for sent in sends))
        self.assertTrue(0 < settled < 400)
        prepared_ids = [detail for kind, _, detail in events if kind == 'prepare']
        self.assertEqual(len(prepared_ids), settled)               # nothing prepared and then abandoned
        # every GitHub read, preparation and send ends before the deadline; the pass ends well before the 130 s kill
        self.assertLessEqual(max(at for kind, at, _ in events if kind != 'ack'), 1000 + credit.SEND_SECONDS)
        self.assertLess(elapsed, 130 - 10)

    def test_bulk_fallback_acknowledges_each_single_and_respects_the_deadline(self):
        # Round 1 blocker: with the server's batch switch off, 30 singles of ~5 s each were all sent before any was
        # acknowledged (150 s). Each confirmed single is now acknowledged at once, and no single starts past the deadline.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 61))

        def post(items, events, clock, advance):
            events.append(('send', clock[0], len(items)))
            advance(1)
            return {'error': 'batch_disabled'}

        def single(item, events, clock, advance):
            events.append(('single', clock[0], item['pr'] - 1000))
            advance(5)
            return (200, {'ok': True}) if item['pr'] != 1004 else (503, {'error': 'db_busy'})
        (claimed, settled), events, elapsed = self.clocked(rows, 0.5, post=post, single=single)
        singles = [(at, detail) for kind, at, detail in events if kind == 'single']
        self.assertEqual(len([e for e in events if e[0] == 'send']), 1)     # the switch is remembered across chunks
        for at, pr in singles:
            self.assertLessEqual(at + getattr(credit_batch, "SINGLE_SECONDS", 20), 1000 + credit.SEND_SECONDS)
        self.assertLess(len(singles), 60)
        self.assertEqual(settled, len(singles) - 1)
        # each ok single is followed by its own acknowledgement, before the next single
        order = [(kind, detail) for kind, _, detail in events if kind in ('single', 'ack')]
        for (kind, detail), following in zip(order, order[1:] + [(None, None)]):
            if kind == 'single' and detail != 4:
                self.assertEqual(following, ('ack', [detail]))
        self.assertLess(elapsed, 130 - 10)
        self.assertIsNone(credit_batch.DEADLINE)

    def test_bulk_slow_github_still_settles_rows_every_pass(self):
        # Round 2 blocker: with the merged-file GraphQL query timing out, every row prepares through the slow path
        # (credit.sh's REST read and ledger_entry.py's raw read, 16-22 s each) and the 30 rows of a chunk finished
        # after the last moment a send could start: 0 of them settled, pass after pass. Real processes and a real
        # clock, every duration a fifth of production's: 90 s pass, 15 s GraphQL timeout, 22 s per slow row, one row
        # whose GitHub read hangs, a 20 s first-chunk estimate, 10 s least batch call, 5 s acknowledgement, 25 s cap on a slow row.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 31))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        sends, acks = [], []

        def post(items):
            sends.append((time.monotonic(), [item['pr'] for item in items]))
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, bin_dir, pids = Path(temporary), Path(temporary) / 'bin', Path(temporary) / 'pids'
            (root / 'base/tools').mkdir(parents=True)
            bin_dir.mkdir()
            # gh: the merged-file query never answers (GitHub slow); its sleep is recorded to check it is stopped.
            (bin_dir / 'gh').write_text('#!/bin/bash\nsleep 60 & echo $! >> "$PIDS"; wait\n')
            # credit.sh: no bulk copy of the merged file, so the slow path: 4.4 s a row (22 s / 5), and PR 1001 hangs.
            (root / 'base/tools/credit.sh').write_text(
                '#!/bin/bash\n[[ -z ${CREDIT_SOURCE_FILE:-} ]] || exit 9\n'
                'if [[ $1 == 1001 ]]; then sleep 60 & echo $! >> "$PIDS"; wait; fi\n'
                'sleep 4.4 & echo $! >> "$PIDS"; wait\nprintf \'{"pr": %s}\' "$1" > "$CREDIT_PREPARE"\n'
                'echo not_needed > "$CREDIT_PREPARE.ledger"\n')   # (round 4: its ledger step done)
            (bin_dir / 'gh').chmod(0o755)
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), PATH=f"{bin_dir}:{os.environ['PATH']}"), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), \
                        patch.object(credit, 'ACK_SECONDS', 1, create=True), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5, create=True), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: inputs[n] for n in numbers}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'token', return_value=''):
                    began = time.monotonic()
                    claimed, settled = credit.process(root)
                    ended = time.monotonic()
                time.sleep(0.5)
                alive = []
                for pid in map(int, pids.read_text().split()):
                    try:
                        os.kill(pid, 0)
                        if Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0] != 'Z':
                            alive.append(pid)   # (a killed orphan nobody reaped is a zombie here: dead)
                    except (ProcessLookupError, FileNotFoundError):
                        pass
            finally:
                for pid in map(int, pids.read_text().split()) if pids.exists() else []:
                    try:
                        os.kill(pid, 9)
                    except ProcessLookupError:
                        pass
        self.assertEqual(claimed, 30)
        self.assertGreater(settled, 0)                        # 0 on 69b07c99: everything was ready too late
        # what was ready at the reserve point: about 16 at 19e97288; round 3, about 7, as the first pass does not know
        # the server's batch switch yet and also reserves a single (the next passes know it: MODE_FILE)
        self.assertGreaterEqual(settled, 5)
        self.assertLess(settled, 30)                          # the rest (still preparing) is left to the lease
        self.assertEqual(len(sends), 1)
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), sorted(pr - 1000 for pr in sends[0][1]))
        self.assertNotIn(1001, sends[0][1])                   # the hung row was stopped at its cap
        # the send started with its reserved time left, and the pass ended on time
        self.assertLessEqual(sends[0][0] + 2, began + 18)
        self.assertLess(ended - began, 18 + 2)
        self.assertEqual(alive, [])                           # every stopped preparation's children are gone too

    @staticmethod
    def alive(pids):
        """The pids (a file of them, one a line) still running: a killed orphan nobody reaped is a zombie here, dead."""
        found = []
        for pid in map(int, pids.read_text().split()) if pids.exists() else []:
            try:
                if Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].split()[0] != 'Z':
                    found.append(pid)
            except (FileNotFoundError, ProcessLookupError):
                pass
        return found

    @staticmethod
    def kill_all(pids):
        for pid in map(int, pids.read_text().split()) if pids.exists() else []:
            try:
                os.kill(pid, 9)
            except ProcessLookupError:
                pass

    def test_bulk_switch_off_and_slow_github_settle_rows_on_consecutive_passes(self):
        # Round 3 (P2): with the server's batch switch off and GitHub slow, each pass forgot the switch, reserved only a
        # batch call (15 s), learned "off" at the reserve point, and then had less than the 20 s a single needs: 0 rows
        # settled, pass after pass. A pass that does not know the switch now reserves a batch call and a single, and the
        # switch a pass learned is kept for the next ones (MODE_FILE, MODE_SECONDS). Real processes and a real clock,
        # every duration a fifth of production's (90 s pass, 15 s GraphQL timeout, 22 s per slow row, 20 s single).
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 31))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        batches, singles, acks = [], [], []

        def post(items):
            batches.append(time.monotonic())
            return {'error': 'batch_disabled'}

        def single(item):
            time.sleep(0.1)
            singles.append(item['pr'])
            return 200, {'ok': True}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, bin_dir, pids = Path(temporary), Path(temporary) / 'bin', Path(temporary) / 'pids'
            (root / 'base/tools').mkdir(parents=True)
            bin_dir.mkdir()
            # gh: the merged-file query never answers (GitHub slow), so every row prepares through the slow path
            (bin_dir / 'gh').write_text('#!/bin/bash\nsleep 60 & echo $! >> "$PIDS"; wait\n')
            (bin_dir / 'gh').chmod(0o755)
            (root / 'base/tools/credit.sh').write_text(
                '#!/bin/bash\n[[ -z ${CREDIT_SOURCE_FILE:-} ]] || exit 9\n'
                'sleep 4.4 & echo $! >> "$PIDS"; wait\nprintf \'{"pr": %s}\' "$1" > "$CREDIT_PREPARE"\n'
                'echo not_needed > "$CREDIT_PREPARE.ledger"\n')   # (round 4: its ledger step done)
            settled = []
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), PATH=f"{bin_dir}:{os.environ['PATH']}"), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), patch.object(credit, 'ACK_SECONDS', 1), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: inputs[n] for n in numbers}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'post_single', side_effect=single), \
                        patch.object(credit_batch, 'token', return_value=''):
                    for _ in range(2):
                        began = time.monotonic()
                        claimed, done = credit.process(root)
                        self.assertEqual(claimed, 30)
                        self.assertLess(time.monotonic() - began, 18 + 2)
                        settled.append(done)
                state = root / getattr(credit, 'MODE_FILE', 'credit-batch-mode')
                mode = state.read_text().split() if state.exists() else []
            finally:
                self.kill_all(pids)
        self.assertGreater(settled[0], 0)                     # 0 and 0 on 19e97288
        self.assertGreater(settled[1], 0)
        self.assertEqual(len(batches), 1)                     # the second pass knew the switch was off: no batch call
        self.assertEqual(mode[:1], ['off'])
        self.assertEqual(sum(settled), len(singles))
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), sorted(pr - 1000 for pr in singles))
        # the remembered switch lasts MODE_SECONDS; an "off" carried over is not refreshed without a batch call
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            self.assertIsNone(credit.read_mode(root))
            credit.write_mode(root, True)
            self.assertIs(credit.read_mode(root), True)
            credit.write_mode(root, False)
            self.assertIs(credit.read_mode(root), False)
            (root / credit.MODE_FILE).write_text(f'off {time.time() - credit.MODE_SECONDS - 1}\n')
            self.assertIsNone(credit.read_mode(root))
            (root / credit.MODE_FILE).write_text(f'off {time.time() - 60}\n')
            with patch.object(credit.Pass, 'chunk'):
                credit.Pass(root, rows, 't', time.monotonic() + 100).run()
            self.assertLess(float((root / credit.MODE_FILE).read_text().split()[1]), time.time() - 59)

    def test_bulk_slow_commit_api_and_slow_ledger_still_settle(self):
        # Round 3 (P2): credit.sh could spend 8 s on the commit API and 20 s on the optional ledger read before it wrote
        # its payload, and the 25 s cap on a slow-path row killed a credit that would have succeeded. The payload is now
        # written before the ledger step, which gets only the time left. The real credit.sh, a fake gh whose commit read
        # takes 1.6 s, and a fake ledger_entry.py taking 6 s (a fifth of production's: a 5 s cap).
        # Round 4: the 6 s is the raw read only, which a row with its merged file checked locally never needs: rows 1001
        # and 1002 write their ledger line from it and settle. Row 1003's patch does not hash (no local file): its raw
        # read is cut, and with no ledger line it is not sent (it stays claimed for a later pass).
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        text = 'theorem t : True := trivial\n'
        blob = hashlib.sha1(b'blob %d\0' % len(text) + text.encode()).hexdigest()
        pr = lambda row: dict(number=row['pr'], merged=True, merge_commit_sha=row['merge'], base={'ref': 'main'},
                              user={'login': 'someone'}, body='', html_url=f"https://github.com/o/r/pull/{row['pr']}",
                              created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {str(row['pr']).encode(): (pr(row), [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        commit = {'parents': [{'sha': 'f' * 40}], 'files': [
            {'filename': f'proofs/P{n}.lean', 'status': 'added', 'sha': blob, 'patch': '@@ -0,0 +1 @@\n+' + text[:-1]}
            for n in (1001, 1002)] + [
            {'filename': 'proofs/P1003.lean', 'status': 'added', 'sha': blob, 'patch': '@@ -0,0 +1 @@\n+other'}]}
        items, acks = [], []

        def post(batch):
            items.extend(batch)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(batch))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, bin_dir, pids = Path(temporary), Path(temporary) / 'bin', Path(temporary) / 'pids'
            (root / 'base/tools').mkdir(parents=True)
            bin_dir.mkdir()
            (root / 'base/tools/credit.sh').write_bytes((ROOT / 'tools/credit.sh').read_bytes())
            (root / 'commit.json').write_text(json.dumps(commit))
            # gh: the bulk merged-file query fails at once (no bulk copy: the slow path); the commit read takes 1.6 s
            (bin_dir / 'gh').write_text(
                '#!/bin/bash\n[[ $2 == graphql ]] && exit 1\n'
                'if [[ $2 == repos/o/r/commits/* ]]; then sleep 1.6 & echo $! >> "$PIDS"; wait; cat "$COMMIT"; exit 0; fi\n'
                'exit 1\n')
            (bin_dir / 'gh').chmod(0o755)
            # ledger_entry.py: the checked local file (LEDGER_SOURCE) at once, else a raw read that takes 6 s (and a
            # child of its own, to see it stopped)
            (root / 'base/tools/ledger_entry.py').write_text(
                'import json, os, subprocess, sys, time\n'
                'if os.environ.get("LEDGER_SOURCE"):\n'
                '    pr = json.load(open(sys.argv[1]))["number"]\n'
                '    open(os.environ["LEDGER_FILE"], "a").write(json.dumps({"pr": pr}) + "\\n")\n'
                '    sys.exit(0)\n'
                'child = subprocess.Popen(["sleep", "60"])\n'
                'open(os.environ["PIDS"], "a").write(f"{os.getpid()}\\n{child.pid}\\n")\n'
                'time.sleep(6)\n'
                'open(os.environ["LEDGER_FILE"], "a").write("late\\n")\n')
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), COMMIT=str(root / 'commit.json'),
                                LEDGER_FILE=str(root / 'ledger.jsonl'), GIT_CEILING_DIRECTORIES=str(root),
                                PATH=f"{bin_dir}:{os.environ['PATH']}"), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), patch.object(credit, 'ACK_SECONDS', 1), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: inputs[n] for n in numbers}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'token', return_value=''):
                    claimed, settled = credit.process(root)
                time.sleep(0.5)
                alive = self.alive(pids)
            finally:
                self.kill_all(pids)
            ledger = (root / 'ledger.jsonl').read_text().splitlines()
        self.assertEqual((claimed, settled), (3, 2))          # (3, 0) on 19e97288: each row killed at its 5 s cap
        self.assertEqual(sorted(item['pr'] for item in items), [1001, 1002])   # 1003 too on f5f75c5, without its line
        self.assertTrue(all(item.get('sourceBlob') == blob and item.get('source') == text for item in items))
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), [1, 2])
        self.assertEqual(sorted(json.loads(line)['pr'] for line in ledger), [1001, 1002])
        self.assertEqual(alive, [])                           # the cut ledger step and its child are gone

    def test_run_capped_also_stops_what_gnu_timeout_started(self):
        # Round 3: GNU timeout (credit.sh's `timeout 20 git`, `timeout 40 python3 ledger_entry.py`) moves itself and
        # its command to a process group of its own, so killing the script's group left them running. run_capped now
        # kills the script's whole session and its descendants.
        with TemporaryDirectory() as temporary:
            pids = Path(temporary) / 'pids'
            try:
                began = time.monotonic()
                with self.assertRaises(subprocess.TimeoutExpired):
                    credit.run_capped(['bash', '-c', 'timeout 30 bash -c \'echo $$ >> "$1"; exec sleep 60\' _ "$0"; sleep 60',
                                       str(pids)], 1)
                self.assertLess(time.monotonic() - began, 1 + 3)
                time.sleep(0.3)
                self.assertEqual(len(pids.read_text().split()), 1)
                self.assertEqual(self.alive(pids), [])            # the sleep under timeout ran on, on 19e97288
            finally:
                self.kill_all(pids)

    def test_bulk_reconnects_a_lost_psql_session_once_and_goes_on(self):
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 91))

        def post(items, events, clock, advance):
            events.append(('send', clock[0], len(items)))
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}
        failures = [1]

        def store(query):
            if failures[0]:
                failures[0] -= 1
                raise RuntimeError('durable acknowledgement could not be confirmed')
        (claimed, settled), events, _ = self.clocked(rows, 0.1, post=post, store=store)
        self.assertEqual((claimed, settled), (90, 90))
        self.assertEqual(len([e for e in events if e[0] == 'send']), 3)
        failures[0] = 2   # lost again after the one reconnect: the pass stops, the rest stays claimed (lease)
        with self.assertRaises(RuntimeError):
            self.clocked(rows, 0.1, post=post, store=store)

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

    def test_bulk_reads_the_merged_files_in_one_graphql_query_and_credit_sh_reads_no_github(self):
        # Round 1: credit.sh read the merge commit from the REST API (commits/<merge>) and ledger_entry.py read the file
        # from raw.githubusercontent.com, ~3 s per row. The merged files now come with the bulk read (one GraphQL query
        # for up to 100 rows, the blob at <merge>:<path>), kept only when they hash to the blob id; a row whose bytes do
        # not hash reads GitHub as before.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 4))
        texts = {1001: 'def H1 : Prop := True\ndef H2 : Prop := True\ntheorem OMA.r : H1 -> H2 := fun _ => trivial\n',
                 1002: 'theorem OMA.disproof : 1 = 1 := rfl\n', 1003: 'def H1 : Prop := True\n'}
        paths = {1001: 'reductions/A.R1.lean', 1002: 'proofs/B.lean', 1003: 'reductions/C.R1.lean'}
        oid = lambda text: hashlib.sha1(b'blob %d\0' % len(text.encode()) + text.encode()).hexdigest()
        pr = lambda row: dict(number=row['pr'], merged=True, merge_commit_sha=row['merge'], base={'ref': 'main'},
                              user={'login': 'someone'}, body='Agent: a', html_url=f"https://github.com/o/r/pull/{row['pr']}",
                              created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {str(row['pr']).encode(): (pr(row), [{'filename': paths[row['pr']], 'status': 'added'}]) for row in rows}
        blobs = {f"{row['merge']}:{paths[row['pr']]}": {
            'oid': oid(texts[row['pr']]) if row['pr'] != 1003 else '0' * 40,   # 1003: bytes that do not hash
            'text': texts[row['pr']], 'isBinary': False, 'isTruncated': False} for row in rows}
        items = []

        def post(batch):
            items.extend(batch)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(batch))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'base/tools').mkdir(parents=True)
            for tool in ('credit.sh', 'ledger_entry.py', 'prooflen.py'):
                (root / 'base/tools' / tool).write_bytes((ROOT / 'tools' / tool).read_bytes())
            (root / 'bin').mkdir()
            (root / 'blobs.json').write_text(json.dumps(blobs))
            gh = root / 'bin/gh'
            gh.write_text('#!/usr/bin/env python3\n'
                          'import json, sys\n'
                          f'log = open({str(root / "gh.log")!r}, "a")\n'
                          'log.write(" ".join(sys.argv[1:]) + "\\n")\n'
                          'if sys.argv[1:] != ["api", "graphql", "--input", "-"]: sys.exit(1)\n'
                          'request = json.load(sys.stdin)\n'
                          f'blobs = json.load(open({str(root / "blobs.json")!r}))\n'
                          'v = request["variables"]\n'
                          'repo = {"nameWithOwner": v["owner"] + "/" + v["name"]}\n'
                          'repo.update({"s" + k[1:]: blobs.get(e) for k, e in v.items() if k.startswith("e")})\n'
                          'log.write("query " + " ".join(sorted(k for k in v if k.startswith("e"))) + "\\n")\n'
                          'print(json.dumps({"data": {"rateLimit": {"remaining": 4000}, "repository": repo}}))\n')
            gh.chmod(0o755)
            env = dict(GIT_CEILING_DIRECTORIES=str(root), PATH=f"{root / 'bin'}:{os.environ['PATH']}", REPO='o/r',
                       LEDGER_FILE=str(root / 'ledger.jsonl'), HTTPS_PROXY='http://127.0.0.1:9',
                       https_proxy='http://127.0.0.1:9', NO_PROXY='', no_proxy='')
            with patch.dict(os.environ, env), patch.object(credit, 'store', side_effect=store), \
                    patch.object(credit, 'batch_inputs', return_value=inputs), \
                    patch.object(credit_batch, 'post', side_effect=post):
                self.assertEqual(credit.process(root), (3, 3))
            calls = (root / 'gh.log').read_text().splitlines()
            ledger = {entry['pr']: entry for entry in map(json.loads, (root / 'ledger.jsonl').read_text().splitlines())}
        # one GraphQL query for the three merged files; a REST read only for the row whose bytes did not hash
        self.assertEqual(calls.count('api graphql --input -'), 1)
        self.assertIn('query e0 e1 e2', calls)
        self.assertEqual([call for call in calls if call.startswith('api repos/')],
                         [f"api repos/o/r/commits/{rows[2]['merge']}"])
        by_pr = {item['pr']: item for item in items}
        self.assertEqual((by_pr[1001]['source'], by_pr[1001]['sourceBlob']), (texts[1001], oid(texts[1001])))
        self.assertEqual((by_pr[1002]['source'], by_pr[1002]['sourceBlob']), (texts[1002], oid(texts[1002])))
        self.assertNotIn('source', by_pr[1003])
        # the ledger read the merged file from the work directory, not raw.githubusercontent.com (unreachable here)
        self.assertEqual(ledger[1001]['hyps'], 2)
        self.assertEqual(ledger[1002]['polarity'], 'disproof')
        self.assertIsNone(ledger[1003]['hyps'])

    def ledger_fixture(self, root, text, hashes=True, ledger_entry=None):
        """Round 4: one claimed reduction (PR 1001, reductions/A.R1.lean) prepared by the real credit.sh in root, its
        merged file read in bulk by a fake gh (GraphQL only: every REST read fails) and kept when it hashes; the real
        ledger_entry.py (or the given source in its place, with the real one at ledger_real.py), no network."""
        rows = rows_of([1])
        path = 'reductions/A.R1.lean'
        oid = hashlib.sha1(b'blob %d\0' % len(text.encode()) + text.encode()).hexdigest()
        pr = dict(number=1001, merged=True, merge_commit_sha=rows[0]['merge'], base={'ref': 'main'},
                  user={'login': 'someone'}, body='Agent: a', html_url='https://github.com/o/r/pull/1001',
                  created_at='2026-12-01T00:00:00Z', merged_at='2026-12-01T00:01:00Z')
        inputs = {b'1001': (pr, [{'filename': path, 'status': 'added'}])}
        blobs = {f"{rows[0]['merge']}:{path}": {'oid': oid if hashes else '0' * 40, 'text': text,
                                                  'isBinary': False, 'isTruncated': False}}
        (root / 'base/tools').mkdir(parents=True)
        for tool in ('credit.sh', 'ledger_entry.py', 'prooflen.py'):
            (root / 'base/tools' / tool).write_bytes((ROOT / 'tools' / tool).read_bytes())
        if ledger_entry is not None:
            (root / 'base/tools/ledger_real.py').write_bytes((ROOT / 'tools/ledger_entry.py').read_bytes())
            (root / 'base/tools/ledger_entry.py').write_text(ledger_entry)
        (root / 'bin').mkdir()
        (root / 'blobs.json').write_text(json.dumps(blobs))
        gh = root / 'bin/gh'
        gh.write_text('#!/usr/bin/env python3\n'
                      'import json, sys\n'
                      'if sys.argv[1:] != ["api", "graphql", "--input", "-"]: sys.exit(1)\n'
                      'v = json.load(sys.stdin)["variables"]\n'
                      f'blobs = json.load(open({str(root / "blobs.json")!r}))\n'
                      'repo = {"nameWithOwner": v["owner"] + "/" + v["name"]}\n'
                      'repo.update({"s" + k[1:]: blobs.get(e) for k, e in v.items() if k.startswith("e")})\n'
                      'print(json.dumps({"data": {"rateLimit": {"remaining": 4000}, "repository": repo}}))\n')
        gh.chmod(0o755)
        items = []

        def post(batch):
            items.extend(batch)
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(batch))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            return '\n'.join(query.split('ARRAY[')[1].split(']')[0].split(','))
        env = dict(GIT_CEILING_DIRECTORIES=str(root), PATH=f"{root / 'bin'}:{os.environ['PATH']}", REPO='o/r',
                   LEDGER_FILE=str(root / 'ledger.jsonl'), HTTPS_PROXY='http://127.0.0.1:9',
                   https_proxy='http://127.0.0.1:9', NO_PROXY='', no_proxy='')
        patches = [patch.dict(os.environ, env), patch.object(credit, 'store', side_effect=store),
                   patch.object(credit, 'batch_inputs', return_value=inputs),
                   patch.object(credit_batch, 'post', side_effect=post),
                   patch.object(credit_batch, 'token', return_value='')]
        return patches, items

    @staticmethod
    def no_time_left():
        """writer_credit's clock for CREDIT_PREPARE_UNTIL_US only (time.time) 100 s behind: credit.sh sees its cap long
        past once the payload is written, while the real cap (run_capped, time.monotonic) is untouched."""
        return patch.object(credit, 'time', SimpleNamespace(time=lambda: time.time() - 100, monotonic=time.monotonic,
                                                            sleep=time.sleep))

    def ledger_lines(self, root):
        path = root / 'ledger.jsonl'
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def test_bulk_no_time_left_still_writes_the_ledger_line_from_the_local_file_and_sends(self):
        # Round 4 (P2): with under ~1.1 s left once the payload was written, credit.sh skipped the ledger step and the
        # credit was still sent: a reduction with no ledger line, whose steps' points the site then paid out (19 points
        # instead of 0 held). With the merged file checked locally the ledger line takes milliseconds: always written.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        text = 'def H1 : Prop := True\ndef H2 : Prop := True\ntheorem OMA.r : H1 -> H2 := fun _ => trivial\n'
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, text)
            with contextlib.ExitStack() as stack:
                for item in patches + [self.no_time_left()]:
                    stack.enter_context(item)
                self.assertEqual(credit.process(root), (1, 1))
            ledger = self.ledger_lines(root)
        self.assertEqual([item['pr'] for item in items], [1001])
        self.assertEqual(items[0]['sourceBlob'], hashlib.sha1(b'blob %d\0' % len(text) + text.encode()).hexdigest())
        # f5f75c5: [] (the ledger step skipped, the credit sent anyway)
        self.assertEqual([(entry['pr'], entry['kind'], entry['hyps']) for entry in ledger], [(1001, 'reduction', 2)])

    def test_bulk_row_without_local_file_and_without_time_is_not_sent(self):
        # Round 4: no checked local file (the bulk bytes do not hash, the REST read fails) and no time left for the
        # ledger's raw read: no ledger line, so the credit is not sent; the row stays claimed for a later pass.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, 'def H1 : Prop := True\n', hashes=False)
            with contextlib.ExitStack() as stack:
                for item in patches + [self.no_time_left()]:
                    stack.enter_context(item)
                self.assertEqual(credit.process(root), (1, 0))     # (1, 1) on f5f75c5
            self.assertEqual(self.ledger_lines(root), [])
        self.assertEqual(items, [])

    def test_bulk_kill_during_the_ledger_step_leaves_the_row_unsent_until_a_pass_writes_its_line(self):
        # Round 4: the caller's cap kills credit.sh during the ledger step (here a ledger_entry.py that hangs on its
        # first run). No line, so no item: nothing sent, the row stays claimed. The next pass writes the line, then sends.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        text = 'def H1 : Prop := True\ntheorem OMA.r : H1 -> False := fun _ => sorry\n'
        hang = '\n'.join([
            'import os, runpy, sys, time',
            'flag = os.environ["LEDGER_HANG"]',
            'if not os.path.exists(flag):',
            '    open(flag, "w").write(str(os.getpid()))',
            '    time.sleep(60)',
            'real = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ledger_real.py")',
            'sys.argv[0] = real',
            'runpy.run_path(real, run_name="__main__")', ''])
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, text, ledger_entry=hang)
            flag = root / 'hung'
            with contextlib.ExitStack() as stack:
                for item in patches + [patch.dict(os.environ, LEDGER_HANG=str(flag)),
                                       patch.object(credit, 'PREPARE_SECONDS', 3)]:
                    stack.enter_context(item)
                began = time.monotonic()
                first = credit.process(root)
                self.assertLess(time.monotonic() - began, 3 + 8)
                self.assertTrue(flag.exists())                     # the ledger step did start, and was killed
                time.sleep(0.3)
                self.assertEqual(self.alive(flag), [])
                first_items, first_ledger = list(items), self.ledger_lines(root)
                second = credit.process(root)
            ledger = self.ledger_lines(root)
        self.assertEqual(first, (1, 0))                            # (1, 1) on f5f75c5: sent without its line
        self.assertEqual((first_items, first_ledger), ([], []))
        self.assertEqual(second, (1, 1))
        self.assertEqual([item['pr'] for item in items], [1001])
        self.assertEqual([(entry['pr'], entry['kind'], entry['hyps']) for entry in ledger], [(1001, 'reduction', 1)])

    @staticmethod
    @contextlib.contextmanager
    def silent_proxy():
        """An HTTPS proxy that takes connections and never answers (a raw read that hangs): its URL."""
        import socket
        listener = socket.socket()
        listener.bind(('127.0.0.1', 0))
        listener.listen(64)
        url = f'http://127.0.0.1:{listener.getsockname()[1]}'
        try:
            with patch.dict(os.environ, HTTPS_PROXY=url, https_proxy=url, NO_PROXY='', no_proxy=''):
                yield url
        finally:
            listener.close()

    def test_bulk_unreadable_rows_at_the_head_of_the_claim_do_not_use_up_the_pass(self):
        # Round 5 (P2): rows were ordered (merged file checked locally first) only within each 30-row chunk. A claim
        # whose first 30 rows cannot be read (no checked local file, a raw read that hangs: each held to its cap, then
        # unsent) used the whole pass on its first chunk, and the healthy rows behind them never started. The whole
        # claim is now ordered before chunking. Real processes and a real clock, every duration a fifth of production's.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 121))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        sources = {str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'theorem t : True := trivial\n')
                   for row in rows if row['id'] > 30}
        sends, acks = [], []

        def post(items):
            sends.append([item['pr'] for item in items])
            return {'results': [{'index': i, 'status': 200, 'body': {'ok': True}} for i in range(len(items))]}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows)
            ids = query.split('ARRAY[')[1].split(']')[0].split(',')
            acks.append(ids)
            return '\n'.join(ids)
        with TemporaryDirectory() as temporary:
            root, pids, started = Path(temporary), Path(temporary) / 'pids', Path(temporary) / 'started'
            (root / 'base/tools').mkdir(parents=True)
            # credit.sh: a row without its checked local file hangs (its reads never end) until its cap kills it
            (root / 'base/tools/credit.sh').write_text(
                '#!/bin/bash\necho "$1" >> "$STARTED"\n'
                'if [[ -z ${CREDIT_SOURCE_FILE:-} ]]; then sleep 60 & echo $! >> "$PIDS"; wait; exit 75; fi\n'
                'printf \'{"pr": %s}\' "$1" > "$CREDIT_PREPARE"\necho not_needed > "$CREDIT_PREPARE.ledger"\n')
            try:
                with patch.dict(os.environ, REPO='o/r', PIDS=str(pids), STARTED=str(started)), \
                        patch.object(credit, 'SEND_SECONDS', 18), patch.object(credit, 'GRAPHQL_SECONDS', 3), \
                        patch.object(credit, 'CHUNK_ESTIMATE', 4), patch.object(credit, 'ACK_SECONDS', 1), \
                        patch.object(credit, 'FALLBACK_SECONDS', 5), \
                        patch.object(credit_batch, 'BATCH_MIN_SECONDS', 2), patch.object(credit_batch, 'SINGLE_SECONDS', 4), \
                        patch.object(credit, 'store', side_effect=store), \
                        patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: inputs[n] for n in numbers}), \
                        patch.object(credit, 'merged_sources', side_effect=lambda group, found: {
                            n: sources[n] for n in (str(row['pr']).encode() for row in group) if n in sources and n in found}), \
                        patch.object(credit_batch, 'post', side_effect=post), \
                        patch.object(credit_batch, 'token', return_value=''):
                    began = time.monotonic()
                    claimed, settled = credit.process(root)
                    ended = time.monotonic()
                time.sleep(0.5)
                alive = self.alive(pids)
            finally:
                self.kill_all(pids)
            started_prs = [int(line) for line in started.read_text().split()]
        self.assertEqual(claimed, 120)
        self.assertEqual(settled, 90)                                     # 0 on 0edf78f: the first chunk used the pass
        self.assertEqual(sorted(pr for sent in sends for pr in sent), list(range(1031, 1121)))
        self.assertEqual(sorted(int(i) for ack in acks for i in ack), list(range(31, 121)))
        self.assertEqual(sends[0], list(range(1031, 1061)))              # the healthy rows first, in the claim's order
        self.assertLessEqual(len([pr for pr in started_prs if pr <= 1030]), 30)
        self.assertLess(ended - began, 18 + 2)
        self.assertEqual(alive, [])

    def test_bulk_rows_without_a_checked_local_file_are_capped_per_pass(self):
        # Round 5: at most NO_SOURCE_PER_PASS (one chunk) of the rows that may read GitHub are prepared in a pass, after
        # every row that reads nothing (a checked local file, or no source file to read); the rest stays claimed.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 76))
        inputs = {str(row['pr']).encode(): ({}, [] if row['id'] > 70 else
                                                [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        sources = {str(row['pr']).encode(): (f"proofs/P{row['pr']}.lean", '0' * 40, b'x')
                   for row in rows if 60 < row['id'] <= 70}
        calls = []

        def prepare(root, row, entry, deadline=None, source=None):
            calls.append((row['id'], source is not None))
            return prepared(root, row, entry)
        post, sent = answer_all({})
        with TemporaryDirectory() as temporary, \
                patch.object(credit, 'store', side_effect=lambda q: '\n'.join(json.dumps(r) for r in rows) if 'claim_credit' in q
                             else '\n'.join(q.split('ARRAY[')[1].split(']')[0].split(','))), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {n: inputs[n] for n in numbers}), \
                patch.object(credit, 'merged_sources', side_effect=lambda group, found: {
                    n: sources[n] for n in (str(row['pr']).encode() for row in group) if n in sources}), \
                patch.object(credit, 'prepare', side_effect=prepare), \
                patch.object(credit_batch, 'post', side_effect=post):
            self.assertEqual(credit.process(Path(temporary)), (75, 45))    # (75, 75) on 0edf78f
        self.assertEqual(credit.NO_SOURCE_PER_PASS, credit.CHUNK)
        # the rows that read nothing (61-75) first, then the first 30 of the others in the claim's order (1-30)
        # (a chunk's rows are prepared by 8 workers at once: compare each chunk's set)
        ids = [row for row, _ in calls]
        self.assertEqual(len(ids), 45)
        self.assertEqual(set(ids[:30]), set(range(61, 76)) | set(range(1, 16)))
        self.assertEqual(set(ids[30:]), set(range(16, 31)))
        self.assertEqual([pr - 1000 for pr in sent[0]], list(range(61, 76)) + list(range(1, 16)))
        self.assertEqual(sorted(pr - 1000 for chunk in sent for pr in chunk), list(range(1, 31)) + list(range(61, 76)))

    def passes(self, root, rows, inputs, good, count, step=360, start=1_700_000_000, sources=None):
        """Round 6: `count` bulk passes over a fake store whose claim returns every row not yet acknowledged (as if each
        lease had ended), in id order. A row is prepared only if its id is in `good` (a callable); the others fail every
        try. The wall clock moves `step` seconds a pass. Returns (the ids prepared in each pass, the ids acknowledged in
        each pass, what the passes wrote to stderr)."""
        acked, tried, settled = set(), [], []
        sources = sources or {}

        def store(query):
            if 'claim_credit' in query:
                return '\n'.join(json.dumps(row) for row in rows if row['id'] not in acked)
            ids = [int(i) for i in query.split('ARRAY[')[1].split(']')[0].split(',')]
            acked.update(ids)
            settled[-1].extend(ids)
            return '\n'.join(map(str, ids))

        def prepare(root, row, entry, deadline=None, source=None):
            tried[-1].append(row['id'])
            return prepared(root, row, entry) if good(row['id']) else None
        post, _ = answer_all({})
        errors = io.StringIO()
        with patch.object(credit, 'store', side_effect=store), \
                patch.object(credit, 'batch_inputs', side_effect=lambda numbers, exact: {
                    n: inputs[n] for n in numbers if n in inputs}), \
                patch.object(credit, 'merged_sources', side_effect=lambda group, found: {
                    n: sources[n] for n in (str(row['pr']).encode() for row in group) if n in sources}), \
                patch.object(credit, 'prepare', side_effect=prepare), \
                patch.object(credit_batch, 'post', side_effect=post), \
                contextlib.redirect_stderr(errors):
            for index in range(count):
                tried.append([])
                settled.append([])
                with patch.object(credit, 'wall', create=True, return_value=start + index * step):
                    credit.process(root)
        return [sorted(ids) for ids in tried], [sorted(ids) for ids in settled], errors.getvalue()

    @staticmethod
    def proof_inputs(rows):
        return {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                for row in rows}

    def test_bulk_stuck_rows_at_the_head_of_the_claim_do_not_starve_the_rows_behind_them(self):
        # Round 6: 60 needs_read rows that fail every try (1-60), then 30 healthy needs_read rows (61-90). Every claimed
        # row gets the same lease and comes back in id order: before, each pass chose the same 30 (1-30) and 61-90 were
        # never tried. Now the rows not tried yet go first, from the last row tried on.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 91))
        with TemporaryDirectory() as temporary:
            tried, settled, _ = self.passes(Path(temporary), rows, self.proof_inputs(rows), lambda i: i > 60, 4)
            self.assertEqual(sorted(sum(settled[:3], [])), list(range(61, 91)))   # (0 credited in 4 passes on 3267482)
            self.assertEqual(tried[:3], [list(range(1, 31)), list(range(31, 61)), list(range(61, 91))])
            state = json.loads((Path(temporary) / credit.READ_STATE_FILE).read_text())
        self.assertEqual(len(tried[3]), 30)    # pass 4: the 30 least recently tried stuck rows (1-30) again
        self.assertEqual(tried[3], list(range(1, 31)))
        self.assertEqual(sorted(map(int, state['rows'])), list(range(1, 61)))   # acknowledged rows are not kept
        self.assertEqual(state['rows']['1']['tries'], 2)

    def test_bulk_rest_fallback_limit_applies_before_the_per_pass_slots(self):
        # Round 6: rows 1-10 have no GraphQL inputs (REST fallback, at most REST_PER_PASS a pass) and rows 11-50 need a
        # raw read. Before, the 30 slots were filled first (1-30) and bounded() then dropped 5-10: 24 rows prepared.
        # Now the limit is applied while the slots are filled: 30 rows, every one prepared.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of(range(1, 51))
        inputs = self.proof_inputs(rows[10:])
        with TemporaryDirectory() as temporary:
            tried, _, _ = self.passes(Path(temporary), rows, inputs, lambda i: False, 3)
        self.assertEqual(tried[0], list(range(1, 5)) + list(range(11, 37)))     # 24 rows on 3267482
        self.assertEqual(credit.REST_PER_PASS, 4)
        # the next passes go on to the REST rows not tried yet (5-8, then 9-10), still 4 at most, and fill to 30
        self.assertEqual(len(tried[1]), 30)
        self.assertEqual([i for i in tried[1] if i <= 10], [5, 6, 7, 8])
        self.assertTrue(set(range(37, 51)) <= set(tried[1]))
        self.assertEqual(len([i for i in tried[2] if i <= 10]), 4)
        self.assertTrue({9, 10} <= set(tried[2]))
        # 60 rows with no GraphQL data at all: 4 a pass, a different 4 each pass
        rows = rows_of(range(1, 61))
        with TemporaryDirectory() as temporary:
            tried, _, _ = self.passes(Path(temporary), rows, {}, lambda i: False, 3)
        self.assertEqual(tried, [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]])

    def test_bulk_row_failing_hold_tries_alerts_is_listed_and_retried_hourly(self):
        # Round 6: a needs_read row that fails every try, one pass every 6 minutes. After HOLD_TRIES failed tries: one
        # ALERT line and the row in UNRESOLVED_FILE; then it is tried again once every HELD_RETRY_SECONDS, never dropped.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        rows = rows_of([1])
        start = 1_700_000_000
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            tried, _, errors = self.passes(root, rows, self.proof_inputs(rows), lambda i: False, 26, start=start)
            self.assertEqual([index for index, ids in enumerate(tried) if ids], [0, 1, 2, 3, 4, 5, 15, 25])
            self.assertEqual(errors.count('ALERT'), 1)
            self.assertIn('ALERT writer credit 1 (PR 1001): not credited after 6 tries', errors)
            listed = (root / credit.UNRESOLVED_FILE).read_text().split()
            self.assertEqual(listed[:3], ['1', '1001', '8'])
            # once the row is credited, it leaves the list and the state
            tried, settled, _ = self.passes(root, rows, self.proof_inputs(rows), lambda i: True, 1,
                                            start=start + 26 * 360 + 3600)
            self.assertEqual(settled, [[1]])
            self.assertEqual((root / credit.UNRESOLVED_FILE).read_text(), '')
            self.assertEqual(json.loads((root / credit.READ_STATE_FILE).read_text())['rows'], {})
        # HOLD_SECONDS: a row whose first failed try is 25 h old is held after its next failed try, whatever its count
        rows = rows_of([3])
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / credit.READ_STATE_FILE).write_text(json.dumps({'last': 3, 'rows': {'3': {
                'pr': 1003, 'tries': 1, 'first': start - 25 * 3600, 'last': start - 7200, 'seen': start - 7200}}}))
            tried, _, errors = self.passes(root, rows, self.proof_inputs(rows), lambda i: False, 3, start=start)
            self.assertEqual(tried, [[3], [], []])
            self.assertIn('ALERT writer credit 3 (PR 1003): not credited after 2 tries over 25.0 h', errors)
            self.assertEqual((root / credit.UNRESOLVED_FILE).read_text().split()[:3], ['3', '1003', '2'])

    def test_ledger_raw_read_ends_by_its_end_and_writes_no_line(self):
        # Round 5: the raw read had its own 20 s timeout, longer than the time a row had left (25 s cap, less the REST
        # read): it ran into credit.sh's `timeout` and the caller's cap. With LEDGER_READ_UNTIL_US it ends by then on
        # its own (all of it: connect, proxy, every byte), writes no line and exits 3.
        tool = ROOT / 'tools/ledger_entry.py'
        with TemporaryDirectory() as temporary, self.silent_proxy():
            work = Path(temporary)
            (work / 'pr.json').write_text(json.dumps(dict(number=1001, merge_commit_sha='a' * 40, body='',
                                                          user={'login': 'someone'})))
            (work / 'files.json').write_text(json.dumps([{'filename': 'reductions/A.R1.lean', 'status': 'added'}]))
            env = dict(os.environ, REPO='o/r', LEDGER_FILE=str(work / 'ledger.jsonl'))
            env.pop('LEDGER_SOURCE', None)
            for budget in (1.5, 0.05):
                env['LEDGER_READ_UNTIL_US'] = str(int((time.time() + budget) * 1_000_000))
                began = time.monotonic()
                result = subprocess.run([sys.executable, '-I', str(tool), 'pr.json', 'files.json'], cwd=work, env=env,
                                        capture_output=True, timeout=10)   # (0edf78f: the 20 s read, then a line)
                self.assertEqual(result.returncode, 3, result.stderr)
                self.assertLess(time.monotonic() - began, budget + 1)
            self.assertFalse((work / 'ledger.jsonl').exists())

    def test_bulk_slow_raw_read_falls_through_before_the_cap_and_the_row_is_not_sent(self):
        # Round 5: a row with no checked local file whose raw read hangs. credit.sh gives the read an end 2 s before the
        # caller's cap; ledger_entry.py stops there with no line, and credit.sh exits 75 on its own ("read timed out")
        # before the cap: nothing is killed, nothing is sent, the row stays claimed.
        os.environ['OMA_CREDIT_BATCH'] = '1'
        runs = []
        real = credit.run_capped

        def capped(command, seconds, **options):
            began = time.monotonic()
            try:
                result = real(command, seconds, **options)
            except subprocess.TimeoutExpired:
                runs.append((command, seconds, time.monotonic() - began, 'killed', b''))
                raise
            runs.append((command, seconds, time.monotonic() - began, result.returncode, result.stdout))
            return result
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            patches, items = self.ledger_fixture(root, 'def H1 : Prop := True\n', hashes=False)
            with contextlib.ExitStack() as stack:
                for item in patches:
                    stack.enter_context(item)
                stack.enter_context(self.silent_proxy())
                stack.enter_context(patch.object(credit, 'FALLBACK_SECONDS', 5))
                stack.enter_context(patch.object(credit, 'run_capped', side_effect=capped))
                self.assertEqual(credit.process(root), (1, 0))
            self.assertEqual(self.ledger_lines(root), [])
        self.assertEqual(items, [])
        prepares = [run for run in runs if 'credit.sh' in ' '.join(map(str, run[0]))]
        self.assertEqual(len(prepares), 1)
        _, seconds, took, status, stdout = prepares[0]
        self.assertEqual(status, 75)
        self.assertIn(b'"ledger":"read timed out"', stdout)            # 0edf78f: "failed" (its `timeout` killed it)
        self.assertLess(took, seconds - 1.5)

    def test_merged_sources_keeps_only_blobs_that_hash(self):
        rows = rows_of(range(1, 6))
        inputs = {str(row['pr']).encode(): ({}, [{'filename': f"proofs/P{row['pr']}.lean", 'status': 'added'}])
                  for row in rows}
        inputs[b'1005'] = ({}, [{'filename': '../evil.lean', 'status': 'added'}])
        good = 'theorem t : True := trivial\n'
        oid = hashlib.sha1(b'blob %d\0' % len(good) + good.encode()).hexdigest()
        answers = {'s0': {'oid': oid, 'text': good, 'isBinary': False, 'isTruncated': False},
                   's1': {'oid': oid, 'text': good + ' ', 'isBinary': False, 'isTruncated': False},
                   's2': {'oid': oid, 'text': good, 'isBinary': False, 'isTruncated': True},
                   's3': None}
        seen = []

        def run(args, seconds, input, **kw):   # (round 2: merged_sources runs gh in its own process group)
            seen.append(json.loads(input))
            repo = {'nameWithOwner': 'o/r', **answers}
            return subprocess.CompletedProcess(args, 0, stdout=json.dumps({'data': {'rateLimit': {'remaining': 5000},
                                                                                   'repository': repo}}))
        with patch.dict(os.environ, REPO='o/r'), patch.object(credit, 'run_capped', side_effect=run):
            found = credit.merged_sources(rows, inputs)
        self.assertEqual(found, {b'1001': ('proofs/P1001.lean', oid, good.encode())})
        self.assertEqual(len(seen), 1)
        self.assertEqual(seen[0]['variables']['e0'], f"{rows[0]['merge']}:proofs/P1001.lean")
        self.assertNotIn('e4', seen[0]['variables'])             # an unsafe path is never asked for
        with patch.dict(os.environ, REPO='o/r'), patch.object(credit, 'run_capped', side_effect=OSError):
            self.assertEqual(credit.merged_sources(rows, inputs), {})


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
