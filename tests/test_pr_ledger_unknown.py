"""Offline unknown-path recovery: real selection SQL on SQLite, mocked writes/GitHub/site.

PostgreSQL write/trigger coverage lives in test_pr_ledger_store.py (requires a local fixture DB).
"""
from contextlib import redirect_stdout
from datetime import timedelta
import io
import json
import os
import sqlite3
import unittest
from unittest.mock import Mock, patch

from test_pr_ledger import (FakeGitHub, FakeSite, FakeStore, SweepSpeedBase, T0, ledger,
                            no_sleep, row, setUpModule, tearDownModule, view, z)


class SelectionStore(FakeStore):
    """Execute production queue predicates, with only aggregate/empty-SELECT syntax adapted for SQLite."""
    def __init__(self):
        super().__init__()
        self.sql = sqlite3.connect(':memory:')
        self.sql.executescript('''
            ATTACH DATABASE ':memory:' AS merger_handoff;
            CREATE TABLE merger_handoff.pr_ingest_pr
                (pr INTEGER PRIMARY KEY, observed_at INTEGER, sweep INTEGER, reason TEXT, head TEXT);
            CREATE TABLE merger_handoff.pr_ingest_gone
                (pr INTEGER PRIMARY KEY, observed_at INTEGER, state TEXT, released_at TEXT, retired_at TEXT);
            CREATE TABLE merger_handoff.pr_ingest_state (complete_sweep INTEGER);
            INSERT INTO merger_handoff.pr_ingest_state VALUES (0);
        ''')
        self.observation, self.rows = 0, {}

    def select(self, query):
        return self.sql.execute(query.replace('SELECT FROM', 'SELECT 1 FROM')
                                .replace('json_agg(', 'json_group_array(')).fetchall()

    def save(self, rows, refresh_merged=False):
        for r in rows:
            old = self.rows.get(r['pr'], {})
            if (r.get('gone', {}).get('state') == old.get('gone', {}).get('state') == 'MERGED'
                    and not (refresh_merged and old.get('reason') == 'unknown-paths')):
                continue
            self.observation += 1
            self.rows[r['pr']] = r
            self.sql.execute('INSERT OR REPLACE INTO merger_handoff.pr_ingest_pr VALUES (?, ?, ?, ?, ?)',
                             (r['pr'], self.observation, self.state['sweep'], r.get('reason'), r['head']))
            if r.get('gone'):
                self.sql.execute('INSERT OR REPLACE INTO merger_handoff.pr_ingest_gone VALUES (?, ?, ?, NULL, NULL)',
                                 (r['pr'], self.observation, r['gone']['state']))

    def hidden(self):
        return [dict(pr=n, reason=why) for n, why in self.select(
            f'SELECT r.pr, r.reason FROM ({ledger.LIVE_SQL}) r WHERE r.reason IS NOT NULL')]

    def __call__(self, query, **kwargs):
        if query.startswith("SELECT coalesce(json_agg(x.pr), '[]')"):
            return self.select(query)[0][0]
        if query == ledger.VANISHED_SQL:
            return self.select(query.replace('json_agg(x.pr ORDER BY x.pr)', 'json_agg(x.pr)'))[0][0]
        answer = super().__call__(query, **kwargs)
        if 'pr_ingest_page' in query or '$ledger$' in query:
            self.save(self.payload(query)['prs'], "old.reason IS DISTINCT FROM 'unknown-paths'" in query)
            self.sql.execute('UPDATE merger_handoff.pr_ingest_state SET complete_sweep = ?',
                             (self.state['complete_sweep'],))
        return answer


class UnknownRereadTest(unittest.TestCase):
    def setUp(self):
        self.switch = patch.dict(os.environ, OMA_LEDGER_UNKNOWN_PATHS='1', OMA_LEDGER_UNKNOWN_REREADS='2')
        self.switch.start()
        self.addCleanup(self.switch.stop)
        self.store, self.gh = SelectionStore(), FakeGitHub()
        self.addCleanup(self.store.sql.close)
        self.budget = ledger.LedgerBudget()

    def reread(self):
        return ledger.read_unknown('.', 'o/r', self.budget, self.gh, self.store, 'f' * 40,
                                   clock=lambda: T0, sleep=no_sleep)

    def retarget_unknown(self):
        self.gh.add(1, T0 - timedelta(hours=1), [('proofs/a.lean', 'ADDED')])
        for sweep in (1, 2):
            self.store.state['sweep'] = sweep
            ledger.sweep_page('.', 'o/r', self.budget, self.gh, self.store,
                              ledger.Pager(sleep=no_sleep), 'f' * 40, clock=lambda: T0)
            self.gh.prs[1].update(base='other', no_list=True)
        self.assertEqual(ledger.read_vanished('.', 'o/r', self.budget, self.gh, self.store, 'f' * 40,
                                              clock=lambda: T0, sleep=no_sleep), [1])
        self.assertEqual(self.store.rows[1]['gone']['state'], 'OPEN')
        self.assertEqual(self.store.hidden(), [dict(pr=1, reason='unknown-paths')])
        # The old recovery paths cannot see this record, even after another main-only listing.
        self.assertFalse(self.gh.listed(1, ('OPEN', 'CLOSED', 'MERGED')))
        self.assertEqual(json.loads(self.store(ledger.VANISHED_SQL)), [])

    def test_retarget_unknown_then_readable_list_releases_global_hold_and_reseeds(self):
        self.retarget_unknown()
        site = FakeSite(lambda: T0)
        sender = ledger.Sender(site, clock=lambda: T0)
        with patch.object(ledger, 'store_view', side_effect=lambda db: view(
                T0 - timedelta(minutes=1), hidden=self.store.hidden(), store_gen=self.store.state['store_gen'])), \
                patch.object(ledger, 'ledger_rows', return_value=[]), \
                patch.object(ledger, 'snapshot', side_effect=lambda db, prs=None:
                             (ledger.store_view(db), ledger.ledger_rows(db, prs))), \
                patch.object(ledger, 'certified_now', return_value=T0), \
                patch.object(ledger, 'main_state', return_value=dict(verified=None, merged=[])), \
                patch.object(ledger, 'bind_store'):
            self.assertEqual(sender.send(None), 'hidden')
            self.assertIsNone(site.read(['proofs/a.lean']))
            self.gh.prs[1]['no_list'] = False
            self.assertEqual(self.reread(), [1])
            self.assertEqual(self.store.hidden(), [])
            self.assertNotIn('reason', self.store.rows[1])
            self.assertEqual(self.store.rows[1]['gone']['state'], 'OPEN')
            # Retargeting clears the global unknown hold; the readable paths keep ordinary open-PR holds.
            with patch.object(ledger, 'ledger_rows', return_value=[row('proofs/a.lean', T0 - timedelta(hours=1), 1)]):
                self.assertEqual(sender.send(None), 'put')
            self.assertTrue(site.posts[-1]['seed'])
            self.assertIsNotNone(site.read(['proofs/a.lean'])['proofs/a.lean'])
        self.assertEqual(self.reread(), [])

    def test_retarget_unknown_then_closed_with_unreadable_list_releases_hold(self):
        self.retarget_unknown()
        self.gh.prs[1]['open'] = False
        self.assertEqual(self.reread(), [1])
        self.assertEqual(self.store.rows[1]['gone']['state'], 'CLOSED')
        self.assertEqual(self.store.hidden(), [])
        self.assertEqual(self.reread(), [])

    def test_retarget_unknown_then_merge_into_other_branch_releases_hold(self):
        self.retarget_unknown()
        self.gh.merge(1, T0, 'd' * 40)
        self.gh.prs[1]['no_list'] = False
        self.assertEqual(self.reread(), [1])
        self.assertEqual(self.store.rows[1]['gone']['state'], 'CLOSED')
        self.assertEqual(self.store.hidden(), [])

    def test_merged_unknown_rotates_then_recovers_final_blobs(self):
        self.retarget_unknown()
        self.gh.prs[1]['base'] = 'main'
        self.gh.merge(1, T0, 'd' * 40)
        self.assertEqual(self.reread(), [1])
        self.assertEqual(self.store.rows[1]['gone']['state'], 'MERGED')
        observed = self.store.observation
        self.assertEqual(self.reread(), [1])
        self.assertGreater(self.store.observation, observed)
        self.assertTrue(self.store.hidden())   # unreadable merged lists still require verified-main retirement
        self.gh.prs[1]['no_list'] = False
        self.assertEqual(self.reread(), [1])
        self.assertEqual(self.store.hidden(), [])
        self.assertEqual(self.store.rows[1]['head'], 'd' * 40)
        self.assertEqual(self.store.rows[1]['files'][0]['reason'], 'merged-present')
        self.assertEqual(self.reread(), [])

    def test_limit_rotation_and_live_filter_use_actual_selection_predicates(self):
        self.store.state.update(complete_sweep=1, through_at=z(T0))
        for n in range(1, 9):
            self.gh.add(n, T0 - timedelta(hours=1), [], no_list=True, base='other' if n % 2 else 'main')
            r = ledger.by_number('o/r', n, self.gh.node(n), '.', self.budget, self.gh, T0, no_sleep)
            self.store.save([r])
        self.store.sql.execute("UPDATE merger_handoff.pr_ingest_gone SET state = 'CLOSED' WHERE pr = 5")
        self.store.sql.execute("UPDATE merger_handoff.pr_ingest_gone SET released_at = 'now' WHERE pr = 7")
        self.store.sql.execute("UPDATE merger_handoff.pr_ingest_pr SET reason = 'too-many-files' WHERE pr = 6")
        self.store.sql.execute("INSERT INTO merger_handoff.pr_ingest_gone VALUES (8, 8, 'MERGED', NULL, 'now')")
        self.assertEqual(self.reread(), [1, 2])
        self.assertEqual(self.reread(), [3, 4])
        self.assertEqual(self.reread(), [1, 2])
        with patch.dict(os.environ, OMA_LEDGER_UNKNOWN_REREADS='1'):
            self.assertEqual(self.reread(), [3])

    def test_off_is_noop_even_with_invalid_config_and_bootstrap_reads_nothing(self):
        for value in ('', '0', 'true', None):
            with self.subTest(value=value), patch.dict(os.environ, OMA_LEDGER_UNKNOWN_REREADS='invalid'):
                os.environ.pop('OMA_LEDGER_UNKNOWN_PATHS', None)
                if value is not None:
                    os.environ['OMA_LEDGER_UNKNOWN_PATHS'] = value
                db, read, out = Mock(), Mock(), io.StringIO()
                with redirect_stdout(out):
                    self.assertEqual(ledger.read_unknown('.', 'o/r', self.budget, read, db, 'f' * 40), [])
                db.assert_not_called()
                read.assert_not_called()
                self.assertEqual(out.getvalue(), '')
        self.assertEqual(self.reread(), [])
        self.assertEqual(self.gh.calls, [])

    def test_default_limit_is_ten_and_reads_share_the_request_budget(self):
        self.store.state.update(complete_sweep=1, through_at=z(T0))
        for n in range(1, 13):
            self.gh.add(n, T0 - timedelta(hours=1), [], base='other', no_list=True)
            self.store.save([ledger.by_number('o/r', n, self.gh.node(n), '.', self.budget,
                                              self.gh, T0, no_sleep)])
        with patch.dict(os.environ):
            os.environ.pop('OMA_LEDGER_UNKNOWN_REREADS')
            self.assertEqual(self.reread(), list(range(1, 11)))
        before = self.store.observation
        self.budget = ledger.LedgerBudget(requests=0)
        with self.assertRaises(ledger.ingest.OverBudget):
            self.reread()
        self.assertEqual(self.store.observation, before)
        self.assertEqual(len(self.store.hidden()), 12)

    def test_throttle_and_deadline_propagate_without_releasing(self):
        self.retarget_unknown()
        for error in (ledger.ingest.Throttled('limit'), ledger.Deadline()):
            with self.subTest(error=type(error).__name__):
                self.gh.fail = lambda v: error
                with self.assertRaises(type(error)):
                    self.reread()
                self.assertTrue(self.store.hidden())

    def test_invalid_limit_and_missing_nodes_fail_without_releasing(self):
        self.retarget_unknown()
        for limit in ('0', '-1', '201', 'invalid'):
            with self.subTest(limit=limit), patch.dict(os.environ, OMA_LEDGER_UNKNOWN_REREADS=limit):
                with self.assertRaises(ValueError):
                    self.reread()
        self.gh.unreadable.add(1)
        with self.assertRaisesRegex(RuntimeError, 'unreadable by number'):
            self.reread()
        self.assertTrue(self.store.hidden())


class UnknownCycleTest(SweepSpeedBase):
    def test_reread_once_per_cycle_between_catchups_and_after_double_catchup(self):
        self.gh.prs = {1: self.gh.prs[1]}   # first cycle catches up before AND after its one-page sweep
        with patch.dict(os.environ, OMA_LEDGER_UNKNOWN_PATHS='1'), \
                patch.object(ledger, 'read_unknown', return_value=[99]) as reread:
            sender = ledger.Sender(self.site, clock=lambda: T0 + timedelta(minutes=5))
            original = sender.send
            cycle_counts = []

            def send(*args, **kwargs):
                cycle_counts.append(reread.call_count)
                self.assertIn(99, sender.dirty)
                return original(*args, **kwargs)

            with patch.object(sender, 'send', side_effect=send):
                self.run_ledger(sender=sender)
            self.assertGreater(len(cycle_counts), 3)
            self.assertEqual(cycle_counts, list(range(1, len(cycle_counts) + 1)))

    def test_off_never_calls_recovery_queue(self):
        with patch.dict(os.environ, OMA_LEDGER_UNKNOWN_PATHS='0'), \
                patch.object(ledger, 'read_unknown') as reread:
            self.run_ledger()
            reread.assert_not_called()


if __name__ == '__main__':
    unittest.main()
