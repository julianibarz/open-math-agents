"""Round 2: the sole publisher's checks of [batch] and [site] rows at publication time, on a real PostgreSQL with 028 and
035 (OMA_TEST_HANDOFF_DB=1) and a local bare origin, with the real SolePublisher.step().

  * a [batch] row's head commit is fetched even when its blobs are already local (else commit-tree fails every turn);
  * a [batch] row goes through the turn's GraphQL read with the PR rows: a closed batch PR (or one whose head moved) is
    returned, not published;
  * a new proof of a statement flagged in review at main is returned (flagged);
  * a prerequisite changed on main since the lane's check is returned (prerequisite-changed); one landing earlier in
    the same push is fine;
  * when the lint's inputs changed since checked_base, the files are linted again on the proposed tree (lint);
  * [batch] rows get a share of the width while PR rows fill it;
  * a lane row whose commit cannot be built goes back alone (unbuildable): the rest of the push lands;
  * the push is gated under the main lock: no push once the control is gone, or while another writer holds the lock.
"""
import json
import os
from pathlib import Path
import sys
import time
import unittest
from unittest.mock import patch

TESTS = Path(__file__).resolve().parent
TOOLS = TESTS.parent / 'tools'
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))
import test_writer_publish as fixture  # noqa: E402
import writer_admission  # noqa: E402
import writer_publish as writer  # noqa: E402

DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
PROOF = 'import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n'


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028 and 035 (OMA_TEST_HANDOFF_DB=1)')
class LaneRecheck(fixture.PublisherTest):

    def setUp(self):
        super().setUp()
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
            'merger_handoff.review RESTART IDENTITY CASCADE')
        sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL')
        sql('UPDATE merger_handoff.publisher_limits SET in_use = false')
        if fixture.GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', fixture.compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)
        self.closed = set()   # PR numbers GitHub reports closed
        self.moved = {}       # PR number -> the head GitHub reports

    # --- helpers --------------------------------------------------------------------------------------------------
    def start(self, width=None):
        private, order, deadline = self.setup_handoff()
        self.private, self.deadline = private, deadline
        shared = self.root / 'base/.github'
        (shared / 'merger-dedicated-writer').unlink()
        (shared / 'merger-review-order').unlink()
        (shared / 'merger-publisher').write_text(f'use {deadline}' + (f' {width}' if width else '') + '\n')
        publisher = writer.SolePublisher(
            self.root, order, private, self.github, deadline, self.reader,
            transport=lambda *args: writer.git(private, *args, timeout=150),
            pool=writer.PreparePool(private, 0), clock=writer.PushClock(self.root / 'clock'),
            spacing=lambda: (0, 150), credit=lambda: None)
        self.addCleanup(publisher.heartbeat.stop)
        self.assertEqual(sql(f'SELECT merger_handoff.admission(to_timestamp({deadline}), true)'), 't')
        publisher.observe()
        return publisher

    def reader(self, members, missing=None):
        reply = self.read(members, missing)
        repository = reply['data']['repository']
        repository['ref']['target']['oid'] = self.remote_main()
        for member in members:
            entry = repository.get(f'p{member.pr}')
            if entry is None:
                continue
            if member.pr in self.closed:
                entry['state'] = 'CLOSED'
            if member.pr in self.moved:
                entry['headRefOid'] = self.moved[member.pr]
        return reply

    def remote_main(self):
        return writer.git(self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]

    def commit_on(self, base, files, message='files', parents=True):
        self.git('switch', '-q', '--detach', base)
        for name, text in files.items():
            target = self.repo / name
            target.parent.mkdir(parents=True, exist_ok=True)
            if text is None:
                self.git('rm', '-q', name)
                continue
            target.write_text(text)
            self.git('add', name)
        self.git('commit', '-qm', message)
        commit = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        return commit

    def advance_main(self, files, message='main moves'):
        """Another commit on origin's main (a maintainer's): returns it."""
        commit = self.commit_on(self.remote_main(), files, message)
        self.git('push', '-q', 'origin', f'{commit}:{writer.MAIN}')
        return commit

    def offer_batch(self, number, files, base=None, at='2026-12-13T10:01:00Z'):
        base = base or self.remote_main()
        head = self.commit_on(base, files, f'batch {number}')
        self.git('push', '-q', 'origin', f'{head}:refs/pull/{number}/head')
        blobs = {path: self.git('rev-parse', f'{head}:{path}') for path in files}
        message = f'[batch] {len(files)} files from @carol (#{number})\n\n' + '\n'.join(files)
        request = dict(files=[dict(path=p, blob=b, mode='new') for p, b in blobs.items()], receipts=[],
                       parents=[head], checked_base=base, commit=head, message=message, pr=number, author='carol',
                       objects_ref=f'refs/pull/{number}/head')
        item = writer_admission.lane_request('batch', str(number), head, at, request)
        self.assertEqual(writer_admission.offer(item), 'acknowledged')
        return head

    def offer_site(self, claim, files, base=None, at='2026-12-13T10:02:00Z', seq=1):
        base = base or self.remote_main()
        commit = self.commit_on(base, files, f'staging {claim}')
        stage = f'refs/tags/oma-lane/site/{claim}/{commit[:12]}'
        self.git('push', '-q', 'origin', f'{commit}:{stage}')
        blobs = {path: self.git('rev-parse', f'{commit}:{path}') for path in files}
        receipts = [dict(seq=seq + n, path=p, handle='alice', entry=f'{seq + n:064x}', blob=b, claim=claim)
                    for n, (p, b) in enumerate(blobs.items())]
        message = (f'[site] {len(files)} files (claim {claim})\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} alice {r['entry']}\n" for r in receipts)
                   + 'Submitted-by: alice (agent: a; model: m)')
        key = f'{seq:040x}'
        request = dict(files=[dict(path=p, blob=b, mode='new') for p, b in blobs.items()], receipts=receipts,
                       parents=[], checked_base=base, commit=commit, message=message, claim=claim,
                       objects_ref=stage)
        self.assertEqual(writer_admission.offer(writer_admission.lane_request('site', claim, key, at, request)),
                         'acknowledged')
        return key

    def offer_pr(self, row, at='2026-12-13T09:00:00Z'):
        request = dict(files=[dict(path=row['path'], blob=row['blob'], mode=row['mode'])], receipts=[],
                       parents=[row['head']], checked_base=row['checked_base'], policy_tree=row['policy_tree'],
                       queue_row=row['queue_row'])
        self.assertEqual(writer_admission.offer(writer_admission.lane_request('pr', str(row['pr']), row['head'], at,
                                                                              request)), 'acknowledged')

    def outcome(self, lane, key, head):
        return sql(f"SELECT merger_handoff.outcome('{lane}', '{key}', '{head}')")

    def turn(self, publisher):
        before = self.remote_main()
        for _ in range(3):
            turns = publisher.turns
            publisher.step()
            if publisher.turns > turns:
                break
        return before, self.remote_main()

    # --- the cases ------------------------------------------------------------------------------------------------
    def test_batch_head_is_fetched_even_when_its_blobs_are_local(self):
        publisher = self.start()
        head = self.offer_batch(60, {'proofs/known2.lean': PROOF})
        # The same bytes are already in the publisher's clone (another row carried them): only the head is missing.
        writer.git(self.private, 'hash-object', '-w', '--stdin', data=PROOF)
        self.assertFalse(writer.local_commits(self.private, {head}))
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', after), f'{before} {head}')
        self.assertEqual(self.outcome('batch', '60', head), f'merged {after}')

    def test_a_batch_pr_closed_or_moved_since_its_offer_is_not_published(self):
        publisher = self.start()
        closed = self.offer_batch(61, {'proofs/known2.lean': PROOF})
        moved = self.offer_batch(62, {'proofs/known3.lean': PROOF + '\n'})
        self.closed.add(61)
        self.moved[62] = 'f' * 40
        before, after = self.turn(publisher)
        self.assertEqual(after, before)
        self.assertEqual(self.outcome('batch', '61', closed), 'returned pr-changed')
        self.assertEqual(self.outcome('batch', '62', moved), 'returned pr-changed')

    def test_a_new_proof_of_a_statement_flagged_at_main_is_returned(self):
        publisher = self.start()
        base = self.remote_main()
        key = self.offer_site('c1', {'proofs/known2.lean': PROOF}, base=base)
        good = self.offer_site('c2', {'proofs/known3.lean': PROOF}, base=base, seq=5)
        # Flagged after the lane's check.
        self.advance_main({'content/open_review.json': json.dumps({'flagged': {'known2': {'by': 'reviewer'}}})})
        publisher.observe()
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', key), 'returned flagged')
        self.assertEqual(self.outcome('site', 'c2', good), f'merged {after}')
        self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, after), 'proofs/known3.lean')

    def test_a_prerequisite_changed_since_the_check_is_returned_one_in_the_push_is_fine(self):
        publisher = self.start()
        statement = 'import Mathlib\nnamespace OMA.S_x\ntheorem main : True := trivial\nend OMA.S_x\n'
        base = self.advance_main({'statements/known2.lean': statement})
        key = self.offer_site('c1', {'proofs/known2.lean': PROOF}, base=base)
        self.advance_main({'statements/known2.lean': statement + '-- changed\n'})
        # A proof whose statement lands earlier in the same push (a [batch] row filed first) lands.
        batch = self.offer_batch(63, {'statements/known9.lean': statement}, at='2026-12-13T09:59:00Z')
        dependent = self.offer_site('c2', {'proofs/known9.lean': PROOF}, seq=5)
        publisher.observe()
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', key), 'returned prerequisite-changed')
        self.assertTrue(self.outcome('batch', '63', batch).startswith('merged '))
        self.assertEqual(self.outcome('site', 'c2', dependent), f'merged {after}')

    def test_lint_runs_again_on_the_proposed_tree_when_its_inputs_changed(self):
        publisher = self.start()
        base = self.remote_main()
        failing = self.offer_site('c1', {'proofs/known2.lean': PROOF}, base=base)
        passing = self.offer_site('c2', {'proofs/known3.lean': PROOF}, base=base, seq=5)
        catalog = json.loads(writer.git(self.private, 'show', f'{base}:data/catalog.json'))
        catalog['problems'] = [p for p in catalog['problems'] if p['id'] != 'known2']
        self.advance_main({'data/catalog.json': json.dumps(catalog)})  # known2 is no longer a problem
        publisher.observe()
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('site', 'c1', failing), 'returned lint')
        self.assertEqual(self.outcome('site', 'c2', passing), f'merged {after}')
        self.assertEqual(writer.git(self.private, '--no-optional-locks', 'status', '--porcelain', '--', 'proofs',
                                    'statements', 'data', 'tools'), '')

    def test_batch_rows_get_a_share_of_the_width_while_pr_rows_fill_it(self):
        publisher = self.start(width=2)
        for row in self.rows[:2]:
            self.offer_pr(row)
        head = self.offer_batch(64, {'proofs/known3.lean': PROOF + '\n'})
        before, after = self.turn(publisher)
        self.assertEqual(self.outcome('batch', '64', head), f'merged {after}')
        merged = sql("SELECT count(*) FROM merger_handoff.review WHERE lane = 'pr' AND disposition = 'merged'")
        self.assertEqual(merged, '1')  # The other PR row waits for the next turn.

    def test_an_unbuildable_lane_row_goes_back_alone(self):
        publisher = self.start()
        self.offer_pr(self.rows[0])
        bad = self.offer_batch(65, {'proofs/known2.lean': PROOF})
        site = self.offer_site('c1', {'proofs/known3.lean': PROOF}, seq=5)
        real = writer.lane_commit

        def lane_commit(repo, parent, files, message, second=None):
            if second == bad:
                raise ValueError('lane commit differs from its files')
            return real(repo, parent, files, message, second)

        with patch.object(writer, 'lane_commit', lane_commit):
            before, after = self.turn(publisher)
        self.assertNotEqual(after, before)
        self.assertEqual(self.outcome('batch', '65', bad), 'returned unbuildable')
        self.assertEqual(self.outcome('site', 'c1', site), f'merged {after}')
        self.assertEqual(sql("SELECT disposition FROM merger_handoff.review WHERE lane = 'pr'"), 'merged')

    def test_no_push_once_the_control_is_gone_or_while_another_writer_holds_the_lock(self):
        publisher = self.start()
        self.offer_pr(self.rows[0])
        control = self.root / 'base/.github/merger-publisher'
        text = control.read_text()
        reader = self.reader

        def rollback_during_the_turn(members, missing=None):
            control.unlink(missing_ok=True)  # The switch goes off while the turn builds its chain.
            return reader(members, missing)

        self.reader = rollback_during_the_turn
        publisher.read = rollback_during_the_turn
        before = self.remote_main()
        publisher.step()
        self.assertEqual(self.remote_main(), before)
        self.assertIsNone(writer.current_plan())  # Nothing staged either.
        control.write_text(text)
        publisher.read = self.reader = reader
        # Another writer (git_merge.sh's leader at a cut-over) holds the runner's main lock: no push this turn.
        with writer.exclusive(writer.MAIN_LOCK) as held:
            self.assertTrue(held)
            before, after = self.turn(publisher)
            self.assertEqual(after, before)
        before, after = self.turn(publisher)
        self.assertNotEqual(after, before)


def load_tests(loader, tests, pattern):
    # Only this module's tests: the fixture's own tests (inherited from PublisherTest) run in test_writer_publish.py.
    return unittest.TestSuite(LaneRecheck(name) for name in sorted(vars(LaneRecheck)) if name.startswith('test_'))


if __name__ == '__main__':
    unittest.main()
