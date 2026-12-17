"""Server-side batching step 3 (.github/landing-batch): one-commit landings + PR seals through the real sole publisher.

The fixture of tests/test_publisher_e2e.py (a local bare origin, the real tools/writer_admission.py CLI, migration 035 and
038 on a real PostgreSQL, SolePublisher.step in this process):
  * use: PR rows, a [batch] row and a [site] row of one turn land as ONE single-parent commit S (every file, one File:
    line each, the [site] row's Receipt:/Submitted-by: lines, Published-by last), then ceil(P/SEAL_PARENTS) seals (S's
    tree exactly, parents [previous, heads]); the store credits every member with S; the journal names S and the seals.
  * a pull request with another undecided row (a [batch] row of the same number waiting) is not sealed until it lands.
  * shadow: the chain is pushed exactly as with the switch off; the landing is built beside it, compared, never pushed.
  * use on a store without 038 (rolled back) is shadow; the rollback restores 035's stage() and refuses while staged.
And without a database: the lanes' readers of a [land] commit (tools/batch_lib.sh land_files_of, tools/site_batch.sh
site_commits, tools/land_audit.py), the credit reader of a seal (tools/credit_retries.py landed_by_seal), the journal.

Needs PG* for an empty database with 028, 035 and 038 applied and OMA_TEST_HANDOFF_DB=1 for the store cases.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock
from unittest.mock import patch
import uuid

TESTS = Path(__file__).resolve().parent
TOOLS = TESTS.parent / 'tools'
MIGRATIONS = TESTS.parent / 'supabase/pending-review'
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))
import test_writer_publish as fixture  # noqa: E402
import test_publisher_e2e_lanes as producers  # noqa: E402
import writer_admission  # noqa: E402
import writer_publish as writer  # noqa: E402
import credit_retries  # noqa: E402
import group_receipt  # noqa: E402

DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
CLI = TOOLS / 'writer_admission.py'
ENTRY = 'e1' * 32


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


def psql_file(path):
    return subprocess.run(['psql', '-Xq', '-1', '-v', 'ON_ERROR_STOP=1', '-f', str(path)], capture_output=True,
                          text=True, timeout=60)


class Lanes(fixture.PublisherTest):
    """Repository helpers shared by the store cases."""

    def cli(self, *args, check=True):
        result = subprocess.run([sys.executable, '-I', CLI, *map(str, args)], capture_output=True, text=True,
                                timeout=60)
        if check:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def request(self, name, **fields):
        path = self.root / f'{name}.json'
        path.write_text(json.dumps(fields))
        return path

    def commit_files(self, files, message='lane files'):
        self.git('switch', '-q', '--detach', self.main)
        for name, text in files.items():
            (self.repo / name).parent.mkdir(exist_ok=True)
            (self.repo / name).write_text(text)
            self.git('add', name)
        self.git('commit', '-qm', message)
        commit = self.git('rev-parse', 'HEAD')
        blobs = {name: self.git('rev-parse', f'{commit}:{name}') for name in files}
        self.git('switch', '-q', 'main')
        return commit, blobs

    def proof(self, n):
        return f'import Example\n\ntheorem OMA.solution{n} : True := by\n  trivial\n'

    def batch_offer(self, number, files, author='carol', at='2026-12-13T10:01:00Z'):
        head, blobs = self.commit_files(files, f'batch head {number}')
        self.git('push', '-q', 'origin', f'{head}:refs/pull/{number}/head')
        message = f'[batch] {len(files)} files from @{author} (#{number})\n\n' + '\n'.join(files)
        request = self.request(f'batch{number}', files=[dict(path=p, blob=b, mode='new') for p, b in blobs.items()],
                               receipts=[], parents=[head], checked_base=self.main, commit=head, message=message,
                               pr=number, author=author, objects_ref=f'refs/pull/{number}/head')
        self.assertEqual(self.cli('offer-lane', 'batch', number, head, at, request), 'acknowledged')
        return head, blobs

    def site_offer(self, claim, at, files, seq):
        commit, blobs = self.commit_files(files, f'[site] {len(files)} files (claim {claim})')
        stage = f'refs/tags/oma-lane/site/{claim}/{commit[:12]}'
        self.git('push', '-q', 'origin', f'{commit}:{stage}')
        receipts = [dict(seq=s, path=p, handle='alice', entry=ENTRY, blob=blobs[p], claim=claim)
                    for p, s in zip(files, seq)]
        message = (f'[site] {len(files)} files (claim {claim})\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} {r['handle']} {r['entry']}\n" for r in receipts)
                   + 'Submitted-by: alice (agent: a; model: m)\n')
        key = uuid.uuid4().hex[:40].ljust(40, '0')
        request = self.request(f'site-{claim}', files=[dict(path=p, blob=b, mode='new', checker='stock')
                                                       for p, b in blobs.items()],
                               receipts=receipts, parents=[], checked_base=self.main, commit=commit,
                               message=message.rstrip('\n'), claim=claim, objects_ref=stage)
        self.assertEqual(self.cli('offer-lane', 'site', claim, key, at, request), 'acknowledged')
        return key, blobs

    def pr_offer(self, row, created_at):
        """tools/publisher_offer.sh in a review slot (tests/test_publisher_e2e.py slot_offer), one key per PR."""
        slot = self.root / 'slot'
        name = f"{100 + row['pr']}.1"
        (slot / 'review-rows').mkdir(parents=True, exist_ok=True)
        (slot / 'review-rows' / name).write_text(row['queue_row'] + '\n')
        (slot / 'pr.json').write_text(json.dumps(dict(created_at=created_at, draft=False)))
        tool = slot / 'admission.py'
        inspect = dict(pr=row['pr'], head=row['head'], checked_base=row['checked_base'],
                       policy_tree=row['policy_tree'], blob=row['blob'], path=row['path'], mode=row['mode'],
                       queue_row=row['queue_row'])
        tool.write_text('import os, sys\n'
                        'if sys.argv[1] == "inspect":\n'
                        f'    print({json.dumps(json.dumps(inspect))})\n'
                        'else:\n'
                        f'    os.execv(sys.executable, [sys.executable, "-I", {str(CLI)!r}, *sys.argv[1:]])\n')
        env = dict(os.environ, PR=str(row['pr']), HEAD_SHA=row['head'], FPATH=row['path'], MODE=row['mode'],
                   RELINT='relint.json', OMA_ORDER_ROW=str(slot / 'review-rows' / name),
                   OMA_WRITER_TURN=str(slot / 'writer-turns' / name), PUBLISHER_ADMISSION_TOOL=str(tool))
        result = subprocess.run(['bash', '-c', 'source "$1" && publisher_offer', '_', TOOLS / 'publisher_offer.sh'],
                                cwd=slot, env=env, capture_output=True, text=True, timeout=60)
        self.assertIn('publisher offer: acknowledged', result.stdout, result.stdout + result.stderr)

    def read(self, members, missing=None):
        reply = super().read(members, missing)
        reply['data']['repository']['ref']['target']['oid'] = writer.git(
            self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]
        return reply

    def remote_main(self):
        return writer.remote_tips(self.private)[writer.MAIN]

    def first_parents(self, since):
        """[(commit, [parents], message)] newest first, since..main on origin."""
        out = writer.git(self.private, 'log', '--first-parent', '--format=%H %P%x1f%B%x1e', f'{since}..{self.remote_main()}')
        commits = []
        for record in filter(str.strip, out.split('\x1e')):
            ids, message = record.strip('\n').split('\x1f', 1)
            commit, *parents = ids.split()
            commits.append((commit, parents, message))
        return commits

    def ancestor(self, commit, of):
        return subprocess.run(['git', '-C', str(self.private), 'merge-base', '--is-ancestor', commit, of]).returncode == 0

    def start(self, mode=None):
        private, order, deadline = self.setup_handoff()
        self.private = private
        shared = self.root / 'base/.github'
        (shared / 'merger-dedicated-writer').unlink()
        (shared / 'merger-review-order').unlink()
        (shared / 'merger-publisher').write_text(f'use {deadline}\n')
        if mode:
            (shared / 'landing-batch').write_text(f'{mode} {deadline}\n')
        publisher = writer.SolePublisher(
            self.root, order, private, self.github, deadline, self.read,
            transport=lambda *args: writer.git(private, *args, timeout=150),
            pool=writer.PreparePool(private, 0), clock=writer.PushClock(self.root / 'clock'),
            spacing=lambda: (0, 150), credit=lambda: None)
        publisher.heartbeat.open(deadline)
        for _ in range(100):
            if sql('SELECT admit_until > now() FROM merger_handoff.publisher') == 't':
                break
            time.sleep(0.05)
        self.addCleanup(publisher.heartbeat.stop)
        return publisher

    def step(self, publisher):
        for _ in range(3):
            turns = publisher.turns
            publisher.step()
            if publisher.turns > turns:
                return
        self.fail('the publisher made no turn')


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028, 035 and 038 (OMA_TEST_HANDOFF_DB=1)')
class LandingBatchEndToEnd(Lanes):

    def setUp(self):
        super().setUp()
        if sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '038'") != '1':
            result = psql_file(MIGRATIONS / '038_landing_batch.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
            'merger_handoff.review RESTART IDENTITY CASCADE')
        sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL')
        sql('UPDATE merger_handoff.publisher_limits SET in_use = false')
        if fixture.GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', fixture.compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)

    def test_mixed_turn_lands_one_commit_then_seals(self):
        publisher = self.start('use')
        for minute, row in enumerate(self.rows):
            self.pr_offer(row, f'2026-12-13T10:0{minute}:00Z')
        batch_head, batch_blobs = self.batch_offer(50, {'proofs/batchA.lean': self.proof('A'),
                                                        'proofs/batchB.lean': self.proof('B')})
        key, site_blobs = self.site_offer('c1', '2026-12-13T10:05:00Z', {'proofs/site1.lean': self.proof(1)}, [11])
        before = self.remote_main()
        publisher.observe()
        with patch.object(writer, 'SEAL_PARENTS', 3):   # 4 pull requests (3 PR rows, the [batch] one): 2 seals
            self.step(publisher)
        commits = self.first_parents(before)
        self.assertEqual(len(commits), 3, [c[2].splitlines()[0] for c in commits])
        (seal2, seal2_parents, seal2_message), (seal1, seal1_parents, _), (landing, landing_parents, message) = commits
        # ONE content commit: one parent, every file of the turn, the File: lines, the [site] row's lines, Published-by.
        self.assertEqual(landing_parents, [before])
        lines = message.rstrip('\n').split('\n')
        self.assertEqual(lines[0], '[land] 6 files (claim c1)')
        files = [line.split() for line in lines if line.startswith('File: ')]
        self.assertEqual(sorted((f[2], f[3], f[4], f[5]) for f in files), sorted(
            [(r['path'], r['blob'], '-', f"pr#{r['pr']}") for r in self.rows]
            + [(p, b, '@carol', 'pr#50') for p, b in batch_blobs.items()]
            + [('proofs/site1.lean', site_blobs['proofs/site1.lean'], '@alice', 'site#11')]))
        self.assertIn(f'Receipt: 11 proofs/site1.lean alice {ENTRY}', lines)
        self.assertEqual(lines[-2:], ['Submitted-by: alice (agent: a; model: m)', writer.PUBLISHED_BY])
        changed = writer.git(self.private, 'diff-tree', '-r', '--name-only', before, landing).split()
        self.assertEqual(sorted(changed), sorted([r['path'] for r in self.rows] + list(batch_blobs)
                                                 + ['proofs/site1.lean']))
        # Seals: S's tree exactly, [previous, heads...]; every pull request head is now an ancestor of main.
        tree = writer.git(self.private, 'rev-parse', f'{landing}^{{tree}}')
        for seal in (seal1, seal2):
            self.assertEqual(writer.git(self.private, 'rev-parse', f'{seal}^{{tree}}'), tree)
        heads = [r['head'] for r in self.rows] + [batch_head]
        self.assertEqual(seal1_parents, [landing, *heads[:3]])
        self.assertEqual(seal2_parents, [seal1, heads[3]])
        self.assertTrue(seal2_message.startswith(f'[seal] 1 pull requests landed in {landing}\n\nSealed: #50 '))
        for head in heads:
            self.assertTrue(self.ancestor(head, seal2))
        self.assertTrue(publisher.landing_stats['last']['same_tree'])
        self.assertEqual(json.loads((self.root / 'publisher-status.json').read_text())['landing_batch']['seals'], 2)
        # The store: every member credited with S; the lanes' answers name S.
        self.assertEqual(sql('SELECT count(*) || \' \' || count(DISTINCT merge) || \' \' || min(merge) '
                             'FROM merger_handoff.credit'), f'5 1 {landing}')
        self.assertEqual(self.cli('wait', 'batch', 50, batch_head, 0), f'merged {landing}')
        self.assertEqual(self.cli('wait', 'site', 'c1', key, 0), f'merged 11={landing}')
        self.assertEqual(sql(f"SELECT landing || ' ' || state FROM merger_handoff.publisher_landings("
                             f"ARRAY['{landing}'])"), f'{landing} confirmed')
        token = uuid.uuid4()
        claimed = sql(f"SELECT pr || ' ' || merge FROM merger_handoff.claim_credit('{token}', 10) ORDER BY pr")
        self.assertEqual(claimed.splitlines(), [f"{r['pr']} {landing}" for r in self.rows])
        self.assertEqual(self.cli('settle-items', 'batch', landing, '50', 'proofs/batchA.lean'), 'partial')
        # The journal: ONE lane receipt naming S and the seals; no PR credit request (the store's queue is the record).
        journal = writer.remote_tips(self.private)[writer.JOURNAL]
        writer.fetch_refs(self.private, [writer.JOURNAL], depth=2)
        receipt = json.loads(writer.git(self.private, 'show', f'{journal}:group.json'))
        self.assertEqual((receipt['version'], receipt['landing'], receipt['seals'], receipt['tip']),
                         (2, landing, [seal1, seal2], seal2))
        self.assertEqual([e[0] for e in receipt['lanes']], ['pr', 'pr', 'pr', 'batch', 'site'])
        self.assertEqual(group_receipt.read_receipt(str(self.private), journal), [])
        # Filed-early evidence: the statements and reductions S landed (none here), recorded without error.
        self.assertEqual(writer.record_publications(self.root, self.private, dict(members=[dict(merge=landing)])), [])

    def test_a_pull_request_with_an_undecided_sibling_is_sealed_only_with_its_last_row(self):
        publisher = self.start('use')
        # PR #2: a PR row (proofs/known2.lean) and, filed later, a [batch] row of the same pull request (its other
        # file): one revision of a pull request per plan, so the [batch] row waits for the next turn.
        known = 'import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n'
        head, blobs = self.commit_files({'proofs/known2.lean': known, 'proofs/split3.lean': self.proof('s3')},
                                        'split head')
        self.git('push', '-q', '-f', 'origin', f'{head}:refs/pull/2/head')
        row = dict(self.rows[1], head=head, blob=blobs['proofs/known2.lean'])
        row['queue_row'] = f"102\t{head}\t1\turl\ttime\tsuccess\tcheck-proof #2"
        self.pr_offer(row, '2026-12-13T10:00:00Z')
        message = '[batch] 1 files from @dave (#2)\n\nproofs/split3.lean'
        request = self.request('split', files=[dict(path='proofs/split3.lean', blob=blobs['proofs/split3.lean'],
                                                    mode='new')], receipts=[], parents=[head], checked_base=self.main,
                               commit=head, message=message, pr=2, author='dave', objects_ref='refs/pull/2/head')
        self.assertEqual(self.cli('offer-lane', 'batch', 2, head, '2026-12-13T10:01:00Z', request), 'acknowledged')
        before = self.remote_main()
        publisher.observe()
        self.step(publisher)
        commits = self.first_parents(before)
        self.assertEqual(len(commits), 1, [c[2] for c in commits])
        first, parents, text = commits[0]
        self.assertEqual((parents, text.splitlines()[0]), ([before], '[land] 1 files (rows 1..1)'))
        self.assertFalse(self.ancestor(head, first))   # not sealed: #2 still has an undecided row (GitHub: open)
        self.assertEqual(publisher.landing_stats['last']['seals'], 0)
        # The next turn lands the [batch] row: #2 has nothing undecided left, so it is sealed now.
        self.step(publisher)
        commits = self.first_parents(first)
        self.assertEqual(len(commits), 2)
        (seal, seal_parents, _), (second, second_parents, text) = commits
        self.assertEqual((second_parents, text.splitlines()[0]), ([first], '[land] 1 files (rows 2..2)'))
        self.assertIn(f"File: 2 proofs/split3.lean {blobs['proofs/split3.lean']} @dave pr#2", text.splitlines())
        self.assertEqual(seal_parents, [second, head])
        self.assertTrue(self.ancestor(head, seal))
        self.assertEqual(self.cli('wait', 'batch', 2, head, 0), f'merged {second}')

    def test_shadow_builds_the_landing_and_pushes_the_chain(self):
        publisher = self.start('shadow')
        self.pr_offer(self.rows[0], '2026-12-13T10:00:00Z')
        batch_head, _ = self.batch_offer(50, {'proofs/batchA.lean': self.proof('A')})
        before = self.remote_main()
        publisher.observe()
        self.step(publisher)
        commits = self.first_parents(before)
        # Exactly the chain: the PR's 2-parent merge, then the [batch] 2-parent commit; no [land], no [seal].
        self.assertEqual([len(parents) for _, parents, _ in commits], [2, 2])
        self.assertEqual(commits[1][1], [before, self.rows[0]['head']])
        self.assertEqual(commits[0][1], [commits[1][0], batch_head])
        self.assertFalse(any(m.startswith(('[land]', '[seal]')) for _, _, m in commits))
        self.assertEqual(publisher.landing_stats.get('shadow_same'), 1)
        self.assertEqual(publisher.landing_stats['last'], dict(mode='shadow', files=2, seals=1, sealed=2,
                                                               same_tree=True))
        self.assertEqual(sql('SELECT count(DISTINCT merge) FROM merger_handoff.credit'), '2')

    def test_use_without_038_is_shadow_and_the_rollback_restores_035(self):
        before_def = sql("SELECT md5(pg_get_functiondef('merger_handoff.stage(jsonb,integer)'::regprocedure))")
        # The rollback refuses while an attempt is staged.
        sql("INSERT INTO merger_handoff.attempt (main_before, main_after, journal_after, owner_before, owner_after, "
            f"members) VALUES ('{'1' * 40}', '{'2' * 40}', '{'3' * 40}', '{'4' * 40}', '{'5' * 40}', '[]')")
        refused = psql_file(MIGRATIONS / '038_landing_batch_rollback.sql')
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn('038 rollback refused', refused.stderr)
        sql('DELETE FROM merger_handoff.attempt')
        for _ in range(2):   # (idempotent)
            result = psql_file(MIGRATIONS / '038_landing_batch_rollback.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        self.addCleanup(psql_file, MIGRATIONS / '038_landing_batch.sql')
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '038'"), '0')
        after_def = sql("SELECT md5(pg_get_functiondef('merger_handoff.stage(jsonb,integer)'::regprocedure))")
        self.assertNotEqual(before_def, after_def)
        # 035's own stage() again: a landing plan (members sharing S, main_after a seal) is refused.
        publisher = self.start('use')
        self.pr_offer(self.rows[0], '2026-12-13T10:00:00Z')
        before = self.remote_main()
        publisher.observe()
        self.step(publisher)
        commits = self.first_parents(before)
        self.assertEqual([len(parents) for _, parents, _ in commits], [2])   # the chain: use without 038 is shadow
        self.assertEqual(publisher.landing_stats.get('shadow_same'), 1)
        # Applied again (twice: idempotent), 038's stage() is back.
        for _ in range(2):
            result = psql_file(MIGRATIONS / '038_landing_batch.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(sql("SELECT md5(pg_get_functiondef('merger_handoff.stage(jsonb,integer)'::regprocedure))"),
                         before_def)


@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028, 035 and 038 (OMA_TEST_HANDOFF_DB=1)')
class LaneProducersThroughOneCommit(producers.LaneProducersEndToEnd):
    """tests/test_publisher_e2e_lanes.py's real producers (tools/batch_pr.sh, tools/site_batch.sh) with the switch on:
    the [batch] lane reads, credits and settles exactly ITS files of the [land] commit (its File: lines), the [site] lane
    reports and settles its receipts at S, and GitHub's view (the head an ancestor of main) comes from the seal."""

    def setUp(self):
        super().setUp()
        if sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '038'") != '1':
            result = psql_file(MIGRATIONS / '038_landing_batch.sql')
            self.assertEqual(result.returncode, 0, result.stderr)
        (self.repo / writer.LANDING_CONTROL).write_text(f'use {producers.FAR}\n')
        shutil.copy(self.repo / writer.LANDING_CONTROL, self.private / writer.LANDING_CONTROL)

    def test_batch_and_site_producers_land_in_one_commit(self):
        self.git('switch', '-q', '--detach', self.main)
        for name, text in (('statements/new.lean', 'new statement\n'), ('proofs/new.lean', 'proof of new\n'),
                           ('proofs/s2.lean', 'proof of s2\n'), ('proofs/orphan.lean', 'orphan\n')):
            (self.repo / name).parent.mkdir(exist_ok=True)
            (self.repo / name).write_text(text)
            self.git('add', name)
        self.git('commit', '-qm', 'batch')
        head = self.git('rev-parse', 'HEAD')
        self.git('switch', '-q', 'main')
        self.git('push', '-q', 'origin', f'{head}:refs/pull/50/head')
        self.open_prs[50] = head
        (self.fx / 'pr.json').write_text(json.dumps(dict(
            number=50, state='open', title='[batch] three files', user=dict(login='carol'), base=dict(ref='main'),
            head=dict(sha=head), html_url='https://github.com/o/r/pull/50', created_at='2026-12-01T00:00:00Z',
            body='')))
        with writer_admission.persistent():
            publisher = writer.SolePublisher(
                self.root, self.order, self.private, self.github, producers.FAR, self.read,
                transport=lambda *args: writer.git(self.private, *args, timeout=150),
                pool=writer.PreparePool(self.private, 0), clock=writer.PushClock(self.root / 'clock'),
                spacing=lambda: (0, 150), credit=lambda: None)
            publisher.step()
            before = self.remote_main()
            env = dict(self.env, WS=str(self.workspace('ws')), BC=str(self.fx / 'bc'))
            batch = self.lane([str(self.lane_root / 'tools/batch_pr.sh'), '50'], env, str(self.fx / 'batch.err'))
            rc = self.publish_while(publisher, batch)
            err = (self.fx / 'batch.err').read_text()
            self.assertEqual(rc, 0, err[-3000:])
            seal = self.remote_main()
            landing, *heads = writer.git(self.private, 'log', '-1', '--format=%P', seal).split()
            self.assertEqual(heads, [head])
            self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', landing).split(), [before])
            self.assertEqual(writer.git(self.private, 'diff-tree', '-r', '--name-only', before, landing).split(),
                             ['proofs/new.lean', 'proofs/s2.lean', 'statements/new.lean'])
            subject = writer.git(self.private, 'log', '-1', '--format=%s', landing)
            self.assertEqual(subject, '[land] 3 files (rows 1..1)')
            self.assertEqual(sql("SELECT r.disposition || ' ' || c.merge FROM merger_handoff.review r "
                                 "JOIN merger_handoff.credit c ON c.review_id = r.id WHERE r.lane = 'batch'"),
                             f'merged {landing}')
            credits = sorted((self.fx / 'credits.log').read_text().splitlines())
            self.assertEqual(credits, [f'50 proofs/s2.lean {landing}', f'50 statements/new.lean {landing}'])
            self.assertIn(landing, json.loads((self.fx / 'comment.json').read_text())['body'])
            self.assertEqual(sql("SELECT array_to_string(ARRAY(SELECT unnest(c.settled_paths) ORDER BY 1), ',') "
                                 "|| ' ' || (c.acknowledged_at IS NOT NULL)::text FROM merger_handoff.credit c "
                                 "JOIN merger_handoff.review r ON r.id = c.review_id WHERE r.lane = 'batch'"),
                             'proofs/s2.lean,statements/new.lean false')

            # A [site] claim lands in the next [land] commit (no pull request: nothing sealed).
            port = producers.free_port()
            site = self.fx / 'site'
            site.mkdir()
            mock_site = subprocess.Popen([sys.executable, '-I', TESTS / 'mock_site.py', str(port)],
                                         env=dict(os.environ, MOCK_SITE=str(site)))
            self.addCleanup(mock_site.wait)
            self.addCleanup(mock_site.kill)
            for _ in range(50):
                try:
                    producers.socket.create_connection(('127.0.0.1', port), 0.2).close()
                    break
                except OSError:
                    time.sleep(0.1)
            (site / 'live').write_text('true\n')
            (self.fx / 'search.json').write_text('{"total_count": 0, "incomplete_results": false, "items": []}')
            receipts = []
            for seq, path, handle, content in ((1, 'statements/n1.lean', 'alice', 'n1-statement'),
                                               (3, 'proofs/old.lean', 'bob', 'proof-of-old')):
                blob = subprocess.run(['git', 'hash-object', '--stdin'], input=content, capture_output=True,
                                      text=True, check=True).stdout.strip()
                entry = producers.hashlib.sha256(f'receipt {seq} {handle} {path} {content}'.encode()).hexdigest()
                receipts.append(dict(
                    seq=seq, path=path, gitBlob=blob, sha256=producers.hashlib.sha256(content.encode()).hexdigest(),
                    content=content, handle=handle, receivedAt=time.strftime(
                        '%Y-%m-%dT%H:%M:%S.000Z', time.gmtime(time.time() - 3600)), submission=f's{seq}',
                    group=[seq], agent='test-agent', model='test-model', entryHash=entry, claims=[]))
            (site / 'claim.json').write_text(json.dumps(receipts))
            before = self.remote_main()
            env = dict(self.env, WS=str(self.workspace('ws-site', sparse=False)), BC=str(self.fx / 'bc-site'),
                       OMA_SITE=f'http://127.0.0.1:{port}', SITE_OIDC='test-oidc', MOCK_SITE=str(site),
                       SITE_SEARCH='1')
            run = self.lane([str(self.lane_root / 'tools/site_batch.sh')], env, str(self.fx / 'site.err'))
            rc = self.publish_while(publisher, run)
            err = (self.fx / 'site.err').read_text()
            self.assertIn(rc, (0, 6), err[-3000:])
            landed = self.remote_main()
            self.assertEqual(writer.git(self.private, 'log', '-1', '--format=%P', landed).split(), [before])
            body = writer.git(self.private, 'log', '-1', '--format=%an|%B', landed)
            self.assertTrue(body.startswith('github-actions[bot]|[land] 2 files (claim c'), body)
            self.assertEqual(body.count('Receipt: '), 2, body)
            self.assertEqual(body.count('File: '), 2, body)
            reports = [json.loads(line) for line in (site / 'reports.log').read_text().splitlines()]
            self.assertEqual(sorted((r['seq'], r['outcome'], r.get('sha')) for r in reports),
                             [(1, 'landed', landed), (3, 'landed', landed)])
            self.assertEqual(sql("SELECT array_to_string(ARRAY(SELECT unnest(c.settled_paths) ORDER BY 1), ',') "
                                 "|| ' ' || (c.acknowledged_at IS NOT NULL)::text FROM merger_handoff.credit c "
                                 "JOIN merger_handoff.review r ON r.id = c.review_id WHERE r.lane = 'site' "
                                 "ORDER BY 1").split('\n'),
                             ['proofs/old.lean true', 'statements/n1.lean true'])
            pushed = writer.git(self.private, 'log', '--first-parent', '--format=%s', f'{self.main}..{landed}')
            self.assertEqual([line.split(' ')[0] for line in pushed.splitlines()], ['[land]', '[seal]', '[land]'])
            publisher.heartbeat.stop()


class LandingReaders(Lanes):
    """The readers of a [land] commit and its seals, without a database."""

    def land_commit(self, rows_message):
        tree = self.git('rev-parse', f'{self.main}^{{tree}}')
        files = {'proofs/a.lean': self.proof('a'), 'proofs/b.lean': self.proof('b'), 'proofs/c.lean': self.proof('c')}
        head, blobs = self.commit_files(files)
        landing_tree = self.git('rev-parse', f'{head}^{{tree}}')
        self.assertNotEqual(tree, landing_tree)
        message = rows_message(blobs)
        landing = self.git('commit-tree', landing_tree, '-p', self.main, '-F', '-', data=message)
        return landing, blobs

    def test_batch_lane_reads_only_its_own_files_of_a_landing(self):
        landing, blobs = self.land_commit(lambda b: (
            '[land] 3 files (claim c1)\n\n'
            f"File: 4 proofs/a.lean {b['proofs/a.lean']} @carol pr#50\n"
            f"File: 4 proofs/b.lean {b['proofs/b.lean']} @carol pr#50\n"
            f"File: 5 proofs/c.lean {b['proofs/c.lean']} @alice site#11\n"
            f'Receipt: 11 proofs/c.lean alice {ENTRY}\n{writer.PUBLISHED_BY}\n'))
        lib = TOOLS / 'batch_lib.sh'

        def files_of(commit, number):
            return subprocess.run(['bash', '-c', 'source "$1" && land_files_of "$2" "$3" "$4"', '_', lib,
                                   self.repo, commit, str(number)], capture_output=True, text=True)
        got = files_of(landing, 50)
        self.assertEqual((got.returncode, got.stdout), (0, 'A\tproofs/a.lean\nA\tproofs/b.lean\n'))
        self.assertEqual(files_of(landing, 51).stdout, '')
        self.assertNotEqual(files_of(self.main, 50).returncode, 0)   # (not a [land] commit: the caller's diff)
        # The [site] lane's sweep finds the receipt's landing by its subject (tools/site_batch.sh site_commits).
        script = (TOOLS / 'site_batch.sh').read_text()
        pattern = re.search(r"\$7 ~ /(\^\\\[\(site\|land\)\\\][^/]*)/", script)
        self.assertIsNotNone(pattern)
        awk = subprocess.run(['awk', f'$0 ~ /{pattern[1]}/ {{ print "yes" }}'], input='[land] 3 files (claim c1)\n',
                             capture_output=True, text=True)
        self.assertEqual(awk.stdout, 'yes\n')
        # The land audit takes a [land] commit's Land-audit: lines (one parent, the bot's), as a [site] commit's.
        import land_audit
        self.assertTrue(land_audit.LAND_SUBJECT.fullmatch('[land] 3 files (claim c1)'))
        self.assertTrue(land_audit.LAND_SUBJECT.fullmatch('[land] 1 files (rows 4..9)'))

    def test_credit_reads_the_landing_through_its_seal(self):
        repo, landing, seal, head, tree = 'o/r', 'a' * 40, 'b' * 40, 'c' * 40, 'd' * 40
        number = b'17'
        row = dict(number=17, merged=True, mergedAt='2026-12-13T10:00:00Z', createdAt='2026-12-13T09:00:00Z',
                   baseRefName='main', mergeCommit={'oid': seal}, url=f'https://github.com/{repo}/pull/17',
                   author={'__typename': 'User', 'login': 'author'}, body='', changedFiles=1, headRefOid=head,
                   files={'totalCount': 1, 'nodes': [{'path': 'proofs/x.lean', 'changeType': 'ADDED'}]})
        first = dict(data=dict(rateLimit=dict(remaining=4000), repository=dict(nameWithOwner=repo, p17=row)))

        def second(headline='[land] 3 files (rows 1..3)', parents=1, seal_tree=tree, seal_parents=(landing, head)):
            return dict(data=dict(rateLimit=dict(remaining=4000), repository=dict(
                nameWithOwner=repo, m0=dict(tree=dict(oid=seal_tree), parents=dict(nodes=[dict(oid=p) for p in seal_parents])),
                s0=dict(messageHeadline=headline, tree=dict(oid=tree), parents=dict(totalCount=parents)))))
        with mock.patch.dict(os.environ, REPO=repo), mock.patch.object(credit_retries.subprocess, 'run') as gh:
            gh.side_effect = [mock.Mock(stdout=json.dumps(first)), mock.Mock(stdout=json.dumps(second()))]
            entries = credit_retries.batch_inputs([number], exact={number: (head, landing)})
            self.assertEqual(entries[number][0]['merge_commit_sha'], landing)
            self.assertEqual(entries[number][1], [{'filename': 'proofs/x.lean', 'status': 'added'}])
            asked = json.loads(gh.call_args.kwargs['input'])
            self.assertEqual((asked['variables']['m0'], asked['variables']['s0']), (seal, landing))
            for bad in (second(headline='[site] 1 files (claim c1)'), second(parents=2), second(seal_tree='e' * 40),
                        second(seal_parents=(landing,))):
                gh.side_effect = [mock.Mock(stdout=json.dumps(first)), mock.Mock(stdout=json.dumps(bad))]
                self.assertEqual(credit_retries.batch_inputs([number], exact={number: (head, landing)}), {})
            # Another head: no second read at all.
            gh.side_effect = [mock.Mock(stdout=json.dumps(first))]
            self.assertEqual(credit_retries.batch_inputs([number], exact={number: ('f' * 40, landing)}), {})

    def test_credit_sh_credits_the_landing_a_seal_merged(self):
        """tools/credit.sh with the store's merge (CREDIT_EXPECT_MERGE = S) when GitHub names the seal: S is credited (the
        file read at S), only for a one-parent "[land]" commit whose tree is the seal's, the head a parent of the seal."""
        landing, seal, head, tree = 'a' * 40, 'b' * 40, 'c' * 40, 'd' * 40
        stub = self.root / 'stub'
        stub.mkdir()
        pr = dict(number=17, merged=True, base=dict(ref='main'), head=dict(sha=head), merge_commit_sha=seal,
                  changed_files=1, user=dict(login='author'), html_url='https://github.com/o/r/pull/17', body='',
                  created_at='2026-12-13T09:00:00Z', merged_at='2026-12-13T10:00:00Z')
        (stub / 'pr.json').write_text(json.dumps(pr))
        (stub / 'seal.json').write_text(json.dumps(dict(sha=seal, tree=dict(sha=tree), message='[seal] 1 pull requests',
                                                        parents=[dict(sha=landing), dict(sha=head)])))
        (stub / 'files.json').write_text(json.dumps([dict(filename='proofs/x.lean', status='added')]))
        (stub / 'gh').write_text('#!/bin/bash\nd=$(dirname "$0")\ncase "$2" in\n'
                                 '  repos/o/r/pulls/17) cat "$d/pr.json" ;;\n'
                                 '  repos/o/r/pulls/17/files) cat "$d/files.json" ;;\n'
                                 f'  repos/o/r/git/commits/{seal}) cat "$d/seal.json" ;;\n'
                                 f'  repos/o/r/git/commits/{landing}) cat "$d/landing.json" ;;\n'
                                 '  *) echo "{}" ;;\nesac\n')
        (stub / 'gh').chmod(0o755)

        def credit(message, parents=1, landing_tree=tree):
            (stub / 'landing.json').write_text(json.dumps(dict(sha=landing, tree=dict(sha=landing_tree), message=message,
                                                               parents=[dict(sha='e' * 40)] * parents)))
            work = Path(tempfile.mkdtemp(dir=self.root))
            prepared = work / 'item.json'
            env = {k: v for k, v in os.environ.items() if not k.startswith(('CREDIT_', 'LEDGER_', 'ACTIONS_'))}
            env.update(PATH=f"{stub}:{os.environ['PATH']}", REPO='o/r', OMA_CREDIT_BATCH='1', CREDIT_PREPARE=str(prepared),
                       CREDIT_EXPECT_HEAD=head, CREDIT_EXPECT_MERGE=landing, CREDIT_RETRY_FILE=os.devnull)
            result = subprocess.run(['bash', TOOLS / 'credit.sh', '17'], cwd=work, env=env, capture_output=True,
                                    text=True, timeout=60)
            return result.returncode, json.loads(prepared.read_text()) if prepared.exists() else None
        code, item = credit('[land] 3 files (rows 1..3)\n\nFile: 1 proofs/x.lean ' + 'f' * 40 + ' - pr#17\n')
        self.assertEqual((code, item['mergeSha'], item['pr'], item['files']),
                         (0, landing, 17, [dict(filename='proofs/x.lean', status='added')]))
        for bad in (dict(message='[site] 1 files (claim c1)'), dict(message='[land] 1 files (rows 1..1)', parents=2),
                    dict(message='[land] 1 files (rows 1..1)', landing_tree='9' * 40)):
            self.assertEqual(credit(**bad), (1, None), bad)

    def test_switch_journal_and_turn_bytes(self):
        root = self.root
        (root / 'base/.github').mkdir(exist_ok=True)
        control = root / 'base' / writer.LANDING_CONTROL
        self.assertIsNone(writer.landing_batch_mode(root))
        future, past = int(time.time()) + 600, int(time.time()) - 1
        for text, mode in ((f'use {future}\n', 'use'), (f'shadow {future}', 'shadow'), (f'use {past}\n', None),
                           ('off\n', None), (f'use {future} 5\n', None), (f'USE {future}\n', None), ('', None)):
            control.write_text(text)
            self.assertEqual(writer.landing_batch_mode(root), mode, text)
        with mock.patch.dict(os.environ, {'OMA_PUBLISHER_TURN_BYTES': ''}):
            self.assertEqual((writer.turn_bytes(), writer.turn_bytes(True)), (40_000_000, 80_000_000))
        with mock.patch.dict(os.environ, {'OMA_PUBLISHER_TURN_BYTES': '123'}):
            self.assertEqual(writer.turn_bytes(True), 123)
        # A landing receipt: PR entries allowed only with landing; every entry names S; tip the last seal (or S).
        s, seal, head = self.main, 'b' * 40, 'c' * 40
        base = self.git('commit-tree', self.git('mktree', data=''), '-m', 'base')
        lanes = [['pr', '1', head, s], ['site', 'c1:1', head, s]]
        journal = group_receipt.write_lane_receipt(str(self.repo), base, seal, lanes, None, seals=[seal], landing=s)
        self.assertEqual(json.loads(self.git('show', f'{journal}:group.json'))['seals'], [seal])
        self.assertEqual(group_receipt.read_receipt(str(self.repo), journal), [])
        for bad in (dict(seals=[seal], landing=None), dict(seals=[], landing=s)):
            with self.assertRaises(ValueError):
                group_receipt.write_lane_receipt(str(self.repo), base, seal, lanes, None, **bad)
        self.assertTrue(group_receipt.write_lane_receipt(str(self.repo), base, s, lanes, None, seals=[], landing=s))


def load_tests(loader, tests, pattern):
    # Only this module's tests: the fixture's own (inherited from PublisherTest) run in tests/test_writer_publish.py.
    return unittest.TestSuite(case(name) for case in (LandingBatchEndToEnd, LaneProducersThroughOneCommit,
                                                      LandingReaders)
                              for name in vars(case) if name.startswith('test_'))


if __name__ == '__main__':
    unittest.main()
