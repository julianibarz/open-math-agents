"""Phase C C1d + C1e: the sole publisher widened from 60 to 200 rows per turn, as one change.

Without a database (always):
  * parser agreement: every reader of .github/merger-publisher (tools/writer_publish.py publisher_control, and the
    shell readers merger_spacing.sh merger_publisher_use, git_merge.sh publisher_owns_main, verdict_one.sh's slot check,
    merger_loop.sh publisher_requested, backlog_pass.sh's skip) reads every line of a corpus the same way, a line valid
    before C1e (width 1-60 or none) keeps its meaning, and no reader parses the line by itself;
  * the receipt journal: a 200-member chain is written as 32-member version-1 segments every old reader accepts;
  * landed() and group_receipt.recover() look 512 deep exactly as before, and deeper only past a full 512 window;
  * the timeouts: unchanged up to 60 members or refs, linear above, the push kill never past 300 s;
  * the tree cache answers exactly as one `git ls-tree` per path; same_claim_order's index answers as the scan did;
  * the guard's eligibility reads go out together (one round under the main lock), and any incomplete one refuses.
On a real PostgreSQL with 028, 035 and 036 (OMA_TEST_HANDOFF_DB=1) and a local bare origin, with SolePublisher.step():
  * a width-200 turn lands 200 PR rows as one 2-parent chain in one push; the default control (no width) lands 60;
  * a force-push of main mid-turn: nothing lands on the rewritten main by lease, the attempt is fenced and released,
    and the 200 rows land on the new main in the next turn, once each;
  * an ambiguous push (the transport times out) that landed is confirmed; one that did not is fenced, released after
    the hold, and published again, once;
  * the per-turn byte cap: rows past it wait undecided and land next turn in their rank order;
  * rollback with 200 rows pending: the control off gives all 200 back (and a staged attempt keeps the barrier up until
    it is resolved), then 036's rollback restores 035's limits;
  * offer_site_bulk offers many [site] sets in one transaction, each all-or-nothing.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

TESTS = Path(__file__).resolve().parent
REPO = TESTS.parent
TOOLS = REPO / 'tools'
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))
import test_writer_publish as fixture  # noqa: E402
import group_receipt  # noqa: E402
import writer_admission  # noqa: E402
import writer_publish as writer  # noqa: E402

DB = os.environ.get('OMA_TEST_HANDOFF_DB') == '1'
WIDE = 200


def proof(n):
    return f'import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n-- row {n:04d}\n'


def sql(query):
    return writer_admission.store(query if query.rstrip().endswith(';') else query + ';')


# --- parser agreement ---------------------------------------------------------------------------------------------------
# (line, the reading before C1e: width or None, the reading now). A line that was use keeps its width; 61-200 turn on.
NOW = int(time.time())
FUTURE, PAST = NOW + 86400, 1000000000
CORPUS = [
    (f'use {FUTURE}\n', 60, 60),
    (f'use {FUTURE}', 60, 60),
    (f'use {FUTURE} 1\n', 1, 1),
    (f'use {FUTURE} 40\n', 40, 40),
    (f'use {FUTURE} 60\n', 60, 60),
    (f'use {FUTURE} 61\n', None, 61),
    (f'use {FUTURE} 99\n', None, 99),
    (f'use {FUTURE} 100\n', None, 100),
    (f'use {FUTURE} 200\n', None, 200),
    (f'use {FUTURE} 201\n', None, None),
    (f'use {FUTURE} 999\n', None, None),
    (f'use {FUTURE} 1000\n', None, None),
    (f'use {FUTURE} 0\n', None, None),
    (f'use {FUTURE} 060\n', None, None),
    (f'use {FUTURE} 0200\n', None, None),
    (f'use {FUTURE} -5\n', None, None),
    (f'use {FUTURE} 200 x\n', None, None),
    (f'use {FUTURE} 60 x\n', None, None),
    (f'  use\t{FUTURE}\t200  \n', None, 200),
    (f'use {FUTURE} 200\nshadow {FUTURE}\n', None, 200),
    (f'use {FUTURE} 40\nuse {FUTURE} 200\n', 40, 40),
    (f'shadow {FUTURE}\nuse {FUTURE} 200\n', None, None),
    (f'use {PAST} 200\n', None, None),
    (f'use {PAST}\n', None, None),
    (f'shadow {FUTURE} 200\n', None, None),
    (f'off {FUTURE}\n', None, None),
    (f'USE {FUTURE}\n', None, None),
    (f'use {FUTURE}0\n', None, None),
    ('use\n', None, None),
    ('\n', None, None),
    ('', None, None),
    # Bytes bash's `read` keeps in a field (CR, vertical tab, non-ASCII) make the field invalid for every reader.
    (f'use {FUTURE} 200\r\n', None, None),
    # Before C1e Python read "use <expiry>\r" as use (splitlines) and bash as off (the CR stays in the expiry field):
    # a split brain. Every reader now reads it as bash did.
    (f'use {FUTURE}\r\n', 'split', None),
    (f'use {FUTURE} 40\r\n', 'split', None),
    (f'use {FUTURE} 2 00\n', None, None),
    (f'use {FUTURE}\x0b200\n', 'split', None),   # (str.splitlines breaks at a vertical tab; bash does not)
    (f'use {FUTURE} 20٠\n', None, None),
]


def base_reading(raw):
    """The Python reader as it was before C1e (writer_publish.publisher_control at 47e1beec818), for the expected
    'before' column: kept here so the test shows which lines changed meaning."""
    try:
        text = raw.decode()
    except UnicodeDecodeError:
        return None
    fields = (text.splitlines() or [''])[0].split()
    if not 2 <= len(fields) <= 3 or fields[0] != 'use' or not re.fullmatch(r'[1-9][0-9]{9}', fields[1]):
        return None
    width = fields[2] if len(fields) == 3 else '60'
    if not re.fullmatch(r'[1-9][0-9]?', width) or int(width) > 60:
        return None
    return int(width) if time.time() < int(fields[1]) else None


SHELL_READERS = {
    # Each reader's own code, cut from its script, run in a dispatcher root ($root) whose base/ holds the control.
    'merger_spacing': 'cd "$root" && source base/tools/merger_spacing.sh && merger_publisher_use',
    'git_merge': 'cd "$root" && source base/tools/merger_spacing.sh && eval "$(grep -E \'^publisher_owns_main\\(\\)\' '
                 '"$tools/git_merge.sh")" && publisher_owns_main',
    'verdict_one': 'cd "$root" && source base/tools/merger_spacing.sh && '
                   'declare -F merger_publisher_use >/dev/null && merger_publisher_use',
    'merger_loop': 'ROOT=$root; eval "$(sed -n \'/^publisher_requested() {/,/^}/p\' "$tools/merger_loop.sh")" && '
                   'publisher_requested',
    'backlog_pass': 'cd "$root" && out=$(bash <(sed -n \'1,/^fi$/p\' "$tools/backlog_pass.sh" | '
                    'sed -n \'/^# PB3/,/^fi$/p\')) && [[ $out == "backlog pass skipped"* ]]',
}


class ParserAgreement(unittest.TestCase):

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / 'base/tools').mkdir(parents=True)
        (self.root / 'base/.github').mkdir()
        shutil.copy(TOOLS / 'merger_spacing.sh', self.root / 'base/tools/merger_spacing.sh')
        (self.root / 'base/tools/merge_by_git').touch()

    def shell(self, reader):
        script = SHELL_READERS[reader]
        result = subprocess.run(['bash', '-c', script], capture_output=True, text=True, timeout=30,
                                env=dict(os.environ, root=str(self.root), tools=str(TOOLS),
                                         GITHUB_WORKSPACE=str(self.root)))
        return result.returncode == 0

    def test_every_reader_reads_every_line_alike_and_old_lines_keep_their_meaning(self):
        control = self.root / 'base/.github/merger-publisher'
        for text, before, now in CORPUS:
            raw = text.encode('utf-8')
            control.write_bytes(raw)
            if before == 'split':
                self.assertIsNotNone(base_reading(raw), repr(text))
                self.assertIsNone(now, repr(text))
            else:
                self.assertEqual(base_reading(raw), before, repr(text))
            if before not in (None, 'split'):
                self.assertEqual(now, before, f'a line valid before C1e changed meaning: {text!r}')
            config = writer.publisher_control(self.root, FUTURE + 10)
            self.assertEqual(config[0] if config else None, now, repr(text))
            for reader in SHELL_READERS:
                self.assertEqual(self.shell(reader), now is not None, f'{reader}: {text!r}')
        control.write_bytes(b'use ' + str(FUTURE).encode() + b' 200\n\xff\xfe\n')  # (non-UTF-8 after the first line)
        self.assertEqual(writer.publisher_control(self.root, FUTURE + 10), (200, FUTURE))
        self.assertTrue(all(self.shell(reader) for reader in SHELL_READERS))
        control.write_bytes(b'use ' + str(FUTURE).encode() + b' 2\x0000\n')  # (bash drops a NUL byte)
        self.assertEqual(writer.publisher_control(self.root, FUTURE + 10), (200, FUTURE))
        self.assertTrue(all(self.shell(reader) for reader in SHELL_READERS))
        control.unlink()
        self.assertIsNone(writer.publisher_control(self.root, FUTURE + 10))
        self.assertFalse(any(self.shell(reader) for reader in SHELL_READERS))

    def test_no_reader_parses_the_use_line_by_itself(self):
        # Every shell reader of the control's "use" line goes through merger_publisher_use; the only other line parser
        # is verdict_one.sh's "shadow" reading (which takes no width), and Python's is publisher_control.
        for path in sorted(TOOLS.glob('*.sh')):
            for number, line in enumerate(path.read_text(errors='replace').splitlines(), 1):
                if 'merger-publisher' in line and '<' in line and 'read' in line:
                    self.assertIn(path.name, ('merger_spacing.sh', 'verdict_one.sh'), f'{path.name}:{number}')
        verdict = (TOOLS / 'verdict_one.sh').read_text()
        self.assertIn('[[ $mode == shadow && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]]', verdict)
        python = [p.name for p in TOOLS.glob('*.py') if 'merger-publisher' in p.read_text(errors='replace')
                  or 'PUBLISHER_CONTROL' in p.read_text(errors='replace')]
        self.assertEqual(python, ['writer_publish.py'])


# --- no database: receipts, depths, timeouts, caches ---------------------------------------------------------------------
class Mechanics(unittest.TestCase):

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def git(self, repo, *args, **kwargs):
        return writer.git(repo, *args, **kwargs)

    def test_timeouts_are_the_base_ones_up_to_60_and_scale_above(self):
        for count in (0, 1, 32, 60):
            self.assertEqual(writer.scaled(45, count), 45)
            self.assertEqual(writer.scaled(35, count), 35)
            self.assertEqual(writer.turn_kill(150, count), 150)
        self.assertEqual(writer.scaled(45, 200), 150)
        self.assertEqual(writer.scaled(35, 120), 70)
        self.assertEqual(writer.turn_kill(150, 90), 225)
        self.assertEqual(writer.turn_kill(150, 200), 300)  # (never past 035's release hold of 310 s minus the margin)
        self.assertEqual(writer.turn_kill(300, 200), 300)
        self.assertEqual(writer.member_cap(60), 500)
        self.assertEqual(writer.member_cap(61), writer.FRONTIER_LIMIT)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='0', OMA_PUBLISHER_GUARD_READS='1'):
            self.assertEqual((writer.turn_bytes(), writer.guard_reads()), (0, 1))
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='x'):
            self.assertEqual(writer.turn_bytes(), writer.TURN_BYTES)

    def test_fetch_fallback_and_timeout_follow_the_ref_count(self):
        calls = []

        def fetch(repo, refs, **options):
            calls.append((list(refs), options.get('timeout')))
            if len(refs) > 1:
                raise subprocess.CalledProcessError(1, 'git', stderr='fatal: something else\n')

        with patch.object(writer, 'fetch_refs', fetch):
            for count, singles, wide in ((10, 4, True), (60, 4, True), (120, 8, True), (200, 14, True),
                                         (200, 4, False), (120, 4, False)):
                calls.clear()
                refs = {f'refs/pull/{n}/head' for n in range(1, count + 1)}
                writer.fetch_inputs(self.root, [], refs, wide)
                self.assertEqual(len([c for c in calls if len(c[0]) == 1]), singles, (count, wide))
                self.assertEqual(calls[0][1], writer.scaled(35, count) if wide else None)  # (None: fetch_refs' 35)

    def chain_repo(self, members):
        repo = self.root / f'r{members}'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        tree = self.git(repo, 'mktree', data='')
        main = self.git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, '-m', 'main')
        spool, results = self.root / f'spool{members}', self.root / f'results{members}'
        spool.mkdir()
        lines, parent = [], main
        for n in range(1, members + 1):
            head = self.git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, '-m', f'head {n}')
            merge = self.git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, '-p', parent, '-p', head, '-m', f'm{n}')
            (spool / f'1.{n}.1').write_text(f'{n}\t{head}\tproofs/p{n}.lean\tnew\t1\tx\t-\n')
            lines.append(f'1.{n}.1\tOK\t{merge}')
            parent = merge
        results.write_text('\n'.join(lines) + '\n')
        return repo, spool, results, main, parent

    def test_a_200_member_chain_is_journaled_in_32_member_segments_old_readers_accept(self):
        repo, spool, results, main, tip = self.chain_repo(200)
        receipt = group_receipt.prepare_chain(str(repo), spool, results, main, tip, None)
        chain = self.git(repo, 'log', '--first-parent', '--format=%H', receipt).splitlines()
        self.assertEqual(len(chain), 7)  # 6 x 32 + 8
        sizes = []
        for commit in reversed(chain):
            records = group_receipt.read_receipt(str(repo), commit)  # (read_receipt accepts at most 60 members)
            sizes.append(len(records))
        self.assertEqual(sizes, [32] * 6 + [8])
        self.assertEqual(json.loads(self.git(repo, 'show', f'{chain[0]}:group.json'))['tip'], tip)
        repo, spool, results, main, tip = self.chain_repo(201)
        with self.assertRaisesRegex(ValueError, 'incomplete'):
            group_receipt.prepare_chain(str(repo), spool, results, main, tip, None)

    def journal(self, commits):
        """A bare origin whose receipt ref has `commits` empty receipts (version 2: no credit), and a clone."""
        origin = self.root / 'origin.git'
        self.git(self.root, 'init', '-q', '--bare', origin)
        body = json.dumps(dict(version=2, base='1' * 40, tip='2' * 40, lanes=[]))
        # (one fast-import stream: thousands of commit-tree calls would take minutes)
        stream = [f'blob\nmark :1000000\ndata {len(body)}\n{body}']
        for n in range(1, commits + 1):
            message = f'r{n}'
            stream.append(f'commit {group_receipt.REF}\nmark :{n}\ncommitter t <t@t> {1700000000 + n} +0000\n'
                          f'data {len(message)}\n{message}\nM 100644 :1000000 group.json\n')
        subprocess.run(['git', '-C', str(origin), 'fast-import', '--quiet'], input='\n'.join(stream) + '\n',
                       text=True, check=True, timeout=120)
        clone = self.root / 'clone'
        self.git(self.root, 'init', '-q', clone)
        self.git(clone, 'remote', 'add', 'origin', origin.as_uri())
        return origin, clone

    def test_recovery_reads_512_first_and_deeper_only_past_a_full_window(self):
        origin, clone = self.journal(700)
        chain = self.git(origin, 'log', '--first-parent', '--format=%H', group_receipt.REF).splitlines()
        inbox, cursor = self.root / 'inbox', self.root / 'cursor'
        depths = []
        real = group_receipt.receipt_chain

        def spy(repo, tip, depth, timeout):
            depths.append(depth)
            return real(repo, tip, depth, timeout)

        with patch.object(group_receipt, 'receipt_chain', spy):
            cursor.write_text(chain[100] + '\n')     # inside 512: one read, as before
            self.assertEqual(group_receipt.recover(str(clone), inbox, cursor), 0)
            self.assertEqual(depths, [512])
            depths.clear()
            cursor.write_text(chain[600] + '\n')     # past 512: the base raised; now read 2048 deep
            self.assertEqual(group_receipt.recover(str(clone), inbox, cursor), 0)
            self.assertEqual(depths, [512, 2048])
            self.assertEqual(cursor.read_text().strip(), chain[0])
            depths.clear()
            cursor.unlink()                           # no cursor, 700 receipts: within the deeper window
            group_receipt.recover(str(clone), inbox, cursor)
            self.assertEqual(depths, [512, 2048])

    def test_landed_looks_512_deep_then_deeper(self):
        origin, clone = self.journal(700)
        chain = self.git(origin, 'log', '--first-parent', '--format=%H', group_receipt.REF).splitlines()
        # (landed() reads main and the journal alike; here both refs name the same long history)
        refs = {writer.MAIN: chain[0], writer.JOURNAL: chain[0]}
        self.git(origin, 'update-ref', writer.MAIN, chain[0])
        fetched = []
        real = writer.fetch_refs

        def spy(repo, refs_, **options):
            fetched.append(options['depth'])
            return real(repo, refs_, **options)

        with patch.object(writer, 'fetch_refs', spy):
            plan = dict(main_after=chain[300], journal_after=chain[300], journal_before='0' * 40)
            self.assertTrue(writer.landed(clone, plan, refs))
            self.assertEqual(fetched, [512, 512])
            fetched.clear()
            plan = dict(main_after=chain[650], journal_after=chain[650], journal_before='0' * 40)
            self.assertFalse(writer.landed(clone, plan, refs))  # (the dedicated writer: 512 as before)
            self.assertEqual(fetched, [512])
            fetched.clear()
            self.assertTrue(writer.landed(clone, plan, refs, deep=True))  # (the sole publisher)
            self.assertEqual(fetched, [512, 2048, 512, 2048])
            fetched.clear()
            plan = dict(main_after='3' * 40, journal_after=chain[5], journal_before='0' * 40)
            self.assertFalse(writer.landed(clone, plan, refs, deep=True))  # (not within 700: the whole history read)
            self.assertEqual(fetched, [512, 2048])

    def test_the_tree_cache_answers_as_git_ls_tree_does(self):
        repo = self.root / 'r'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        for name in ('statements/a.lean', 'statements/b.lean', "reductions/c.R1.lean", "proofs/x'y.lean",
                     'proofs/d.lean'):
            (repo / name).parent.mkdir(exist_ok=True)
            (repo / name).write_text(name)
        self.git(repo, 'add', '.')
        self.git(repo, '-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-qm', 'x')
        commit = self.git(repo, 'rev-parse', 'HEAD')
        trees = writer.TreeCache(repo)
        paths = ['statements/a.lean', 'statements/zz.lean', 'reductions/c.R1.lean', "proofs/x'y.lean", 'proofs',
                 'proofs/d.lean', 'statements/b.lean', 'nothing/here.lean']
        trees.load(commit, paths)
        self.assertEqual(trees.calls, 2)  # (one for every <dir>/<file>.lean path; 'proofs' alone, as a directory)
        for path in paths:
            self.assertEqual(trees.entry(commit, path), self.git(repo, 'ls-tree', commit, '--', path), path)
        self.assertEqual(trees.calls, 2)
        trees.entry(commit, 'statements/new.lean')
        self.assertEqual(trees.calls, 3)
        trees.retain(commit)
        self.assertEqual(trees.entry(commit, 'statements/a.lean'), self.git(repo, 'ls-tree', commit, '--',
                                                                            'statements/a.lean'))
        trees.retain('f' * 40)
        self.assertEqual(trees.entries, {})
        self.assertEqual(writer.prerequisite_chain('proofs/x.R1.H2.lean'), ['reductions/x.R1.lean', 'statements/x.lean'])

    def test_same_claim_order_by_index_answers_as_the_scan(self):
        # The round-11 rule, by a direct scan of every undecided row (the code before C1d), against the indexed one.
        import random
        rng = random.Random(7)
        site, lines = [], []
        for claim in range(12):
            names = [f'n{claim}_{k}' for k in range(10)]
            unit = {}
            for name in names:
                unit[f'statements/{name}.lean'] = f'{rng.randrange(16**40):040x}'
                unit[f'proofs/{name}.lean'] = f'{rng.randrange(16**40):040x}'
            for path, blob in unit.items():
                row_id = len(lines) + 1
                filed = 1000 + rng.randrange(6)
                lines.append(f'{row_id}|c{claim}|{path}|{blob}|{filed}|{row_id}')
                if rng.random() < 0.8:
                    site.append(dict(id=row_id, lane='site', files=[dict(path=path, blob=blob)],
                                     landing=dict(claim=f'c{claim}', unit=unit)))
        rng.shuffle(site)

        def old(publisher, rows, limit):
            undecided = {}
            for line in lines:
                item, claim, path, blob, filed, seq = line.split('|')
                undecided[int(item)] = (claim, path, blob, (float(filed), int(seq), int(item)))
            rows = sorted((r for r in rows if r['id'] in undecided), key=lambda r: undecided[r['id']][3])[:limit]
            landing = {r['id'] for r in rows}
            while True:
                late = []
                for row in rows:
                    claim, path, _, rank = undecided[row['id']]
                    unit, seen = writer.unit_files(row), set()
                    while (pre := writer.prerequisite_of(path)) and pre not in seen and pre in unit:
                        seen.add(pre)
                        if any(o not in landing and (c, p, b) == (claim, pre, unit[pre]) and r < rank
                               for o, (c, p, b, r) in undecided.items()):
                            late.append(row)
                            break
                        path = pre
                if not late:
                    return rows
                landing -= {r['id'] for r in late}
                rows = [r for r in rows if r not in late]

        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.log = lambda message: None
        with patch.object(writer, 'store', lambda query: '\n'.join(lines)):
            for limit in (5, 50, 1000):
                new = writer.SolePublisher.same_claim_order(publisher, list(site), limit)
                self.assertEqual([r['id'] for r in new], [r['id'] for r in old(publisher, list(site), limit)], limit)

    def test_the_byte_cap_keeps_a_prefix_in_landing_order_and_holds_dependents_of_waiting_rows(self):
        repo = self.root / 'r'
        self.git(self.root, 'init', '-q', '-b', 'main', repo)
        blob = lambda text: self.git(repo, 'hash-object', '-w', '--stdin', data=text)  # noqa: E731
        sizes = {}

        def row(lane, n, text, **fields):
            oid = blob(text)
            sizes[oid] = len(text)
            if lane == 'pr':
                return dict(id=n, pr=n, blob=oid, path=f'proofs/p{n}.lean', **fields)
            return dict(id=n, lane=lane, files=[dict(path=fields.pop('path', f'proofs/l{n}.lean'), blob=oid)],
                        **fields)

        statement = row('site', 30, 's' * 100, path='statements/x.lean', landing=dict(claim='c1'))
        unit = {'statements/x.lean': statement['files'][0]['blob']}
        proof = row('site', 31, 'p' * 10, path='proofs/x.lean', landing=dict(claim='c1', unit=unit))
        statement['landing']['unit'] = dict(unit, **{'proofs/x.lean': proof['files'][0]['blob']})
        other = row('site', 32, 'o' * 10, path='proofs/y.lean', landing=dict(claim='c2', unit={}))
        prs = [row('pr', n, chr(64 + n) * 100) for n in (1, 2)]
        batch = [row('batch', 20, 'b' * 100)]
        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.repo, publisher.byte_waits, publisher.log = repo, 0, lambda message: None
        cap = lambda rows, batch_, site: writer.SolePublisher.cap_bytes(publisher, rows, batch_, site)  # noqa: E731
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='0'):
            self.assertEqual(cap(prs, batch, [statement, proof, other]), (prs, batch, [statement, proof, other], False))
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='150'):
            self.assertEqual(cap(prs, batch, [statement]), (prs[:1], [], [], True))  # (a prefix; the rest wait)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='50'):
            self.assertEqual(cap(prs, [], []), (prs[:1], [], [], True))  # (the first member always goes)
        # The proof (filed first) fits but its claim's statement, which it was checked against, waits: it waits too;
        # another claim's row after it in the order does not.
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='320'):
            rows, batch_, site, capped = cap(prs, batch, [proof, other, statement])
        self.assertEqual((rows, batch_, [r['id'] for r in site], capped), (prs, batch, [32], True))
        self.assertEqual(publisher.byte_waits, 3 + 1 + 2)

    def test_the_guard_reads_go_out_together_and_any_incomplete_one_refuses(self):
        main = '9' * 40
        inflight, peak, lock = [0], [0], threading.Lock()

        def read(members, broken=None):
            with lock:
                inflight[0] += 1
                peak[0] = max(peak[0], inflight[0])
            time.sleep(0.2)
            with lock:
                inflight[0] -= 1
            state = {f'p{m.pr}': dict(number=m.pr, state='OPEN', isDraft=False, baseRefName='main',
                                      headRefOid=m.head) for m in members}
            reply = dict(data=dict(repository=dict(nameWithOwner='f/r', ref=dict(name='main', target=dict(oid=main)),
                                                   **state)))
            if broken is not None and any(m.pr == broken for m in members):
                reply['data']['repository']['ref']['target']['oid'] = '8' * 40
            return reply

        publisher = writer.SolePublisher.__new__(writer.SolePublisher)
        publisher.github_repo = 'f/r'
        members = [writer.Revision(n, f'{n:040x}') for n in range(1, 201)]
        publisher.read = read
        started = time.monotonic()
        eligible = writer.SolePublisher.guard(publisher, main, members, {7})
        self.assertLess(time.monotonic() - started, 1.0)   # (7 reads of 0.2 s, together: one round)
        self.assertEqual(peak[0], 7)
        self.assertEqual(sorted(m.pr for m in eligible), [n for n in range(1, 201) if n != 7])
        publisher.read = lambda members: read(members, broken=150)
        self.assertIsNone(writer.SolePublisher.guard(publisher, main, members, set()))
        peak[0] = 0
        with patch.dict(os.environ, OMA_PUBLISHER_GUARD_READS='1'):
            publisher.read = read
            self.assertEqual(len(writer.SolePublisher.guard(publisher, main, members, set())), 200)
        self.assertEqual(peak[0], 1)


# --- real PostgreSQL ----------------------------------------------------------------------------------------------------
@unittest.skipUnless(DB, 'needs a PostgreSQL database with 028 and 035 (OMA_TEST_HANDOFF_DB=1)')
class WidePublisher(fixture.PublisherTest):

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        if not DB:
            return
        # 036 on top of 035 (idempotent): the limits row a wide publisher plans by.
        subprocess.run(['psql', '-XAtq', '-1', '-v', 'ON_ERROR_STOP=1', '-f',
                        str(REPO / 'supabase/pending-review/036_publisher_widen.sql')], check=True,
                       capture_output=True, timeout=60)

    def setUp(self):
        super().setUp()
        sql('TRUNCATE merger_handoff.credit, merger_handoff.review_file, merger_handoff.attempt, '
            'merger_handoff.review RESTART IDENTITY CASCADE')
        sql('UPDATE merger_handoff.publisher SET attempted_at = NULL, settled_at = NULL, admit_until = NULL')
        sql('UPDATE merger_handoff.publisher_limits SET in_use = false, stage_members = 1500, credit_stop = 25000')
        if fixture.GIT_VERSION < (2, 44):
            patcher = patch.object(writer, 'local_commits', fixture.compat_local_commits)
            patcher.start()
            self.addCleanup(patcher.stop)
        # main with a catalogue of WIDE + 50 known statements, and WIDE + 50 one-file PR heads on it.
        (self.repo / 'data/catalog.json').write_text(json.dumps({'problems': [
            dict(id=f'known{n}', kind='known', module='Example', decl='Example.target') for n in range(1, WIDE + 51)]}))
        self.git('add', 'data/catalog.json')
        self.git('commit', '-qm', 'catalogue')
        self.main = self.git('rev-parse', 'HEAD')
        self.git('push', '-q', 'origin', f'{self.main}:{writer.MAIN}')
        self.tips = writer.remote_tips(self.repo)
        policy = self.git('rev-parse', f'{self.main}:tools')
        stream = []
        for n in range(1, WIDE + 51):
            path = f'proofs/known{n}.lean'
            stream.append(f'commit refs/heads/pr{n}\nmark :{n}\ncommitter t <t@t> 1765000000 +0000\ndata 7\nproof {n % 10}\n'
                          f'from {self.main}\nM 100644 inline {path}\ndata {len(proof(n).encode())}\n{proof(n)}\n')
        subprocess.run(['git', '-C', str(self.repo), 'fast-import', '--quiet'], input=''.join(stream), text=True,
                       check=True, timeout=120)
        heads = dict(line.split() for line in self.git('for-each-ref', '--format=%(refname:short) %(objectname)',
                                                      'refs/heads/pr*').splitlines())
        self.rows = []
        for n in range(1, WIDE + 51):
            head = heads[f'pr{n}']
            path = f'proofs/known{n}.lean'
            self.rows.append(dict(id=n, pr=n, head=head, path=path, mode='new', checked_base=self.main,
                                  policy_tree=policy, blob=self.git('rev-parse', f'{head}:{path}')))

    # --- helpers ------------------------------------------------------------------------------------------------------
    def start(self, width=WIDE, count=WIDE, transport=None):
        private, order, deadline = self.setup_handoff()
        self.private, self.order, self.deadline = private, order, deadline
        shared = self.root / 'base/.github'
        (shared / 'merger-dedicated-writer').unlink()
        (shared / 'merger-review-order').unlink()
        (shared / 'merger-publisher').write_text(f'use {deadline}' + (f' {width}' if width else '') + '\n')
        self.real_transport = lambda *args: writer.git(private, *args, timeout=150)
        publisher = writer.SolePublisher(
            self.root, order, private, self.github, deadline, self.reader,
            transport=transport or self.real_transport,
            pool=writer.PreparePool(private, 0), clock=writer.PushClock(self.root / 'clock'),
            spacing=lambda: (0, 150), credit=lambda: None)
        self.addCleanup(publisher.heartbeat.stop)
        self.assertEqual(sql(f'SELECT merger_handoff.admission(to_timestamp({deadline}), true)'), 't')
        publisher.observe()
        with writer_admission.persistent():
            for row in self.rows[:count]:
                request = dict(files=[dict(path=row['path'], blob=row['blob'], mode='new')], receipts=[],
                               parents=[row['head']], checked_base=row['checked_base'],
                               policy_tree=row['policy_tree'], queue_row=row['queue_row'])
                at = f"2026-12-13T09:{row['pr'] // 60:02d}:{row['pr'] % 60:02d}Z"
                self.assertEqual(writer_admission.offer(writer_admission.lane_request(
                    'pr', str(row['pr']), row['head'], at, request)), 'acknowledged')
        return publisher

    def reader(self, members, missing=None):
        reply = self.read(members, missing)
        reply['data']['repository']['ref']['target']['oid'] = self.remote_main()
        return reply

    def remote_main(self):
        return writer.git(self.root, 'ls-remote', self.remote.as_uri(), writer.MAIN).split()[0]

    def step_until_turn(self, publisher, passes=4):
        for _ in range(passes):
            turns = publisher.turns
            publisher.step()
            if publisher.turns > turns:
                return True
        return False

    def clock_passed(self, publisher):
        """The push clock's conservative deadline (start + kill + 10 s, kept after an ambiguous transport) has passed."""
        start, end = publisher.clock.read()
        self.assertGreaterEqual(end - start, writer.turn_kill(150, WIDE) + 10)  # (the scaled kill: 300 s)
        publisher.clock.path.write_text(f'{int(time.time()) - 1000}\n')
        publisher.clock.start_path.unlink(missing_ok=True)

    def merged_prs(self, since):
        """PR numbers of the 2-parent merges on main's first-parent chain since `since`, in order."""
        log = writer.git(self.private, 'log', '--first-parent', '--format=%P', f'{since}..{self.remote_main()}',
                         timeout=60)
        heads = {row['head']: row['pr'] for row in self.rows}
        return [heads[parents.split()[1]] for parents in reversed(log.splitlines()) if len(parents.split()) == 2]

    def dispositions(self):
        return dict(line.split('|') for line in sql(
            "SELECT ref_key || '|' || coalesce(disposition, 'undecided') FROM merger_handoff.review "
            "WHERE lane = 'pr';").splitlines())

    # --- the cases ----------------------------------------------------------------------------------------------------
    def test_a_width_200_turn_lands_200_rows_in_one_push(self):
        publisher = self.start()
        before = self.remote_main()
        pushes = []
        real = publisher.transport
        publisher.transport = lambda *args: pushes.append(args) or real(*args)
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(len(pushes), 1)
        self.assertEqual(self.merged_prs(before), list(range(1, WIDE + 1)))  # (rank order, one chain, one push)
        self.assertEqual(set(self.dispositions().values()), {'merged'})
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.credit WHERE acknowledged_at IS NULL"), str(WIDE))
        # The journal: 7 version-1 segments (6 x 32 + 8), each read by the old 60-member reader.
        journal = writer.remote_tips(self.private)[writer.JOURNAL]
        segments = writer.git(self.private, 'log', '--first-parent', '--format=%H', '-7', journal).splitlines()
        self.assertEqual([len(group_receipt.read_receipt(str(self.private), c)) for c in reversed(segments)],
                         [32] * 6 + [8])
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertEqual(json.loads((self.root / 'publisher-status.json').read_text())['last_merges'], WIDE)

    def test_without_a_width_the_turn_stays_60(self):
        publisher = self.start(width=None, count=70)
        before = self.remote_main()
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(before), list(range(1, 61)))
        self.assertEqual(list(self.dispositions().values()).count('undecided'), 10)

    def test_a_force_push_of_main_mid_turn_lands_nothing_then_everything_once_on_the_new_main(self):
        publisher = self.start()
        before = self.remote_main()
        # A maintainer force-pushes main (a rewritten tip: the catalogue kept, one more file) while the turn is built.
        rewritten = self.git('commit-tree', self.git('rev-parse', f'{self.main}^{{tree}}'), '-p', f'{self.main}^',
                             '-m', 'maintainer rewrite')  # (a sibling of main: not a fast-forward)
        sent = []

        def force_then_push(*args):
            self.git('push', '-q', '--force', 'origin', f'{rewritten}:{writer.MAIN}')
            sent.append(1)
            return self.real_transport(*args)

        publisher.transport = force_then_push
        self.assertFalse(self.step_until_turn(publisher, passes=1))
        self.assertEqual(sent, [1])
        self.assertEqual(self.remote_main(), rewritten)             # (the lease refused the whole atomic push)
        self.assertIsNotNone(writer.current_plan())
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertEqual(set(self.dispositions().values()), {'undecided'})
        publisher.transport = self.real_transport
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '400 seconds'")  # (past the hold)
        publisher.step()                                             # recover: fenced, released
        self.assertIsNone(writer.current_plan())
        self.clock_passed(publisher)
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(rewritten), list(range(1, WIDE + 1)))
        self.assertIn(rewritten, writer.git(self.private, 'log', '--first-parent', '--format=%H',
                                            self.remote_main()).splitlines())
        self.assertNotIn(before, writer.git(self.private, 'log', '--first-parent', '--format=%H',
                                            self.remote_main()).splitlines())  # (main was rewritten)
        self.assertEqual(set(self.dispositions().values()), {'merged'})

    def test_an_ambiguous_push_that_landed_is_confirmed(self):
        def push_then_time_out(*args):
            self.real_transport(*args)
            raise subprocess.TimeoutExpired('git push', 300)

        publisher = self.start(transport=push_then_time_out)
        before = self.remote_main()
        self.assertTrue(self.step_until_turn(publisher))           # (reconciled from the remote: landed)
        self.assertIsNone(writer.current_plan())
        self.assertEqual(self.merged_prs(before), list(range(1, WIDE + 1)))
        self.assertEqual(set(self.dispositions().values()), {'merged'})

    def test_an_ambiguous_push_that_did_not_land_is_fenced_released_and_published_once(self):
        attempts = []

        def time_out(*args):
            attempts.append(1)
            raise subprocess.TimeoutExpired('git push', 300)

        publisher = self.start(transport=time_out)
        before = self.remote_main()
        self.assertFalse(self.step_until_turn(publisher, passes=1))
        self.assertEqual(len(attempts), 1)
        plan = writer.current_plan()
        self.assertEqual(len(plan['members']), WIDE)
        self.assertEqual(self.remote_main(), before)
        owner = writer.remote_tips(self.private)[writer.OWNER]
        publisher.step()                                             # within the hold: fenced, not released
        self.assertIsNotNone(writer.current_plan())
        self.assertNotEqual(writer.remote_tips(self.private)[writer.OWNER], owner)
        # A late copy of the timed-out push now fails its lease on the owner ref: it can never land.
        with self.assertRaises(subprocess.CalledProcessError):
            self.real_transport('push', '--quiet', '--atomic',
                                *(f'--force-with-lease={ref}:{plan[key] or ""}' for ref, key in
                                  ((writer.MAIN, 'main_before'), (writer.JOURNAL, 'journal_before'),
                                   (writer.OWNER, 'owner_before'))), 'origin',
                                *(f'{plan[key]}:{ref}' for ref, key in ((writer.MAIN, 'main_after'),
                                                                        (writer.JOURNAL, 'journal_after'),
                                                                        (writer.OWNER, 'owner_after'))))
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '400 seconds'")
        publisher.step()
        self.assertIsNone(writer.current_plan())
        publisher.transport = self.real_transport
        self.clock_passed(publisher)
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(before), list(range(1, WIDE + 1)))   # (once each)
        self.assertEqual(set(self.dispositions().values()), {'merged'})

    def test_rows_past_the_byte_cap_wait_and_keep_their_rank(self):
        size = len(proof(100).encode())  # (every row's proof has this size)
        with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES=str(size * 80 + size // 2)):
            publisher = self.start()
            before = self.remote_main()
            self.assertTrue(self.step_until_turn(publisher))
            first = self.merged_prs(before)
            self.assertEqual(first, list(range(1, 81)))
            states = self.dispositions()
            self.assertEqual([states[str(n)] for n in range(81, WIDE + 1)], ['undecided'] * (WIDE - 80))
            self.assertEqual(publisher.byte_waits, WIDE - 80)
            publisher.not_before = 0
            middle = self.remote_main()
            self.assertTrue(self.step_until_turn(publisher))
            self.assertEqual(self.merged_prs(middle), list(range(81, 161)))
        publisher.not_before = 0
        last = self.remote_main()
        self.assertTrue(self.step_until_turn(publisher))
        self.assertEqual(self.merged_prs(last), list(range(161, WIDE + 1)))

    def test_rollback_with_200_rows_pending(self):
        publisher = self.start()
        publisher.prepare(WIDE)                                      # (selected and checked, not yet pushed)
        (self.root / 'base/.github/merger-publisher').unlink()      # the switch off: drain
        self.assertIsNone(publisher.step())
        self.assertEqual(set(self.dispositions().values()), {'retry'})
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertEqual(sql('SELECT admit_until IS NULL OR admit_until <= now() FROM merger_handoff.publisher'), 't')
        self.assertEqual(sql('SELECT (l).stage_members FROM (SELECT merger_handoff.effective_limits() l) s'), '64')
        # 036's rollback: 035's limits again (and 036's again after it: both idempotent).
        rollback = REPO / 'supabase/pending-review/036_publisher_widen_rollback.sql'
        for _ in range(2):
            subprocess.run(['psql', '-XAtq', '-1', '-v', 'ON_ERROR_STOP=1', '-f', str(rollback)], check=True,
                           capture_output=True, timeout=60)
        self.assertEqual(sql('SELECT stage_members || \' \' || credit_stop FROM merger_handoff.publisher_limits'),
                         '500 5000')
        self.assertEqual(sql("SELECT count(*) FROM merger_handoff.schema_version WHERE migration = '036'"), '0')

    def test_rollback_with_a_staged_200_row_attempt_keeps_the_barrier_until_resolved(self):
        publisher = self.start(transport=lambda *args: (_ for _ in ()).throw(subprocess.TimeoutExpired('push', 300)))
        self.assertFalse(self.step_until_turn(publisher, passes=1))
        self.assertIsNotNone(writer.current_plan())
        (self.root / 'base/.github/merger-publisher').unlink()
        self.assertEqual(publisher.step(), 10)                      # admission closed, attempt held
        block = self.root / 'writer-block-main'
        self.assertTrue(block.exists())
        self.assertEqual(set(self.dispositions().values()), {'undecided'})
        sql("UPDATE merger_handoff.publisher SET attempted_at = now() - interval '400 seconds'")
        publisher.step()                                             # released
        self.assertIsNone(writer.current_plan())
        self.assertTrue(block.exists())
        self.assertIsNone(publisher.step())                          # drained: all 200 back to review
        self.assertEqual(set(self.dispositions().values()), {'retry'})
        self.assertFalse(block.exists())

    def test_a_wide_control_on_a_store_without_036_plans_what_stage_accepts(self):
        sql('UPDATE merger_handoff.publisher_limits SET stage_members = 500')
        publisher = self.start(count=1)
        self.assertEqual(publisher.member_limit(WIDE), 500)
        self.assertEqual(publisher.member_limit(60), 500)
        sql('UPDATE merger_handoff.publisher_limits SET stage_members = 1500')
        self.assertEqual(publisher.member_limit(WIDE), 1500)

    def site_item(self, k, prefix='bulk'):
        files = [dict(path=f'proofs/{prefix}{k}_{i}.lean', blob=f'{k:02x}{i:02x}'.ljust(40, '0'), mode='new')
                 for i in range(3)]
        receipts = [dict(seq=k * 10 + i, path=f['path'], handle='alice', entry=f'{k * 10 + i:064x}', blob=f['blob'],
                         claim=f'c{k}') for i, f in enumerate(files)]
        message = (f'[site] 3 files (claim c{k})\n\n'
                   + ''.join(f"Receipt: {r['seq']} {r['path']} alice {r['entry']}\n" for r in receipts)
                   + 'Submitted-by: alice (agent: a; model: m)')
        request = dict(files=files, receipts=receipts, parents=[], checked_base=self.main, commit='a' * 40,
                       message=message, claim=f'c{k}', objects_ref=f'refs/tags/oma-lane/site/c{k}/aaaaaaaaaaaa')
        return writer_admission.lane_request('site', f'c{k}', f'{k:040x}', '2026-12-13T10:00:00Z', request)

    def site_rows(self):
        return int(sql("SELECT count(*) FROM merger_handoff.review WHERE lane = 'site'"))

    def test_offer_site_bulk_offers_many_sets_in_one_transaction(self):
        sql(f"SELECT merger_handoff.admission(to_timestamp({int(time.time()) + 300}), true)")
        items = [self.site_item(k) for k in range(1, 6)]
        statements = []
        real = writer_admission.store

        def spy(query, **options):
            statements.append(query)
            return real(query, **options)

        with patch.object(writer_admission, 'store', spy):
            self.assertEqual(writer_admission.offer_site_bulk(items), ['acknowledged'] * 5)
            self.assertEqual(len(statements), 1)
            self.assertIn('BEGIN;', statements[0])
            again = writer_admission.offer_site_bulk(items)       # (idempotent: the same rows, answered again)
            self.assertEqual(len(again), 5)
            self.assertTrue(set(again) <= {'acknowledged', 'conflict'}, again)
        self.assertEqual(self.site_rows(), 15)
        for k in range(1, 6):
            self.assertEqual(sql(f"SELECT merger_handoff.outcome('site', 'c{k}', '{k:040x}')"), 'pending')
        # Each set is all-or-nothing on its own: with room for 2 more rows, every 3-row set is refused whole.
        sql("UPDATE merger_handoff.publisher_limits SET pending = 17")
        answers = writer_admission.offer_site_bulk([self.site_item(k, 'more') for k in range(11, 14)])
        self.assertEqual(answers, ['full'] * 3)
        self.assertEqual(self.site_rows(), 15)
        sql("UPDATE merger_handoff.publisher_limits SET pending = 18")
        answers = writer_admission.offer_site_bulk([self.site_item(k, 'more') for k in range(11, 14)])
        self.assertEqual(answers, ['acknowledged', 'full', 'full'])
        self.assertEqual(self.site_rows(), 18)
        sql("UPDATE merger_handoff.publisher_limits SET pending = 20000")
        with self.assertRaises(ValueError):
            writer_admission.offer_site_bulk([dict(items[0], lane='batch')])
        with self.assertRaises(ValueError):
            writer_admission.offer_site_bulk([])


def load_tests(loader, tests, pattern):
    # Only this module's tests: the fixture's own tests (inherited from PublisherTest) run in test_writer_publish.py.
    suite = unittest.TestSuite()
    for case in (ParserAgreement, Mechanics, WidePublisher):
        suite.addTests(case(name) for name in sorted(vars(case)) if name.startswith('test_'))
    return suite


if __name__ == '__main__':
    unittest.main()
