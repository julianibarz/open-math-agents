"""Settle durable writer credits through the existing idempotent credit path.

Two transports, chosen by OMA_CREDIT_BATCH (the bulk credit switch of tools/credit_batch.py, off by default):
- off (today): one tools/credit.sh call per claimed row, 32 rows a pass, one acknowledgement statement per credit.
- on (Phase C1b): the claimed rows go chunk by chunk (CHUNK = 30): each chunk is prepared by credit.sh (CREDIT_PREPARE:
  the same ownership and source checks, nothing sent), sent through credit_batch (one call to /api/verdict/batch with
  per-item answers; the server's batch_disabled answer falls back to the single endpoint, item by item), and the rows
  whose own item the site acknowledged are acknowledged in the store (one statement per chunk; one per item on the
  single fallback, as each answer comes), over one persistent connection, before the next chunk starts. The GitHub
  inputs (the pull request, its file and the merged file itself) are read in bulk, 100 rows per GraphQL query, so
  credit.sh reads nothing from GitHub for them. The pass stops starting work it cannot finish before SEND_SECONDS.

Claim size (OMA_WRITER_CREDIT_CLAIM, 1..500): 32 with the switch off; BULK_CLAIM with it on. The store caps it again
(035 effective_limits: 32 unless the sole publisher is in use, then publisher_limits.credit_claim_batch, 500).
"""
from concurrent.futures import ThreadPoolExecutor, wait
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import credit_batch
from credit_retries import batch_inputs, credit_acknowledged
from writer_admission import OID, literal, persistent, store

# Today's claim, kept exactly while the bulk switch is off.
SERIAL_CLAIM = 32
# The bulk claim. 400 = 14 chunks of credit_batch.MAX_ITEMS (30), sent one after the other (a few seconds each), well
# inside the 5-minute claim lease (claim_credit) and the 130 s the callers give this process (merger_loop.sh,
# writer_publish.py hand_off_credit); below the store's cap of 500 (credit_claim_batch), so a full claim never depends
# on that cap; and its GitHub inputs stay 4 GraphQL reads of 100 pull requests. One pass every 20 s then drains up to
# 72k credits an hour, far above Phase C's 2-3k/h, so a backlog after an outage clears in minutes.
BULK_CLAIM = 400
MAX_CLAIM = 500
# Pull requests per GraphQL read (credit_retries.batch_inputs: one alias per pull request).
INPUT_CHUNK = 100
# Round 1: the pass works chunk by chunk (prepare, send, acknowledge CHUNK rows, then the next), never "prepare all 400
# first": credit.sh can take ~3 s a row when it must read GitHub, and the callers kill the pass at 130 s. Every GitHub
# read, preparation and site call ends by SEND_SECONDS after the start (their own timeouts are cut to it); no new chunk
# starts unless the longest chunk so far (CHUNK_ESTIMATE before the first) still fits. What is left after that stays
# claimed and is claimed again once its 5-minute lease ends. The acknowledgements of what was sent come after, within
# the 130 s (psql answers in ms; each statement is given 8 s, and a lost session is reopened once).
CHUNK = credit_batch.MAX_ITEMS
SEND_SECONDS = 90
CHUNK_ESTIMATE = 20
PREPARE_SECONDS = 60
# A GraphQL read's own timeout (credit_retries.batch_inputs, merged_sources).
GRAPHQL_SECONDS = 15
# Round 2: the send and its acknowledgement are reserved out of the preparation time. Preparation ends at the reserve
# point, deadline - (the least a send needs: credit_batch.BATCH_MIN_SECONDS for a chunk, SINGLE_SECONDS for a single
# once the server's batch switch is known to be off) - ACK_SECONDS; the items ready then are sent, and a row still
# being prepared is stopped (its process group killed) and left to its lease. Before, preparation could use the whole
# 90 s, and a chunk prepared through the slow path finished after the last moment a send could start: 0 rows settled.
ACK_SECONDS = 5
# Round 2: a row without its merged file read in bulk (merged_sources) prepares through credit.sh's REST read and
# ledger_entry.py's raw read, 16-22 s when GitHub is slow; it gets at most this long, so one stuck read cannot hold a
# worker for PREPARE_SECONDS. Rows whose file was read in bulk are prepared first
# (round 5: across the whole claim, NO_SOURCE_PER_PASS).
FALLBACK_SECONDS = 25
# Round 3: while this pass does not know the server's batch switch, the first send may be a batch call the server
# answers batch_disabled, and then a single (SINGLE_SECONDS): the reserve covers both (BATCH_MIN_SECONDS for the batch
# call, then SINGLE_SECONDS + ACK_SECONDS = 25 s). Before, an unknown switch reserved only a batch call's 10 s + 5 s:
# with the switch off, the pass learned it with less than the 20 s a single needs left, and settled 0 rows, pass after
# pass. The switch a pass learned is kept for the next passes (MODE_FILE in the merger's root) for MODE_SECONDS, so a
# pass knows it from its start.
MODE_FILE = 'credit-batch-mode'
MODE_SECONDS = 600
# Round 4: what credit.sh's preparation writes in <payload>.ledger once the row's ledger step is done; a payload
# without it (no ledger line yet, or an older credit.sh) is not sent.
LEDGER_DONE = ('written', 'not_needed')
# Round 5: a row whose merged file has no checked local copy (merged_sources) may need credit.sh's REST read and
# ledger_entry.py's raw read: up to FALLBACK_SECONDS of a worker, and it may still end unsent (no time for its ledger
# line). The pass prepares the rows with a checked local copy first, across the whole claim (not just within a chunk),
# and at most this many of the others: 30 unreadable rows at the head of a claim no longer use up the pass while the
# 370 rows behind them never start. The rest stays claimed and is claimed again when its lease ends.
NO_SOURCE_PER_PASS = CHUNK
# Round 6: which of the rows that read GitHub (needs_read) take those NO_SOURCE_PER_PASS slots. Every claimed row gets
# the same 5-minute lease and the claim comes back in id order, so before, every pass picked the same first 30: if they
# kept failing, the rows behind them were never tried (and REST_PER_PASS, applied after the 30 were chosen, could leave
# only 4 of the 30 tried). Now the pass keeps READ_STATE_FILE in the root: the last row tried (a cursor) and, per row
# tried and not yet acknowledged, its failed tries with their times. The rows not tried yet come first, from the cursor
# on (wrapping round), then the least recently tried; at most REST_PER_PASS rows without GraphQL inputs are chosen, so
# every one of the 30 slots goes to a row that is prepared in this pass. A row that failed HOLD_TRIES times, or whose
# first failed try is HOLD_SECONDS old, is held: one ALERT line (stderr, the caller's log), listed in UNRESOLVED_FILE
# (rewritten each pass), and tried again at most once every HELD_RETRY_SECONDS. It is never dropped: it stays in the
# store, claimed and retried, until it is acknowledged. An entry is forgotten only when no claim has returned its row
# for FORGET_SECONDS (acknowledged elsewhere).
# credit_stop (035 admission 'full'): these rows are unacknowledged PR-lane credits, so they count, with no time limit,
# as before. That is kept on purpose: they are credits still owed, the cap is 5000 (in_use) and a held row is reported
# (ALERT, UNRESOLVED_FILE); not counting them would need a store change and would hide unpaid credits from the cap.
REST_PER_PASS = 4
READ_STATE_FILE = 'credit-read-state.json'
UNRESOLVED_FILE = 'credit-unresolved'
HOLD_TRIES = 6
HOLD_SECONDS = 24 * 3600
HELD_RETRY_SECONDS = 3600
FORGET_SECONDS = 48 * 3600


def wall():
    return time.time()


def bulk_on():
    return os.environ.get('OMA_CREDIT_BATCH') == '1'


def claim_size():
    value = os.environ.get('OMA_WRITER_CREDIT_CLAIM', '')
    if re.fullmatch(r'[1-9][0-9]{0,3}', value):
        return min(int(value), MAX_CLAIM)
    return BULK_CLAIM if bulk_on() else SERIAL_CLAIM


def claim(token, size=SERIAL_CLAIM):
    output = store(f'SELECT row_to_json(c) FROM merger_handoff.claim_credit({literal(token)}::uuid, {int(size)}) c;')
    rows = [json.loads(line) for line in output.splitlines()]
    for row in rows:
        if (type(row['id']) is not int or row['id'] < 1 or type(row['pr']) is not int or not 0 < row['pr'] < 10**9
                or not OID.fullmatch(row['head']) or not OID.fullmatch(row['merge'])):
            raise ValueError('invalid durable credit record')
    return rows


def credit_env(row, inputs, work, source=None):
    env = dict(os.environ, CREDIT_RETRY_FILE=os.devnull)
    for name in ('CREDIT_PR', 'CREDIT_FILES', 'MERGE_SHA', 'CREDIT_SOURCE_BLOB', 'CREDIT_SOURCE_FILE'):
        env.pop(name, None)
    if inputs is None:
        env.update(CREDIT_EXPECT_HEAD=row['head'], CREDIT_EXPECT_MERGE=row['merge'])
    else:
        pr, files = inputs
        pr_file, files_file = Path(work) / 'pr.json', Path(work) / 'files.json'
        pr_file.write_text(json.dumps(pr))
        files_file.write_text(json.dumps(files))
        env.update(CREDIT_PR=str(pr_file), CREDIT_FILES=str(files_file), MERGE_SHA=row['merge'])
        env.pop('CREDIT_EXPECT_HEAD', None)
        env.pop('CREDIT_EXPECT_MERGE', None)
        if source is not None and len(files) == 1 and files[0].get('filename') == source[0]:
            # The merged file read in bulk (merged_sources): credit.sh sends it (CREDIT_SOURCE_FILE, checked against
            # CREDIT_SOURCE_BLOB) instead of reading the merge commit from the REST API, and ledger_entry.py reads it
            # from base/<path> in this work directory instead of raw.githubusercontent.com.
            path, blob, data = source
            copy = Path(work) / 'base' / path
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(data)
            env.update(CREDIT_SOURCE_BLOB=blob, CREDIT_SOURCE_FILE=str(copy))
    return env


def settle(root, row, inputs):
    with TemporaryDirectory(prefix='writer-credit-', dir=root) as work:
        env = credit_env(row, inputs, work)
        try:
            result = subprocess.run(['bash', root / 'base/tools/credit.sh', str(row['pr'])], cwd=work,
                                    env=env, capture_output=True, timeout=60)
        except (OSError, subprocess.SubprocessError):
            return False
        return credit_acknowledged(result)


def session_members(session):
    """The live processes of this session (/proc), and their descendants: GNU timeout (credit.sh's `timeout 20 git`,
    `timeout 40 python3 ledger_entry.py`) moves itself and its command to a process group of its own, which a killpg of
    the script's group misses, but it stays in the session the script was started in. Children whose parent was killed
    keep the session too. Empty where there is no /proc."""
    stats = {}
    try:
        entries = os.listdir('/proc')
    except OSError:
        return set()
    for entry in entries:
        if not entry.isdigit():
            continue
        try:
            fields = Path(f'/proc/{entry}/stat').read_text().rsplit(')', 1)[1].split()
            stats[int(entry)] = (fields[0], int(fields[1]), int(fields[3]))   # state, parent, session
        except (OSError, ValueError, IndexError):
            continue
    members = {pid for pid, (state, _, sid) in stats.items() if sid == session and state != 'Z'}
    grew = True
    while grew:   # (a descendant that started a session of its own is still found through its parent)
        more = {pid for pid, (state, parent, _) in stats.items()
                if parent in members and pid not in members and state != 'Z'}
        members |= more
        grew = bool(more)
    return members


def kill_session(leader):
    """SIGKILL the process group and session `leader` heads (start_new_session) and every descendant, until none is
    left (a process that forked while the first kills went out is found on the next round)."""
    try:
        os.killpg(leader, signal.SIGKILL)
    except OSError:
        pass
    for _ in range(10):
        members = session_members(leader) - {os.getpid()}
        if not members:
            return
        for pid in members:
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass


def run_capped(command, seconds, **options):
    """subprocess.run in its own session, killed whole after `seconds`: a timeout must also stop the curl, gh, git or
    python a script started (subprocess.run's timeout kills only the script, and its children read on), including the
    ones GNU timeout put in a process group of their own (round 3: kill_session)."""
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          start_new_session=True, **{k: v for k, v in options.items() if k != 'input'}) as process:
        try:
            stdout, stderr = process.communicate(options.get('input'), timeout=seconds)
        except subprocess.TimeoutExpired:
            kill_session(process.pid)
            try:
                process.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                pass   # a child that left the group holds the pipes: give up on its output
            raise
    return subprocess.CompletedProcess(command, process.returncode, stdout, stderr)


def prepare(root, row, inputs, deadline=None, source=None):
    """The row's credit item exactly as credit.sh would send it (CREDIT_PREPARE), or None. Ends by deadline; a row
    without its merged file read in bulk (the slow GitHub path) gets at most FALLBACK_SECONDS.

    Round 4: credit.sh hands the payload over (whole, by a rename) only after the row's ledger line is written, or is
    not needed (no LEDGER_FILE), and says which in <payload>.ledger first. The row is sent only with both: a ledger
    step that had no time, failed or was stopped at this cap leaves no item, and the row stays claimed for a later pass
    (lib/ledgercore.ts holds a reduction's points back only from its line). With the merged file checked locally the
    ledger step reads no network and always runs; without it, it gets the time left before this cap
    (CREDIT_PREPARE_UNTIL_US, epoch microseconds, less a second). A payload handed over before a kill at the cap
    still counts: its ledger step was done."""
    cap = PREPARE_SECONDS if source is not None else FALLBACK_SECONDS
    seconds = cap if deadline is None else min(cap, deadline - time.monotonic())
    if seconds < 1:
        return None
    with TemporaryDirectory(prefix='writer-credit-', dir=root) as work:
        env = credit_env(row, inputs, work, source)
        payload = Path(work) / 'payload.json'
        env.update(OMA_CREDIT_BATCH='1', CREDIT_PREPARE=str(payload),
                   CREDIT_PREPARE_UNTIL_US=str(int((time.time() + seconds) * 1_000_000)))
        try:
            try:
                result = run_capped(['bash', root / 'base/tools/credit.sh', str(row['pr'])], seconds, cwd=work, env=env)
                if result.returncode:
                    return None
            except subprocess.TimeoutExpired:
                pass   # stopped at the cap: the payload counts if it was handed over (after its ledger step)
            marker = payload.with_name(payload.name + '.ledger')
            if not payload.is_file() or not marker.is_file() or marker.read_text().strip() not in LEDGER_DONE:
                return None
            item = json.loads(payload.read_text())
        except (OSError, ValueError, subprocess.SubprocessError):
            return None
        return item if isinstance(item, dict) and item.get('pr') == row['pr'] else None


def acknowledge(ids, token):
    """Acknowledge these claimed credits in one statement. The ids the store acknowledged (still claimed by us)."""
    ids = sorted(set(ids))
    if not ids:
        return set()
    if any(type(item) is not int or item < 1 for item in ids):
        raise ValueError('invalid durable credit id')
    output = store(f"SELECT a.i FROM unnest(ARRAY[{','.join(map(str, ids))}]::bigint[]) AS a(i) "
                   f'WHERE merger_handoff.acknowledge_credit(a.i, {literal(token)}::uuid) ORDER BY a.i;')
    acknowledged = {int(line) for line in output.split()}
    if not acknowledged <= set(ids):
        raise ValueError('unexpected acknowledgement')
    return acknowledged


def inputs_for(rows):
    by_number = {str(row['pr']).encode('ascii'): (row['head'], row['merge']) for row in rows}
    numbers = list(by_number)
    if len(numbers) <= INPUT_CHUNK:
        return batch_inputs(numbers, exact=by_number)
    inputs = {}
    for start in range(0, len(numbers), INPUT_CHUNK):
        part = numbers[start:start + INPUT_CHUNK]
        inputs.update(batch_inputs(part, exact={number: by_number[number] for number in part}))
    return inputs


SOURCE_PATH = re.compile(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")


def merged_sources(rows, inputs):
    """The merged file of each row with GraphQL inputs, read for up to INPUT_CHUNK rows in one GraphQL query (the blob
    at <merge>:<path>): {number: (path, blob id, bytes)}, kept only when the bytes hash to the blob id. Everything else
    (no answer, a binary or truncated blob, a hash that differs) is left out, and credit.sh reads GitHub for it as
    before. This replaces credit.sh's REST read of the merge commit and ledger_entry.py's raw.githubusercontent read."""
    repo = os.environ.get('REPO', '')
    wanted = []
    for row in rows:
        number = str(row['pr']).encode('ascii')
        entry = inputs.get(number)
        if entry is None or len(entry[1]) != 1:
            continue
        path = entry[1][0].get('filename', '')
        if SOURCE_PATH.fullmatch(path) and OID.fullmatch(row['merge']):
            wanted.append((number, path, row['merge']))
    if not wanted or not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', repo):
        return {}
    owner, name = repo.split('/')
    found = {}
    for start in range(0, len(wanted), INPUT_CHUNK):
        part = wanted[start:start + INPUT_CHUNK]
        variables = {'owner': owner, 'name': name}
        variables.update({f'e{i}': f'{merge}:{path}' for i, (_, path, merge) in enumerate(part)})
        query = ('query($owner:String!,$name:String!,' + ','.join(f'$e{i}:String!' for i in range(len(part)))
                 + '){ rateLimit{remaining} repository(owner:$owner,name:$name){ nameWithOwner '
                 + ' '.join(f's{i}:object(expression:$e{i}){{ ... on Blob {{ oid text isBinary isTruncated }} }}'
                            for i in range(len(part))) + ' }}')
        try:
            output = run_capped(['bash', '-c', 'gh api graphql --input -'], GRAPHQL_SECONDS,
                                input=json.dumps({'query': query, 'variables': variables}).encode())
            if output.returncode:
                continue
            response = json.loads(output.stdout)
            data = response['data']
            result = data['repository']
            if response.get('errors') or result['nameWithOwner'] != repo or data['rateLimit']['remaining'] < 1000:
                continue
            for i, (number, path, _) in enumerate(part):
                blob = result.get(f's{i}') or {}
                text, oid = blob.get('text'), blob.get('oid')
                if (blob.get('isBinary') is not False or blob.get('isTruncated') is not False
                        or not isinstance(text, str) or not isinstance(oid, str) or not OID.fullmatch(oid)):
                    continue
                data_bytes = text.encode('utf-8')
                if hashlib.sha1(b'blob %d\0' % len(data_bytes) + data_bytes).hexdigest() == oid:
                    found[number] = (path, oid, data_bytes)
        except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
            continue
    return found


def bounded(rows, inputs, used=None):
    # A delayed GitHub merge event leaves the credit queued. Keep the REST
    # fallback bounded even when the batch response is unavailable (used: the pass's count so far, kept across calls).
    used = [0] if used is None else used
    work = []
    for row in rows:
        number = str(row['pr']).encode('ascii')
        if number not in inputs:
            if used[0] >= REST_PER_PASS:
                continue
            used[0] += 1
        work.append((row, inputs.get(number)))
    return work


class Pass:
    """One bulk pass over the claimed rows: prepare, send and acknowledge CHUNK rows at a time, within the deadline."""

    def __init__(self, root, rows, token, deadline):
        self.root, self.rows, self.token, self.deadline = root, rows, token, deadline
        self.inputs, self.sources = {}, {}
        self.used = [0]          # REST fallbacks so far (bounded)
        self.memo = {}           # credit_batch's server switch, kept across chunks (and passes: MODE_FILE)
        self.carried = read_mode(root)
        if self.carried is not None:
            self.memo['disabled'] = self.carried
        self.reconnected = False
        self.settled = 0
        self.now = wall()
        self.state = read_state(root)
        self.picked = set()      # the needs_read rows order() chose (round 6)
        self.tried = []          # those whose chunk ran, in the pass's order
        self.acked = set()

    def acknowledge(self, ids):
        """acknowledge(), reopening a lost psql session once in the pass (store() opens a new one on the next call)."""
        if not ids:
            return
        try:
            done = acknowledge(ids, self.token)
        except RuntimeError:
            if self.reconnected:
                raise
            self.reconnected = True
            done = acknowledge(ids, self.token)
        self.settled += len(done)
        self.acked |= done

    def reserve_point(self):
        """When preparation ends: the deadline less the least a send needs and its acknowledgement (ACK_SECONDS). The
        server's batch switch on: a batch call; off: a single; not known yet in this pass: a batch call the server may
        answer batch_disabled, then a single (round 3)."""
        if 'disabled' not in self.memo:
            send = credit_batch.BATCH_MIN_SECONDS + credit_batch.SINGLE_SECONDS
        elif self.memo['disabled']:
            send = credit_batch.SINGLE_SECONDS
        else:
            send = credit_batch.BATCH_MIN_SECONDS
        return self.deadline - send - ACK_SECONDS

    def read_inputs(self):
        """GraphQL inputs and merged files of every INPUT_CHUNK-row group of the claim (4 + 4 reads for 400 rows), read
        before the first chunk so that the whole claim can be ordered (round 5: order). The groups are read at the same
        time, each group's two reads one after the other: at most 2 x GRAPHQL_SECONDS, as the first chunk's reads took
        before. They are not started unless they could end by the reserve point: those rows go to the bounded REST
        fallback instead."""
        if not self.rows or time.monotonic() + 2 * GRAPHQL_SECONDS > self.reserve_point():
            return

        def group_read(index):
            group = self.rows[index * INPUT_CHUNK:(index + 1) * INPUT_CHUNK]
            inputs = inputs_for(group)
            return inputs, merged_sources(group, inputs)
        groups = range((len(self.rows) - 1) // INPUT_CHUNK + 1)
        with ThreadPoolExecutor(max_workers=len(groups)) as pool:
            for inputs, sources in pool.map(group_read, groups):
                self.inputs.update(inputs)
                self.sources.update(sources)

    def needs_read(self, row):
        """Whether preparing the row may read GitHub (the slow path): no GraphQL inputs (credit.sh's REST reads), or one
        source file without its checked local copy (credit.sh's commit read, ledger_entry.py's raw read)."""
        number = str(row['pr']).encode('ascii')
        entry = self.inputs.get(number)
        if entry is None:
            return True
        files = entry[1]
        return (number not in self.sources and len(files) == 1
                and SOURCE_PATH.fullmatch(str(files[0].get('filename', ''))) is not None)

    def order(self):
        """Round 5: the claim in the order it is prepared: the rows that read nothing from GitHub first, across the whole
        claim, then at most NO_SOURCE_PER_PASS of the others (round 6: chosen in turn, see REST_PER_PASS); the first class
        keeps the claim's order (a stable sort). Before,
        rows were ordered only within each 30-row chunk: 30 unreadable rows (each held up to FALLBACK_SECONDS, then left
        unsent with no ledger line) at the head of the claim used the whole pass, and the healthy rows never started."""
        fast = [row for row in self.rows if not self.needs_read(row)]
        slow = [row for row in self.rows if self.needs_read(row)]
        # Round 6: which of the slow rows (see REST_PER_PASS): held rows only once every HELD_RETRY_SECONDS; the rows
        # never tried first, then the least recently tried, each from the cursor on, wrapping round; and at most
        # REST_PER_PASS rows without inputs, counted before the slots are filled (bounded() then drops none of them).
        tries, cursor = self.state['rows'], self.state['last']
        slow = [row for row in slow if not held(tries.get(str(row['id'])), self.now)
                or self.now - tries[str(row['id'])]['last'] >= HELD_RETRY_SECONDS]
        slow.sort(key=lambda row: ((tries.get(str(row['id'])) or {}).get('last', 0), row['id'] <= cursor, row['id']))
        picked, rest = [], REST_PER_PASS - self.used[0]
        for row in slow:
            if len(picked) >= NO_SOURCE_PER_PASS:
                break
            if str(row['pr']).encode('ascii') not in self.inputs:
                if rest <= 0:
                    continue
                rest -= 1
            picked.append(row)
        self.picked = {row['id'] for row in picked}
        return fast + picked

    def chunk(self, part):
        work = bounded(part, self.inputs, self.used)
        self.tried += [row['id'] for row, _ in work if row['id'] in self.picked]
        sources = [self.sources.get(str(row['pr']).encode('ascii')) for row, _ in work]
        cutoff = self.reserve_point()
        pool = ThreadPoolExecutor(max_workers=8)
        try:
            # (in the pass's order: rows whose merged file was read in bulk, about a second each, first)
            futures = {i: pool.submit(prepare, self.root, *work[i], deadline=cutoff, source=sources[i])
                       for i in range(len(work))}
            # At the reserve point, what is ready goes; a row still preparing is stopped by its own timeout (the same
            # cutoff) and left claimed until its lease ends.
            ready, _ = wait(futures.values(), timeout=max(0.0, cutoff - time.monotonic()))
        finally:
            pool.shutdown(wait=False, cancel_futures=True)
        items = [futures[i].result() if futures[i] in ready and futures[i].exception() is None else None
                 for i in range(len(work))]
        entries = [{'id': str(row['id']), 'item': item} for (row, _), item in zip(work, items, strict=True) if item]
        confirmed = []
        # Only an indexed answer with state ok confirms its own item (credit_batch.state): a refusal, a missing index, a
        # transport or envelope error leaves the row claimed, retried when its lease ends, as a failed credit.sh call
        # does. An item the server's batch switch made us send alone is acknowledged as soon as it is confirmed.
        for answer in credit_batch.iter_submit(entries, send=credit_batch.post, single=credit_batch.post_single,
                                               memo=self.memo):
            if answer['state'] != 'ok':
                continue
            if answer.get('single'):
                self.acknowledge([int(answer['id'])])
            else:
                confirmed.append(int(answer['id']))
        self.acknowledge(confirmed)

    def run(self):
        longest = CHUNK_ESTIMATE
        credit_batch.DEADLINE = self.deadline
        try:
            began = time.monotonic()
            if began + longest > self.deadline or began + 1 > self.reserve_point():
                return self.settled   # not enough time for a chunk: nothing is read, everything stays claimed (lease)
            self.read_inputs()
            rows = self.order()
            for start in range(0, len(rows), CHUNK):
                began = time.monotonic()
                if began + longest > self.deadline or began + 1 > self.reserve_point():
                    break   # not enough time to finish another chunk: the rest stays claimed (lease)
                self.chunk(rows[start:start + CHUNK])
                longest = max(longest, time.monotonic() - began)
        finally:
            credit_batch.DEADLINE = None
            # A switch "off" carried from an earlier pass was not asked again (no batch call was made): it is not
            # written again, so it ends after MODE_SECONDS and a later pass asks the server (it may be on by then).
            if 'disabled' in self.memo and not (self.carried and self.memo['disabled']):
                write_mode(self.root, self.memo['disabled'])
            self.record()
        return self.settled

    def record(self):
        """Round 6: keep this pass's tries for the next passes (READ_STATE_FILE), raise the ALERT of a row that became
        held and rewrite UNRESOLVED_FILE. Merged into the file as it is now, under a lock (two callers may run passes at
        once, on different rows: skip locked); a failure here never fails the pass."""
        try:
            with open(self.root / f'{READ_STATE_FILE}.lock', 'a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                state = read_state(self.root)
                rows = state['rows']
                for row_id in self.acked:
                    rows.pop(str(row_id), None)
                for row in self.rows:
                    if str(row['id']) in rows:
                        rows[str(row['id'])]['seen'] = self.now
                pr = {row['id']: row['pr'] for row in self.rows}
                for row_id in self.tried:
                    if row_id in self.acked:
                        continue
                    entry = rows.setdefault(str(row_id), {'pr': pr[row_id], 'tries': 0, 'first': self.now})
                    entry.update(tries=entry['tries'] + 1, last=self.now, seen=self.now)
                    if held(entry, self.now) and not entry.get('alerted'):
                        entry['alerted'] = True
                        print(f"ALERT writer credit {row_id} (PR {entry['pr']}): not credited after {entry['tries']} "
                              f"tries over {(self.now - entry['first']) / 3600:.1f} h; held (retried at most once an "
                              f"hour), listed in {UNRESOLVED_FILE}", file=sys.stderr, flush=True)
                if self.tried:
                    state['last'] = self.tried[-1]
                for key in [key for key, entry in rows.items() if self.now - entry.get('seen', 0) > FORGET_SECONDS]:
                    del rows[key]
                write_whole(self.root / READ_STATE_FILE, json.dumps(state, sort_keys=True) + '\n')
                stamp = lambda at: time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(at))   # noqa: E731
                # one line per held row: id, PR, failed tries, first and last failed try (UTC)
                lines = [f"{key} {entry['pr']} {entry['tries']} {stamp(entry['first'])} {stamp(entry['last'])}\n"
                         for key, entry in sorted(rows.items(), key=lambda item: int(item[0])) if held(entry, self.now)]
                write_whole(self.root / UNRESOLVED_FILE, ''.join(lines))
        except (OSError, ValueError, KeyError, TypeError):
            pass


def held(entry, now):
    """Round 6: whether a row's failed tries hold it (HOLD_TRIES tries, or HOLD_SECONDS since its first)."""
    return entry is not None and (entry['tries'] >= HOLD_TRIES or now - entry['first'] >= HOLD_SECONDS)


def read_state(root):
    """READ_STATE_FILE: {'last': the cursor (an id), 'rows': {id: {pr, tries, first, last, seen[, alerted]}}}; an
    unreadable or malformed file is an empty state (every row untried)."""
    try:
        state = json.loads((root / READ_STATE_FILE).read_text())
        rows = state['rows']
        if type(state['last']) is not int or not isinstance(rows, dict) or not all(
                key.isdigit() and type(entry.get('tries')) is int and type(entry.get('pr')) is int
                and all(isinstance(entry.get(name), (int, float)) for name in ('first', 'last', 'seen'))
                for key, entry in rows.items()):
            raise ValueError
        return state
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return {'last': 0, 'rows': {}}


def write_whole(target, text):
    part = target.with_name(f'{target.name}.{os.getpid()}')
    try:
        part.write_text(text)
        os.replace(part, target)
    finally:
        if part.exists():
            part.unlink()


def read_mode(root):
    """The server's batch switch as a pass within MODE_SECONDS learned it: True (off: batch_disabled), False (on), or
    None (not known: no file, too old, from the future, unreadable)."""
    try:
        state, at = (root / MODE_FILE).read_text().split()
        age = time.time() - float(at)
    except (OSError, ValueError):
        return None
    if state not in ('on', 'off') or not -5 < age < MODE_SECONDS:   # (a few seconds of clock step allowed)
        return None
    return state == 'off'


def write_mode(root, disabled):
    """Keep what this pass learned of the server's switch for the next passes (read_mode); written whole (rename)."""
    target = root / MODE_FILE
    part = target.with_name(f'{MODE_FILE}.{os.getpid()}')
    try:
        part.write_text(f"{'off' if disabled else 'on'} {time.time():.3f}\n")
        os.replace(part, target)
    except OSError:
        try:
            part.unlink()
        except OSError:
            pass


def send(root, rows, token, deadline):
    """Prepare, send and acknowledge the claimed rows chunk by chunk until the deadline. The number settled."""
    return Pass(root, rows, token, deadline).run()


def process(root):
    if (root / 'budget_low').exists():
        return 0, 0
    token = str(uuid.uuid4())
    if not bulk_on():
        rows = claim(token, claim_size())
        if not rows:
            return 0, 0
        work = bounded(rows, inputs_for(rows))
        settled = 0
        with ThreadPoolExecutor(max_workers=8) as pool:
            results = pool.map(lambda item: settle(root, *item), work)
            for (row, _), success in zip(work, results, strict=True):
                if success and store(f"SELECT merger_handoff.acknowledge_credit({row['id']}, {literal(token)}::uuid);") == 't':
                    settled += 1
        return len(rows), settled
    deadline = time.monotonic() + SEND_SECONDS
    with persistent():
        rows = claim(token, claim_size())
        if not rows:
            return 0, 0
        return len(rows), send(root, rows, token, deadline)


if __name__ == '__main__':
    try:
        claimed, settled = process(Path(sys.argv[1]).resolve())
        print(f'dedicated writer credits: {settled}/{claimed} acknowledged')
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError):
        print('dedicated writer credit reconciliation deferred', file=sys.stderr)
        sys.exit(1)
