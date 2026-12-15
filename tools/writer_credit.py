"""Settle durable writer credits through the existing idempotent credit path.

Two transports, chosen by OMA_CREDIT_BATCH (the bulk credit switch of tools/credit_batch.py, off by default):
- off (today): one tools/credit.sh call per claimed row, 32 rows a pass, one acknowledgement statement per credit.
- on (Phase C1b): every claimed row is prepared by credit.sh (CREDIT_PREPARE: the same ownership and source checks,
  nothing sent), the items go through credit_batch (chunks of 30 to /api/verdict/batch with per-item answers; the
  server's batch_disabled answer falls back to the single endpoint), and the rows whose own item the site acknowledged
  are acknowledged in the store with one statement per chunk, over one persistent connection.

Claim size (OMA_WRITER_CREDIT_CLAIM, 1..500): 32 with the switch off; BULK_CLAIM with it on. The store caps it again
(035 effective_limits: 32 unless the sole publisher is in use, then publisher_limits.credit_claim_batch, 500).
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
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
# No new chunk is sent after this long: unsent rows stay claimed and are claimed again once their lease ends.
SEND_SECONDS = 90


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


def credit_env(row, inputs, work):
    env = dict(os.environ, CREDIT_RETRY_FILE=os.devnull)
    for name in ('CREDIT_PR', 'CREDIT_FILES', 'MERGE_SHA'):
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


def prepare(root, row, inputs):
    """The row's credit item exactly as credit.sh would send it (CREDIT_PREPARE), or None."""
    with TemporaryDirectory(prefix='writer-credit-', dir=root) as work:
        env = credit_env(row, inputs, work)
        payload = Path(work) / 'payload.json'
        env.update(OMA_CREDIT_BATCH='1', CREDIT_PREPARE=str(payload))
        try:
            result = subprocess.run(['bash', root / 'base/tools/credit.sh', str(row['pr'])], cwd=work,
                                    env=env, capture_output=True, timeout=60)
            if result.returncode or not payload.is_file():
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


def bounded(rows, inputs):
    # A delayed GitHub merge event leaves the credit queued. Keep the REST
    # fallback bounded even when the batch response is unavailable.
    fallback = 0
    work = []
    for row in rows:
        number = str(row['pr']).encode('ascii')
        if number not in inputs:
            if fallback >= 4:
                continue
            fallback += 1
        work.append((row, inputs.get(number)))
    return work


def send(root, work, token, deadline):
    """Prepare every row, send the items in chunks and acknowledge each chunk's confirmed items together. Settled."""
    with ThreadPoolExecutor(max_workers=8) as pool:
        items = list(pool.map(lambda item: prepare(root, *item), work))
    entries = [{'id': str(row['id']), 'item': item} for (row, _), item in zip(work, items, strict=True) if item]
    settled, confirmed, answered = 0, [], 0
    # Only an indexed answer with state ok confirms its own item (credit_batch.state): a refusal, a missing index, a
    # transport or envelope error leaves the row claimed, retried when its lease ends, as a failed credit.sh call does.
    for answer in credit_batch.iter_submit(entries, send=credit_batch.post, single=credit_batch.post_single):
        answered += 1
        if answer['state'] == 'ok':
            confirmed.append(int(answer['id']))
        if answered % credit_batch.MAX_ITEMS == 0 or answered == len(entries):
            settled += len(acknowledge(confirmed, token))
            confirmed = []
            if time.monotonic() >= deadline:
                break
    return settled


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
        return len(rows), send(root, bounded(rows, inputs_for(rows)), token, deadline)


if __name__ == '__main__':
    try:
        claimed, settled = process(Path(sys.argv[1]).resolve())
        print(f'dedicated writer credits: {settled}/{claimed} acknowledged')
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError):
        print('dedicated writer credit reconciliation deferred', file=sys.stderr)
        sys.exit(1)
