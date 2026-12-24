// Real D1 queue SQL against node:sqlite, fed the shell suite's actual reports.
// Standalone (including node --test): generate local fixtures when none were supplied.
import assert from 'node:assert/strict';
import { DatabaseSync } from 'node:sqlite';
import { readFileSync, mkdtempSync, rmSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { tmpdir } from 'node:os';
import { execFileSync } from 'node:child_process';
import { D1SubmitStore } from '../lib/submitstore.ts';
import { parseResults } from '../lib/submitcore.ts';

const fixtures = process.env.SITE_STRAGGLER_FIXTURES ? resolve(process.env.SITE_STRAGGLER_FIXTURES)
  : mkdtempSync(`${tmpdir()}/site-stragglers-store-`);
if (!process.env.SITE_STRAGGLER_FIXTURES) {
  process.on('exit', () => rmSync(fixtures, { recursive: true, force: true }));
  execFileSync('bash', [fileURLToPath(new URL('./test_site_stragglers.sh', import.meta.url)), '--store-fixtures'], {
    env: { ...process.env, SITE_STRAGGLER_FIXTURES: fixtures }, stdio: 'inherit',
  });
}
function d1(db) {
  const mk = (sql, args = []) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => ({ meta: { changes: db.prepare(sql).run(...args).changes } }),
    _run: () => /^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) }
      : { meta: { changes: db.prepare(sql).run(...args).changes } },
  });
  return { prepare: mk, async batch(stmts) {
    db.exec('BEGIN');
    try { const out = stmts.map(s => s._run()); db.exec('COMMIT'); return out; }
    catch (e) { db.exec('ROLLBACK'); throw e; }
  } };
}
const at = seconds => new Date(seconds * 1000);
const far = '2100-01-01T00:00:00.000Z';
const row = (db, seq = 2) => db.prepare('SELECT * FROM sub_queue WHERE seq = ?').get(seq);
const report = name => readFileSync(`${fixtures}/${name}/api`, 'utf8').trim().split('\n')
  .map(JSON.parse).filter(x => x.action === 'report').flatMap(x => x.results).filter(x => x.seq > 1);
async function fixture(paths = ['statements/n1.lean']) {
  const db = new DatabaseSync(':memory:'); const dbx = d1(db); const store = new D1SubmitStore(dbx);
  await store.head();
  db.prepare('INSERT INTO sub_submissions VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)')
    .run('sub', 'alice', at(1).toISOString(), 'test', 'test', '', '', 'test', paths.length, paths.length, 'queued', '[]');
  for (let i = 0; i < paths.length; i++) {
    const seq = i + 2, hash = String(seq).repeat(64), blob = String(seq).repeat(40);
    db.prepare('INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)').run(hash, blob, 5, 'proof');
    db.prepare('INSERT INTO sub_receipts VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)')
      .run(seq, at(1).toISOString(), 'alice', paths[i], blob, hash, 'sub', 'sig', '0'.repeat(64), hash);
    db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, 'sub', 'queued', ?)").run(seq, at(1).toISOString());
    db.prepare('INSERT INTO sub_taken (sha256, path, seq, handle) VALUES (?, ?, ?, ?)').run(hash, paths[i], seq, 'alice');
  }
  return { db, dbx, store };
}
const first = 'c197001020300001', second = 'c197001020500002';
{
  const { db, store } = await fixture();
  assert.equal((await store.claim(10, 8e6, first, 3600, at(98200), far))[0].attempts, 1);
  const r = parseResults(report('remote_timeout'));
  assert.equal(r[0].outcome, 'fault');
  assert.ok(r[0].retryAt, 'fault retryAt survives API parsing');
  assert.equal((await store.report(first, r, at(100000)))[0].ok, true);
  assert.equal(row(db).state, 'queued'); assert.equal(row(db).attempts, 1);
  assert.equal(row(db).retry_at, at(100900).toISOString());
  assert.match(row(db).reason, /straggler release: try 1/);
  await store.report(first, r, at(100001));
  assert.equal(row(db).attempts, 1, 'report replay cannot consume another try');
  assert.deepEqual(await store.claim(10, 8e6, 'claimtooearly', 3600, at(100899), far), []);
  assert.deepEqual(await store.claim(10, 8e6, first, 3600, at(100901), far), [], 'the same claim never acquires again after expiry');
  const next = await store.claim(10, 8e6, second, 3600, at(100901), far);
  assert.equal(next[0].attempts, 2); assert.ok(next[0].claims.includes(first));
  const terminal = parseResults(report('second'));
  assert.equal((await store.report(second, terminal, at(102701)))[0].ok, true);
  assert.equal(row(db).state, 'rejected'); assert.equal(row(db).attempts, 2);
  const visible = (await store.submission('sub')).receipts[0];
  assert.equal(visible.state, 'rejected');
  assert.match(visible.reason, /gave up after 2 tries in different claims/);
  assert.equal(db.prepare('SELECT COUNT(*) n FROM sub_taken').get().n, 0);
  assert.deepEqual(await store.claim(10, 8e6, 'claimthird', 3600, at(200000), far), []);
  db.close();
}
{
  const { db, store } = await fixture();
  await store.claim(10, 8e6, first, 3600, at(98200), far);
  await store.report(first, parseResults(report('late_next')), at(100000));
  assert.equal(row(db).retry_at, at(100900).toISOString(), 'a distant lane deadline cannot extend the delay');
  assert.equal((await store.claim(10, 8e6, 'claimnextlane', 3600, at(100901), far))[0].attempts, 2, 'a different claim of this lane may take the file after expiry');
  db.close();
}
{
  const { db, store } = await fixture(['statements/root.lean', 'proofs/root.R1.H1.lean', 'reductions/root.R1.lean']);
  await store.claim(10, 8e6, first, 3600, at(98200), far);
  await store.report(first, parseResults(report('closure')), at(100000));
  const next = await store.claim(10, 8e6, second, 3600, at(100901), far);
  assert.deepEqual(next.map(f => f.attempts), [2, 1, 1]);
  await store.report(second, parseResults(report('closure_second')), at(102701));
  assert.deepEqual([2, 3, 4].map(seq => row(db, seq).state), ['rejected', 'queued', 'queued']);
  assert.deepEqual([2, 3, 4].map(seq => row(db, seq).attempts), [2, 0, 0]);
  assert.deepEqual((await store.submission('sub')).receipts.map(f => f.state), ['rejected', 'queued', 'queued']);
  db.close();
}
// Existing ordinary fault/defer payloads retain their parsing and counter rules.
{
  const ordinary = [{ seq: 2, outcome: 'fault', reason: 'oom', retryAt: at(100900).toISOString() }];
  assert.deepEqual(parseResults(ordinary), [{ seq: 2, outcome: 'fault', reason: 'oom' }]);
  const { db, store } = await fixture();
  await store.claim(10, 8e6, first, 3600, at(98200), far);
  await store.report(first, parseResults(ordinary), at(100000));
  assert.equal(row(db).attempts, 1); assert.equal(row(db).retry_at, null);
  await store.claim(10, 8e6, second, 3600, at(100001), far);
  await store.report(second, [{ seq: 2, outcome: 'defer', reason: 'blocked', retryAt: at(100900).toISOString() }], at(100001));
  assert.equal(row(db).attempts, 1); db.close();
}
// Deferrals refund attempts, but never the claims history used by the lane's >3 guard.
{
  const { db, store } = await fixture();
  for (let i = 0; i < 4; i++) {
    const claim = `claimhistory${i}`, now = at(100000 + i);
    const [f] = await store.claim(10, 8e6, claim, 3600, now, far);
    assert.equal(f.attempts, 1);
    assert.equal(f.claims.length, i + 1, 'history includes the current claim');
    if (i < 3) await store.report(claim, [{ seq: 2, outcome: 'defer', reason: 'waiting' }], now);
  }
  assert.equal(row(db).state, 'claimed'); db.close();
}
// Canonical path: a real hz1 Lean timeout records slow and keeps its try; the
// next claim's alone_due file waits >20 min for other checks, then runs locally.
{
  const { db, store } = await fixture();
  await store.claim(10, 8e6, first, 3600, at(98200), far);
  const timeout = parseResults(report('remote_timeout'));
  assert.equal(timeout[0].slow, true); assert.equal(timeout[0].needsLocal, true);
  await store.report(first, timeout, at(100000));
  const [next] = await store.claim(10, 8e6, second, 3600, at(100901), far);
  assert.equal(next.slow, 1); assert.equal(next.attempts, 2);
  const local = parseResults(report('canonical_second').filter(r => r.seq === 2));
  assert.equal(local.length, 1); assert.equal(local[0].outcome, 'landed');
  assert.equal(local[0].slow, undefined);
  await store.report(second, local, at(102701));
  assert.equal(row(db).state, 'landed');
  assert.equal((await store.submission('sub')).receipts[0].state, 'landed');
  db.close();
}
// Send age, sync holds, outages and NOLOCAL do not spend a try or reject.
for (const name of ['one', 'sync_stall', 'outage_lost', 'outage_deadline', 'outage_stop', 'hosted']) {
  const { db, store } = await fixture();
  await store.claim(10, 8e6, first, 3600, at(98200), far);
  const results = parseResults(report(name));
  assert.equal(results[0].outcome, 'defer', name);
  assert.equal(results[0].slow, undefined, name);
  await store.report(first, results, at(100000));
  assert.equal(row(db).state, 'queued', name);
  assert.equal(row(db).attempts, 0, name);
  assert.equal((await store.submission('sub')).receipts[0].state, 'queued', name);
  db.close();
}
// Locally verified non-Lean/trial results carry no release or slow hint.
for (const name of ['timeout_local', 'timeout_trial', 'timeout_lean_local']) {
  const results = parseResults(report(name));
  assert.equal(results[0].outcome, 'landed', name);
  assert.equal(results[0].slow, undefined, name);
}
// A shadow row is input to the production report/credit SQL under test. These
// are the columns those methods use; receipt signature verification is upstream.
function shadow(db, claim = first, seq = 2) {
  db.exec(`CREATE TABLE IF NOT EXISTS sub_accept (seq INTEGER PRIMARY KEY, claim TEXT,
    would_credit INTEGER, would_credit_sans_ledger INTEGER, refuse_reason TEXT, updated_at TEXT,
    sig_ok INTEGER, key_id TEXT, env_commit TEXT, accepted_at TEXT,
    mirror_state TEXT, mirror_sha TEXT, mirror_at TEXT)`);
  db.prepare(`INSERT OR REPLACE INTO sub_accept (seq, claim, would_credit, would_credit_sans_ledger,
    sig_ok, key_id, env_commit, accepted_at) VALUES (?, ?, 1, 1, 1, 'production', ?, ?)`)
    .run(seq, claim, 'e'.repeat(40), at(99999).toISOString());
}
const acceptRow = (db, seq = 2) => db.prepare('SELECT * FROM sub_accept WHERE seq = ?').get(seq);
async function noCredit(db, dbx, store, claim, now = at(100001)) {
  await dbx.batch(store.acceptCreditStmts(2, claim, now));
  assert.equal(row(db).credit, null);
  assert.equal(acceptRow(db).mirror_state, null);
  assert.deepEqual(await store.owed(now, 10, true), []);
  assert.equal(await store.credit([{ seq: 2, credit: 'ok' }], now), 0);
  assert.equal(db.prepare('SELECT COALESCE(SUM(decided), 0) n FROM sub_waste_hours').get().n, 0);
}
// Both release outcomes clear earlier shadows, and both refuse later live credit
// even if a stale caller presents a would-credit row after the release.
for (const name of ['remote_timeout', 'second']) {
  const { db, dbx, store } = await fixture();
  await store.claim(10, 8e6, first, 3600, at(98200), far);
  shadow(db);
  assert.equal((await store.report(first, parseResults(report(name)), at(100000)))[0].ok, true);
  assert.equal(acceptRow(db).would_credit, 0);
  assert.equal(acceptRow(db).would_credit_sans_ledger, 0);
  assert.equal(acceptRow(db).refuse_reason, 'straggler_released');
  await noCredit(db, dbx, store, first);
  shadow(db); // deliberately stronger than ACCEPT_UPSERT's existing not_held refusal
  await noCredit(db, dbx, store, first);
  if (name === 'remote_timeout') {
    await store.claim(10, 8e6, second, 3600, at(100901), far);
    await noCredit(db, dbx, store, first, at(100902));
    await noCredit(db, dbx, store, second, at(100902)); // old claim's shadow cannot credit the new holder
    shadow(db, second);
    await store.report(first, parseResults(report(name)), at(100903));
    assert.equal(acceptRow(db).would_credit, 1, 'old release replay cannot clear the new holder');
    await dbx.batch(store.acceptCreditStmts(2, second, at(100904)));
    assert.equal(row(db).state, 'accepted');
    assert.equal((await store.owed(at(100905), 10, true)).length, 1);
    assert.equal(db.prepare('SELECT SUM(decided) n FROM sub_waste_hours').get().n, 1);
  }
  db.close();
}
// The dependent deferral clears its shadow too, while keeping the attempt refund.
{
  const { db, store } = await fixture(['statements/root.lean', 'proofs/root.R1.H1.lean', 'reductions/root.R1.lean']);
  await store.claim(10, 8e6, first, 3600, at(98200), far);
  shadow(db, first, 3);
  await store.report(first, parseResults(report('closure')), at(100000));
  assert.equal(acceptRow(db, 3).would_credit, 0);
  assert.equal(row(db, 3).attempts, 0);
  db.close();
}
// All or nothing: a failed queue transition must roll the shadow invalidation back.
{
  const { db, store } = await fixture();
  await store.claim(10, 8e6, first, 3600, at(98200), far); shadow(db);
  db.exec("CREATE TRIGGER fail_release BEFORE UPDATE OF state ON sub_queue BEGIN SELECT RAISE(ABORT, 'fixture release failure'); END");
  await assert.rejects(store.report(first, parseResults(report('remote_timeout')), at(100000)), /fixture release failure/);
  assert.equal(row(db).state, 'claimed'); assert.equal(acceptRow(db).would_credit, 1);
  db.close();
}
// An accept already made final cannot be released or credited twice by a retry.
{
  const { db, dbx, store } = await fixture();
  await store.claim(10, 8e6, first, 3600, at(98200), far); shadow(db);
  await dbx.batch(store.acceptCreditStmts(2, first, at(99999)));
  for (const name of ['remote_timeout', 'second']) {
    assert.equal((await store.report(first, parseResults(report(name)), at(100000)))[0].ok, false);
    assert.equal(row(db).state, 'accepted'); assert.equal(acceptRow(db).would_credit, 1);
    assert.equal(acceptRow(db).mirror_state, 'pending');
  }
  await dbx.batch(store.acceptCreditStmts(2, first, at(100001)));
  assert.equal(db.prepare('SELECT SUM(decided) n FROM sub_waste_hours').get().n, 1);
  assert.equal(await store.credit([{ seq: 2, credit: 'ok' }], at(100001)), 1);
  assert.equal(await store.credit([{ seq: 2, credit: 'ok' }], at(100002)), 0);
  db.close();
}
console.log('site stragglers store: claim/report policy, timeout hints, shadow invalidation, late credit, replay and atomicity passed');
