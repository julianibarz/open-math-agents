import { mirrorAcceptances } from "./mirror_identity.mjs";
// The real verdict route and D1 mirror latch, with a local ledger sink and no network/catalogue files.
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { ACCEPT_SCHEMA } from "../lib/acceptshadow.ts";

const stubs = {
  "@/lib/auditstatic": "export const reductionHypotheses = () => [];",
  "@/lib/desk": "export const json = (b, status = 200) => Response.json(b, {status}); export const guarded = f => f;",
  "@/lib/catalog": `export const getProblem = id => {
    globalThis.fixture.catalogueReads++; return id === 'a' ? {id:'a', kind:'open', difficulty:5} : null;
  };`,
  "@/lib/points": `export const mergeTime = x => typeof x === 'string' && Number.isFinite(Date.parse(x)) ? Date.parse(x) : null;
    export const pointsAtMerge = (p, mergedAt, openedAt) => {
      globalThis.fixture.scored.push({id:p.id, mergedAt, openedAt}); return 7;
    };`,
  "@/lib/db": `export const deskOnline = true;
    export const verdict2 = async args => {
      const f = globalThis.fixture; f.writes.push(args);
      const duplicate = f.ledger.has(args.pr); f.ledger.set(args.pr, args);
      return {ok:true, duplicate};
    };
    export const logEvent = async (...args) => {globalThis.fixture.events.push(args); return {ok:true};};
    export const registerReduction = async () => {throw Error('unexpected reduction');};
    export const getStepsStrict = async () => [];`,
  "@/lib/team": "export const creditCandidates = async () => []; export const verdict3 = async () => {throw Error('unexpected team credit');};",
  "@/lib/stepinfo": "export const reductionFile = async () => null;",
  "@/lib/deskoffline": "export const dbDown = () => false;",
  "@/lib/site": 'export const REPO = "o/r", SITE = "https://site.test";',
  "@/lib/submitenv": "export const submitStore = () => globalThis.fixture.store;",
  "@/lib/acceptenv": "export const acceptShadowEnv = () => globalThis.fixture.accept;",
  "@/lib/ghoidc": `export const verifyWorkflowToken = async token => token === 'batch' ? {
    repository:'o/r', workflow_ref:'o/r/.github/workflows/batch-pr.yml@refs/heads/main'
  } : null;`,
  "@/lib/mergedsource": `export const claimedSource = async () => null;
    export const mergedSource = async () => {globalThis.fixture.sourceReads++; return {ok:true, src:globalThis.fixture.content};};`,
  "@/lib/mergedtrust": "export const mergedSourceTrust = () => null;",
};
registerHooks({
  resolve(s, c, next) {
    if (s in stubs) return {url: `stub:${s}`, format: "module", shortCircuit: true};
    if (s.startsWith("@/")) return next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c);
    return next(s, c);
  },
  load(u, c, next) {
    return u.startsWith("stub:") ? {format: "module", source: stubs[u.slice(5)], shortCircuit: true} : next(u, c);
  },
});
const { POST } = await import("../app/api/verdict/route.ts");

const ENV = "a".repeat(40), MIRROR = "b".repeat(40), LATER = "c".repeat(40);
const RECEIVED = "2026-12-18T00:00:00.000Z", ACCEPTED = "2026-12-19T00:00:00.000Z";
const LANDED = "2026-12-20T00:00:00.000Z";
const LINK = "https://site.test/r/1#proofs/a.lean";

function d1(db, queries) {
  const mk = (sql, args = []) => ({
    bind: (...values) => mk(sql, values),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({results: db.prepare(sql).all(...args)}),
    run: async () => db.prepare(sql).run(...args),
    _run: () => /^\s*(SELECT|WITH)/i.test(sql) ? {results: db.prepare(sql).all(...args)} : db.prepare(sql).run(...args),
  });
  return {
    prepare: sql => {queries.push(sql); return mk(sql);},
    async batch(stmts) {
      db.exec("BEGIN");
      try {const out = stmts.map(s => s._run()); db.exec("COMMIT"); return out;}
      catch (e) {db.exec("ROLLBACK"); throw e;}
    },
  };
}
async function setup(t) {
  const db = new DatabaseSync(":memory:"), queries = [], dbx = d1(db, queries);
  t.after(() => db.close());
  const store = new D1SubmitStore(dbx);
  await store.init();
  for (const sql of ACCEPT_SCHEMA) db.exec(sql);
  db.exec("ALTER TABLE sub_accept ADD COLUMN hz_key_id TEXT; ALTER TABLE sub_accept ADD COLUMN hz_seq INTEGER");
  const content = "theorem OMA.proof : True := trivial\n", sha = "d".repeat(64), blob = "e".repeat(40);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'test-agent', 'test-model', '', '', 'k', 1, 1, 'live', '[]')").run(RECEIVED);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', 'proofs/a.lean', ?, ?, 'sub1', 'd', 'p', 'h')").run(RECEIVED, blob, sha);
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run(sha, blob, Buffer.byteLength(content), content);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (1, 'sub1', 'accepted', ?)").run(ACCEPTED);
  db.prepare(`INSERT INTO sub_accept (seq, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at,
    would_credit, would_credit_sans_ledger, mirror_state) VALUES (1, 'proofs/a.lean', ?, ?, 'production', 1, ?, ?, 1, 1, 'pending')`)
    .run(sha, ENV, ACCEPTED, ACCEPTED);
  globalThis.fixture = {db, dbx, store, queries, content, accept:{db:dbx, credit:true, kill:false},
    writes:[], ledger:new Map(), events:[], scored:[], catalogueReads:0, sourceReads:0};
  queries.length = 0;
  return globalThis.fixture;
}
async function send(overrides = {}) {
  const response = await POST(new Request("https://site.test/api/verdict", {
    method:"POST", body:JSON.stringify({receipt:1, oidc:"batch", mergeSha:MIRROR, ...overrides}),
  }));
  return {status:response.status, body:await response.json()};
}

test("an accepted row waits: verdict refuses both environment and mirror SHA before any ledger work", async t => {
  const f = await setup(t);
  for (const mergeSha of [ENV, MIRROR]) {
    const r = await send({mergeSha});
    assert.equal(r.status, 409); assert.equal(r.body.error, "not_landed");
  }
  assert.equal(f.ledger.size, 0); assert.equal(f.writes.length, 0);
  assert.equal(f.catalogueReads, 0); assert.equal(f.scored.length, 0); assert.equal(f.sourceReads, 0);
});

test("mirror finality admits the exact mirror SHA as a new solve even when the caller sends modified", async t => {
  const f = await setup(t);
  assert.equal(await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED)), 1);
  assert.equal((await send({mergeSha:ENV})).status, 409);
  assert.deepEqual(await send({status:"modified", mergedAt:ACCEPTED}), {status:200, body:{ok:true, duplicate:false}});
  assert.deepEqual(f.writes, [{problem:"a", handle:"alice", pr:LINK, verdict:"accepted", polarity:"proof",
    agent:"test-agent", model:"test-model", points:7}]);
  assert.equal(f.events.length, 0, "new-only mirror admission must not become a shorter-proof event");
  assert.deepEqual(f.scored, [{id:"a", mergedAt:Date.parse(LANDED), openedAt:RECEIVED}]);
  assert.equal(f.sourceReads, 0, "the route uses the signed receipt body, without fetching GitHub");
});

test("duplicate mirror and verdict reports preserve one stable receipt credit", async t => {
  const f = await setup(t);
  await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED));
  await send();
  assert.equal(await f.store.mirrored(mirrorAcceptances(f.db, [1]), LATER, new Date("2026-12-21T00:00:00.000Z")), 0);
  assert.deepEqual(await send(), {status:200, body:{ok:true, duplicate:true}});
  assert.equal(f.ledger.size, 1); assert.deepEqual([...f.ledger.keys()], [LINK]);
  assert.equal((await send({mergeSha:LATER})).status, 409);
  const row = {...f.db.prepare("SELECT landed_sha, landed_at FROM sub_queue WHERE seq = 1").get()};
  assert.deepEqual(row, {landed_sha:MIRROR, landed_at:LANDED});
});

test("a later catalogue edit or empty history cannot un-finalize an OIDC acceptance", async t => {
  const f = await setup(t);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM main_sync_hist").get().n, 0, "OIDC acceptance has no environment history row");
  await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED));
  f.db.prepare("INSERT INTO main_sync_hist (commit_sha, first_at, last_at, catalogue) VALUES (?, ?, ?, ?)")
    .run(LATER, LANDED, LANDED, '{"content/proposals":"changed"}');
  f.queries.length = 0;
  assert.equal((await send()).status, 200);
  f.db.exec("DROP TABLE main_sync_hist");
  assert.deepEqual(await send(), {status:200, body:{ok:true, duplicate:true}});
  assert.ok(f.queries.every(sql => !/\bmain_sync(?:_hist)?\b/.test(sql)), "the verdict never consults index/history clocks or catalogue fingerprints");
  assert.equal(f.ledger.size, 1);
});

test("credit switch off retains the prior refusal for accepted receipts and the ordinary landing path", async t => {
  const f = await setup(t);
  await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED));
  f.accept.credit = false;
  const off = await send();
  assert.equal(off.status, 409); assert.equal(off.body.error, "not_landed");
  assert.equal(f.writes.length, 0);
  f.db.exec("UPDATE sub_queue SET state = 'landed' WHERE seq = 1");
  assert.deepEqual(await send({status:"modified"}), {status:200, body:{ok:true}});
  assert.deepEqual(f.events, [["shorter", "a", "alice", LINK]]);
});
