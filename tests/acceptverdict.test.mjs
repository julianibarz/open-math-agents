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
    globalThis.fixture.catalogueReads++; return id === 'a' ? globalThis.fixture.problem ?? {id:'a', kind:'open', difficulty:5} : null;
  };`,
  "@/data/utility.json": "export default {};",
  "@/lib/points": `import { mergeTime, pointsAtMerge as realPoints } from '${new URL("../lib/points.ts", import.meta.url).href}';
    export * from '${new URL("../lib/points.ts", import.meta.url).href}';
    export { mergeTime };
    export const pointsAtMerge = (p, mergedAt, openedAt) => {
      globalThis.fixture.scored.push({id:p.id, mergedAt, openedAt});
      return globalThis.fixture.problem ? realPoints(p, mergedAt, openedAt) : 7;
    };`,
  "@/lib/db": `export const deskOnline = true;
    export const verdict2 = async args => {
      const f = globalThis.fixture; f.writes.push(args);
      if (f.creditSink) return f.creditSink(args);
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
const { d1CreditBatch, DESK_D1_SCHEMA } = await import("../lib/deskd1.ts");
const { applyProfileSlice } = await import("../lib/ledgercore.ts");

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

// Exercise a real idempotent credit store and the profile's actual merge function without sockets.
// The ordinary database-profile read is represented by its persisted solution rows.
async function withCreditStore(t) {
  const f = await setup(t);
  f.db.exec(DESK_D1_SCHEMA);
  f.creditSink = async args => (await d1CreditBatch(f.dbx, [{ fn: "verdict2", args }]))[0].body;
  await f.creditSink({ problem: "previous", handle: "alice", pr: "https://site.test/r/99#proofs/previous.lean",
    verdict: "accepted", polarity: "proof", points: 12 });
  f.profile = () => {
    const solutions = f.db.prepare("SELECT * FROM oma_desk_solutions WHERE handle = 'alice' AND verdict = 'accepted'").all();
    const p = { handle: "alice", solutions, points: solutions.reduce((n, s) => n + s.points, 0), events: [], live: [], claims: 0 };
    return applyProfileSlice(p, "alice", { name: "alice", rows: [], events: [], closures: [] }, () => false);
  };
  return f;
}

test("pending acceptance and requeue never add or subtract visible profile points, even with legacy credit labels", async t => {
  for (const credit of [null, "owed", "held", "withheld", "ok", "refused"]) {
    const f = await withCreditStore(t), ids = mirrorAcceptances(f.db, [1]);
    f.db.prepare("UPDATE sub_queue SET credit = ? WHERE seq = 1").run(credit);
    const before = f.profile();
    assert.equal(before.points, 12);
    assert.deepEqual(await f.store.owed(new Date(LANDED), 10, true), []);
    assert.equal((await send()).status, 409);
    assert.equal(await f.store.mirrorRequeue(ids, "basis_changed", new Date(LANDED)), ["ok", "refused"].includes(credit) ? 0 : 1);
    assert.deepEqual(f.profile(), before, `${credit}: no provisional credit or loss of previous points`);
    assert.equal(f.writes.length, 0);
  }
});

test("mirror, real landing, replays and owed sweep settle the same receipt exactly once and preserve profile points", async t => {
  for (const first of ["mirror", "real landing after requeue"]) {
    const f = await withCreditStore(t), ids = mirrorAcceptances(f.db, [1]), now = new Date(LANDED);
    const claim = "c20261220000000abcd";
    const land = () => f.store.report(claim, [{ seq: 1, outcome: "landed", sha: MIRROR }], now);
    if (first === "mirror") {
      assert.equal(await f.store.mirrored(ids, MIRROR, now, LANDED), 1);
      assert.deepEqual(await land(), [{ seq: 1, ok: false }], "real landing cannot overwrite a mirrored acceptance");
    } else {
      assert.equal(await f.store.mirrorRequeue(ids, "basis_changed", now), 1);
      assert.deepEqual((await f.store.claim(1, 10000, claim, 3600, now, LANDED)).map(x => x.seq), [1]);
      assert.deepEqual(await land(), [{ seq: 1, ok: true }]);
      assert.equal(await f.store.mirrored(ids, MIRROR, now, LANDED), 0, "a stale mirror cannot overwrite the real landing");
    }
    assert.equal(f.profile().points, 12, "landing alone is not a paid score");
    const due = () => f.store.owed(now, 10, true);
    assert.deepEqual((await due()).map(x => [x.seq, x.landedSha]), [[1, MIRROR]]);
    assert.deepEqual((await f.store.owed(now, 10)).map(x => x.seq), first === "mirror" ? [] : [1], "OFF keeps the ordinary landing sweep");
    // Credit succeeds but its queue acknowledgement is lost: the next sweep resends the same receipt URL.
    assert.equal((await send()).status, 200);
    assert.equal(f.profile().points, 19);
    assert.equal(await f.store.mirrored(ids, LATER, now, LANDED), 0);
    await land();
    assert.deepEqual((await due()).map(x => [x.seq, x.landedSha]), [[1, MIRROR]]);
    assert.equal((await send()).status, 200);
    assert.equal(await f.store.credit([{ seq: 1, credit: "ok" }], now), 1);
    const paid = f.profile();
    assert.equal(paid.points, 19);
    assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
    assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_events WHERE detail = ?").get(LINK).n, 1);
    assert.equal(await f.store.mirrorRequeue(ids, "basis_changed", now), 0);
    assert.equal(await f.store.mirrored(ids, LATER, now, LANDED), 0);
    await land();
    assert.equal(await f.store.credit([{ seq: 1, credit: "owed" }], now), 0);
    assert.deepEqual(await due(), []);
    assert.deepEqual(f.profile(), paid, "a requeue or landing replay cannot lower or duplicate paid points");
  }
});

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
  assert.equal(await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED), LANDED), 1);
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
  await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED), LANDED);
  await send();
  assert.equal(await f.store.mirrored(mirrorAcceptances(f.db, [1]), LATER, new Date("2026-12-21T00:00:00.000Z"), "2026-12-21T00:00:00.000Z"), 0);
  assert.deepEqual(await send(), {status:200, body:{ok:true, duplicate:true}});
  assert.equal(f.ledger.size, 1); assert.deepEqual([...f.ledger.keys()], [LINK]);
  assert.equal((await send({mergeSha:LATER})).status, 409);
  const row = {...f.db.prepare("SELECT landed_sha, landed_at FROM sub_queue WHERE seq = 1").get()};
  assert.deepEqual(row, {landed_sha:MIRROR, landed_at:LANDED});
});

test("a delayed mirror report scores at the commit time before catalogue reclassification", async t => {
  const f = await setup(t), reported = "2026-12-22T00:00:00.000Z";
  f.problem = {id:"a", kind:"known", difficulty:60, was:{kind:"open", until:"2026-12-21T00:00:00.000Z"}};
  const { pointsAtMerge } = await import("../lib/points.ts");
  assert.equal(pointsAtMerge(f.problem, Date.parse(reported)), 37, "the late-report clock would under-credit the proof");
  assert.equal(await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(reported), LANDED), 1);
  assert.deepEqual({...f.db.prepare("SELECT landed_at, updated_at FROM sub_queue WHERE seq = 1").get()},
    {landed_at:LANDED, updated_at:reported});
  assert.equal(f.db.prepare("SELECT mirror_at FROM sub_accept WHERE seq = 1").get().mirror_at, reported);
  assert.equal((await send({mergedAt:reported})).status, 200);
  assert.equal(f.writes[0].points, 56, "the persisted commit time preserves the former open-problem score");
  assert.deepEqual(f.scored, [{id:"a", mergedAt:Date.parse(LANDED), openedAt:RECEIVED}]);
});

test("supplied mirror commit times are bounded by acceptance and report time", async t => {
  const f = await setup(t), ids = mirrorAcceptances(f.db, [1]), reportTime = new Date(LANDED);
  const snapshot = () => JSON.stringify([f.db.prepare("SELECT * FROM sub_queue").all(), f.db.prepare("SELECT * FROM sub_accept").all()]);
  const before = snapshot();
  for (const at of [null, "", "not-a-date", "2026-12-18T23:59:59.999Z", "2026-12-20T00:00:00.001Z"]) {
    assert.equal(await f.store.mirrored(ids, MIRROR, reportTime, at), 0, String(at));
    assert.equal(snapshot(), before, "invalid time must not partly finalize either table");
  }
  assert.equal(await f.store.mirrored(ids, MIRROR, reportTime, "2026-12-19T01:00:00+01:00"), 1);
  assert.equal(f.db.prepare("SELECT landed_at FROM sub_queue WHERE seq = 1").get().landed_at, ACCEPTED);
});

test("an omitted mirror time uses report time without bypassing the acceptance bound or replay latch", async t => {
  const f = await setup(t), ids = mirrorAcceptances(f.db, [1]), reported = new Date(LANDED);
  assert.equal(await f.store.mirrored(ids, MIRROR, new Date(Date.parse(ACCEPTED) - 1)), 0);
  assert.equal(f.db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 1").get().mirror_state, "pending");
  assert.equal(await f.store.mirrored(ids, MIRROR, reported), 1);
  assert.deepEqual({ ...f.db.prepare("SELECT landed_at, updated_at FROM sub_queue WHERE seq = 1").get() },
    { landed_at: LANDED, updated_at: LANDED });
  assert.equal(await f.store.mirrored(ids, MIRROR, new Date(reported.getTime() + 60_000)), 0);
  assert.equal(f.db.prepare("SELECT landed_at FROM sub_queue WHERE seq = 1").get().landed_at, LANDED);
});

test("the persisted acceptance lower bound retains millisecond precision", async t => {
  const f = await setup(t), acceptedAt = "2026-12-19T00:00:00.500Z";
  f.db.prepare("UPDATE sub_accept SET accepted_at = ? WHERE seq = 1").run(acceptedAt);
  const ids = mirrorAcceptances(f.db, [1]);
  for (const at of ["2026-12-19T00:00:00Z", "2026-12-19T00:00:00.499Z"]) {
    assert.equal(await f.store.mirrored(ids, MIRROR, new Date(LANDED), at), 0);
    assert.equal(f.db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 1").get().mirror_state, "pending");
    assert.equal(f.db.prepare("SELECT landed_at FROM sub_queue WHERE seq = 1").get().landed_at, null);
  }
  assert.equal(await f.store.mirrored(ids, MIRROR, new Date(LANDED), acceptedAt), 1);
  assert.equal(f.db.prepare("SELECT landed_at FROM sub_queue WHERE seq = 1").get().landed_at, acceptedAt);
});

test("later main edits or empty history cannot un-finalize an OIDC acceptance", async t => {
  const f = await setup(t);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM main_sync_hist").get().n, 0, "OIDC acceptance has no environment history row");
  await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED), LANDED);
  f.db.prepare("INSERT INTO main_sync_hist (commit_sha, first_at, last_at, rules) VALUES (?, ?, ?, ?)")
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
  await f.store.mirrored(mirrorAcceptances(f.db, [1]), MIRROR, new Date(LANDED), LANDED);
  f.accept.credit = false;
  const off = await send();
  assert.equal(off.status, 409); assert.equal(off.body.error, "not_landed");
  assert.equal(f.writes.length, 0);
  f.db.exec("UPDATE sub_queue SET state = 'landed' WHERE seq = 1");
  assert.deepEqual(await send({status:"modified"}), {status:200, body:{ok:true}});
  assert.deepEqual(f.events, [["shorter", "a", "alice", LINK]]);
});
