// Three credit modes through the real env readers, queue/verdict/receipt/status routes and SQLite credit ledger.
// No sockets or catalogue files: only external auth, signature verification and source/profile adapters are stubbed.
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { mirrorAcceptances } from "./mirror_identity.mjs";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, {get: (_, k) => globalThis.__creditEnv?.[k]});",
  "@/lib/auditstatic": "export const reductionHypotheses = () => [];",
  "@/lib/desk": "export const json = (b, status = 200) => Response.json(b, {status}); export const guarded = f => f;",
  "@/lib/catalog": "export const getProblem = id => id === 'a' ? {id:'a', kind:'open', difficulty:5} : null;",
  "@/data/utility.json": "export default {};",
  "@/lib/points": `export * from '${new URL("../lib/points.ts", import.meta.url).href}';
    export const pointsAtMerge = () => 7;`,
  "@/lib/db": `export const deskOnline = true;
    export const verdict2 = args => globalThis.__creditFixture.creditSink(args);
    export const logEvent = async () => ({ok:true});
    export const registerReduction = async () => {throw Error('unexpected reduction');};
    export const getStepsStrict = async () => [];`,
  "@/lib/team": "export const creditCandidates = async () => []; export const verdict3 = async () => {throw Error('unexpected team credit');};",
  "@/lib/stepinfo": "export const reductionFile = async () => null;",
  "@/lib/deskoffline": "export const dbDown = () => false;",
  "@/lib/site": 'export const REPO = "o/r", SITE = "https://site.test";',
  "next/server": "export const NextResponse = {json: (b, init) => Response.json(b, init)};",
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (_k, _t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__creditFixture.store;
    export const submitLive = async () => true; export const submitLiveStrict = submitLive;
    export const submitRestoreGuard = async () => ({closed:false, checkpoint:null});
    export const submitRestoreGuardStrict = submitRestoreGuard;
    export const submitSeqMark = {floor:async () => 0, strictFloor:async () => 0, seen:async () => {}};
    export const mainIndexMaxAgeMs = () => 1800000;`,
  "@/lib/hzreceipt": `export const parseReceiptKeys = async () => new Map();
    export const verifyReceipt = async () => ({ok:true, record:{key_id:'production', seq:1,
      verdict:'accepted', prereqs:[], checker_sha256:'c'.repeat(64)}});`,
  "@/lib/ghoidc": `export const PR_INGEST_FILE = 'pr-ingest.yml'; export const verifyWorkflowToken = async token => token === 'batch' ? {
    repository:'o/r', workflow_ref:'o/r/.github/workflows/batch-pr.yml@refs/heads/main'
  } : null;`,
  "@/lib/mergedsource": `export const claimedSource = async () => null;
    export const mergedSource = async () => ({ok:true, src:globalThis.__creditFixture.content});`,
  "@/lib/mergedtrust": "export const mergedSourceTrust = () => null;",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return {url:`stub:${s}`, format:"module", shortCircuit:true};
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, c);
  },
  load(u, c, next) {
    return u.startsWith("stub:") ? {format:"module", source:STUBS[u.slice(5)], shortCircuit:true} : next(u, c);
  },
});
const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { ensureAcceptSchema, ensurePrLedgerSchema, resetAcceptSchema, resetPrLedgerSchema, resetAcceptUnmirrored } =
  await import("../lib/acceptshadow.ts");
const { acceptCreditAtAcceptance, acceptCreditFinal, acceptCreditLive, acceptShadowEnv } = await import("../lib/acceptenv.ts");
const { ledgerStatusEnv } = await import("../lib/ledgerstatusenv.ts");
const { d1CreditBatch, DESK_D1_SCHEMA } = await import("../lib/deskd1.ts");
const { applyProfileSlice } = await import("../lib/ledgercore.ts");
const { takenView } = await import("../lib/taken-core.ts");
const verdictRoute = await import("../app/api/verdict/route.ts");
const queueRoute = await import("../app/api/queue/route.ts");
const receiptRoute = await import("../app/r/[seq]/route.ts");
const statusRoute = await import("../app/api/ledger-status/route.ts");

const ENV = "a".repeat(40), MIRROR = "b".repeat(40), LATER = "c".repeat(40);
const RECEIVED = "2026-12-18T00:00:00.000Z", ACCEPTED = "2026-12-19T00:00:00.000Z";
const LANDED = "2026-12-19T00:10:00.000Z", CLAIM = "credit-switch-claim";
const PATH = "proofs/a.lean", LINK = `https://site.test/r/1#${PATH}`;
const MODES = [
  {name:"OFF by default", flags:{}, live:false, final:false},
  {name:"FINAL alone does nothing", flags:{OMA_ACCEPT_CREDIT_FINAL:"1"}, live:false, final:false},
  {name:"non-1 CREDIT with FINAL does nothing", flags:{OMA_ACCEPT_CREDIT:"true", OMA_ACCEPT_CREDIT_FINAL:"1"}, live:false, final:false},
  {name:"CREDIT=1 with FINAL unset", flags:{OMA_ACCEPT_CREDIT:"1"}, live:true, final:false},
  {name:"CREDIT=1 with FINAL=0", flags:{OMA_ACCEPT_CREDIT:"1", OMA_ACCEPT_CREDIT_FINAL:"0"}, live:true, final:false},
  {name:"CREDIT=1 with FINAL=true", flags:{OMA_ACCEPT_CREDIT:"1", OMA_ACCEPT_CREDIT_FINAL:"true"}, live:true, final:false},
  {name:"CREDIT=1 and FINAL=1", flags:{OMA_ACCEPT_CREDIT:"1", OMA_ACCEPT_CREDIT_FINAL:"1"}, live:true, final:true},
];

function d1(db) {
  const mk = (sql, args = []) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({results:db.prepare(sql).all(...args)}),
    run: async () => db.prepare(sql).run(...args),
    _run: () => /^\s*(SELECT|WITH)/i.test(sql) ? {results:db.prepare(sql).all(...args)} : db.prepare(sql).run(...args),
  });
  return {prepare:sql => mk(sql), async batch(stmts) {
    db.exec("BEGIN");
    try {const out = stmts.map(s => s._run()); db.exec("COMMIT"); return out;}
    catch (e) {db.exec("ROLLBACK"); throw e;}
  }};
}
async function queue(action, body = {}) {
  const res = await queueRoute.POST(new Request("https://site.test/api/queue", {
    method:"POST", body:JSON.stringify({action, oidc:"batch", ...body}),
  }));
  return {status:res.status, body:await res.json()};
}
async function verdict(mergeSha) {
  const res = await verdictRoute.POST(new Request("https://site.test/api/verdict", {
    method:"POST", body:JSON.stringify({receipt:1, oidc:"batch", mergeSha}),
  }));
  return {status:res.status, body:await res.json()};
}
const owed = async () => {
  const r = await queue("owed");
  assert.equal(r.status, 200);
  return r.body.files.map(x => [x.seq, x.landedSha]);
};
let storeModule = 0;
async function setup(t, mode, realStore = false) {
  resetAcceptSchema(); resetPrLedgerSchema(); resetAcceptUnmirrored();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  t.after(() => db.close());
  globalThis.__creditEnv = {SUBMISSIONS:dbx, OMA_ACCEPT_SHADOW:"1", ...mode.flags};
  assert.equal(acceptCreditLive(), mode.live);
  assert.equal(acceptCreditFinal(), mode.final);
  assert.equal(acceptShadowEnv().credit, mode.live);
  assert.equal(acceptShadowEnv().creditFinal, mode.final);
  assert.equal(ledgerStatusEnv().creditFinal, mode.final);
  // Production submitenv keeps one store per isolate; a fresh module URL models a deployment for each mode.
  const store = realStore
    ? (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore()
    : new D1SubmitStore(dbx, {creditFinal:!acceptCreditAtAcceptance()});
  await store.init(); await ensureAcceptSchema(dbx); await ensurePrLedgerSchema(dbx);
  const content = "theorem OMA.proof : True := trivial\n", sha = "d".repeat(64), blob = "e".repeat(40);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'test-agent', 'test-model', '', '', 'k', 1, 1, 'live', '[]')").run(RECEIVED);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(RECEIVED, PATH, blob, sha);
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run(sha, blob, Buffer.byteLength(content), content);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (1, 'sub1', 'claimed', ?, ?, ?)").run(CLAIM, LANDED, ACCEPTED);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, ?, ?, ?)").run(ENV, ACCEPTED, ACCEPTED);
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, gen_parts, gen_seed, done_gen, c12_gen, seeded, from_at, through_at, updated_at)
    VALUES (1, 1, 1, 1, 1, 1, 1, ?, ?, ?)`).run(RECEIVED, ACCEPTED, ACCEPTED);
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('accept_credit_on', ?)").run(RECEIVED);
  db.exec(DESK_D1_SCHEMA);
  const f = globalThis.__creditFixture = {db, dbx, store, content};
  f.creditSink = async args => (await d1CreditBatch(dbx, [{fn:"verdict2", args}]))[0].body;
  await f.creditSink({problem:"previous", handle:"alice", pr:"https://site.test/r/99#proofs/previous.lean",
    verdict:"accepted", polarity:"proof", points:12});
  f.profile = () => {
    const solutions = db.prepare("SELECT * FROM oma_desk_solutions WHERE handle = 'alice' AND verdict = 'accepted'").all();
    return applyProfileSlice({handle:"alice", solutions, points:solutions.reduce((n, s) => n + s.points, 0), events:[], live:[], claims:0},
      "alice", {name:"alice", rows:[], events:[], closures:[]}, () => false);
  };
  f.accept = (claim = CLAIM) => queue("accept", {claim, files:[{seq:1, path:PATH, sha256:sha, gitBlob:blob,
    envCommit:ENV, verdict:"accepted", prereqs:[], admit:"ok", admitAt:ENV, envOnMain:{env:ENV, main:ENV},
    replacesBlob:null, receipt:{key_id:"production"}}]});
  return f;
}
async function views(f) {
  const holds = (await f.store.deskFinalHolds(true)).holds;
  const taken = takenView(["a"], "bob", new Map(), new Set(), "o/r", holds, Date.now(), new Set(), !acceptCreditAtAcceptance()).a;
  const receipt = await (await receiptRoute.GET(new Request("https://site.test/r/1"), {params:Promise.resolve({seq:"1"})})).json();
  const res = await statusRoute.GET();
  assert.equal(res.status, 200);
  return {taken, receipt, status:await res.json(), points:f.profile().points, counts:await f.store.counts()};
}
async function pay(sha, ack = true) {
  assert.equal((await verdict(sha)).status, 200);
  if (ack) assert.equal((await queue("credit", {results:[{seq:1, credit:"ok"}]})).body.updated, 1);
}

for (const mode of MODES) test(`switch matrix acceptance and visible credit: ${mode.name}`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, mode), accepted = await f.accept();
  assert.equal(accepted.status, 200);
  assert.equal(accepted.body.shadow, !mode.live);
  assert.equal(accepted.body.results[0].credited, mode.live && !mode.final);
  assert.equal(accepted.body.results[0].accepted === true, mode.live);
  assert.deepEqual({...f.db.prepare("SELECT state, credit, landed_at FROM sub_queue").get()}, {
    state:mode.live ? "accepted" : "claimed", credit:mode.live && !mode.final ? "owed" : null,
    landed_at:mode.live && !mode.final ? ACCEPTED : null,
  });
  let v = await views(f);
  assert.equal(v.points, 12, "acceptance itself has not yet paid the points ledger");
  assert.equal(v.status.switches.accept_credit, mode.live);
  assert.equal(v.status.switches.accept_credit_final, mode.final);
  assert.equal(v.status.would_credit_last_hour.credited, mode.live && !mode.final ? 1 : 0);
  assert.equal(v.counts.credit_owed ?? 0, mode.live && !mode.final ? 1 : 0);
  assert.equal(v.receipt.state, mode.live ? "accepted" : "queued");
  assert.equal(v.receipt.status, mode.final ? "checked, waiting to land" : undefined);
  for (const key of ["credited", "credit", "final", "landingFinal"]) assert.equal(v.receipt[key], undefined);
  assert.equal(v.taken.accepted === true, mode.live);
  if (mode.live && !mode.final) assert.match(v.taken.hint, /accepted and credited/);
  else assert.doesNotMatch(v.taken.hint, /credited|[1-9][0-9]* points/);
  assert.deepEqual(await owed(), mode.live && !mode.final ? [[1, ENV]] : []);
  if (mode.live && !mode.final) {
    await pay(ENV);
    v = await views(f);
    assert.equal(v.points, 19);
    assert.equal(v.counts.credit_ok, 1);
    assert.equal((await verdict(ENV)).body.already_credited, true);
    assert.deepEqual(await owed(), []);
  } else {
    for (const sha of [ENV, MIRROR]) assert.equal((await verdict(sha)).status, 409);
    assert.equal((await queue("credit", {results:[{seq:1, credit:"ok"}]})).body.updated, 0);
    assert.equal(f.profile().points, 12);
  }
  if (!mode.live) {
    assert.deepEqual((await queue("mirror_pending")).body, {ok:true, more:false, creditFinal:true, files:[], parked:0});
    globalThis.__creditEnv.OMA_ACCEPT_SHADOW = "0";
    assert.equal(acceptShadowEnv(), null, "FINAL alone cannot even turn on shadow acceptance");
  }
});

for (const mode of [MODES[1], MODES[3], MODES[6]]) for (const path of ["mirror", "real landing after requeue"])
  test(`switch matrix settlement/replay via ${path}: ${mode.name}`, async t => {
    t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
    const f = await setup(t, mode);
    assert.equal((await f.accept()).status, 200);
    const identities = mirrorAcceptances(f.db, [1]);
    if (mode.live && !mode.final) await pay(ENV);
    const before = f.profile();
    t.mock.timers.setTime(Date.parse(LANDED));
    const mirror = (sha = MIRROR) => queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:sha, mergedAt:LANDED});
    const requeue = () => queue("mirror_requeue", {seqs:[1], acceptances:identities, reason:"basis_changed"});
    if (path === "mirror" && mode.live) {
      assert.equal((await mirror()).body.updated, 1);
      assert.equal((await mirror(LATER)).body.updated, 0);
      assert.equal((await requeue()).body.updated, 0, "a final mirror cannot be requeued");
      assert.equal((await views(f)).status.would_credit_last_hour.credited, 1);
    } else {
      if (mode.live) {
        assert.equal((await requeue()).body.updated, 1);
        assert.equal((await requeue()).body.updated, 0);
        assert.deepEqual(f.profile(), before, "requeue cannot add or revoke points");
        const q = f.db.prepare("SELECT state, credit, landed_at FROM sub_queue").get();
        assert.deepEqual({...q}, {state:"queued", credit:mode.final ? null : "ok", landed_at:mode.final ? null : ACCEPTED});
        const a = f.db.prepare("SELECT mirror_state, would_credit, would_credit_sans_ledger FROM sub_accept").get();
        assert.deepEqual({...a}, {mirror_state:null, would_credit:mode.final ? 0 : 1, would_credit_sans_ledger:mode.final ? 0 : 1});
        const v = await views(f);
        assert.equal(v.receipt.state, "queued");
        assert.equal(v.receipt.credited, undefined);
        assert.equal(v.status.would_credit_last_hour.credited, mode.final ? 0 : 1);
        assert.deepEqual(await owed(), [], "queued credit never enters the sweep");
        assert.deepEqual((await f.store.claim(1, 10000, CLAIM, 3600, new Date(), LANDED)).map(x => x.seq), [1]);
      } else {
        assert.equal((await requeue()).body.updated, 0);
        assert.equal((await mirror()).body.updated, 0);
      }
      assert.deepEqual((await queue("report", {claim:CLAIM, results:[{seq:1, outcome:"landed", sha:MIRROR}]})).body.results, [{seq:1, ok:true}]);
      if (mode.live) assert.equal((await mirror()).body.updated, 0, "stale mirror cannot overwrite a real landing");
    }
    assert.deepEqual(f.profile(), before, "landing changes eligibility, not the points ledger");
    assert.deepEqual(await owed(), mode.live && !mode.final ? [] : [[1, MIRROR]]);
    if (mode.live && !mode.final) {
      assert.equal((await verdict(MIRROR)).body.already_credited, true);
    } else {
      await pay(MIRROR, false); // Lose the acknowledgement: the sweep must safely retry the same receipt identity.
      assert.equal(f.profile().points, 19);
      assert.deepEqual(await owed(), [[1, MIRROR]]);
      await pay(MIRROR);
    }
    assert.equal(f.profile().points, 19);
    assert.equal((await verdict(MIRROR)).body.already_credited, true);
    assert.equal((await queue("credit", {results:[{seq:1, credit:"owed"}]})).body.updated, 0);
    assert.deepEqual(await owed(), []);
    assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
    assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_events WHERE detail = ?").get(LINK).n, 1);
    if (mode.final && path === "mirror") {
      const v = await views(f);
      assert.equal(v.receipt.credited, true);
      assert.equal(v.receipt.final, true);
      assert.equal(v.receipt.landingFinal, true);
      assert.equal(v.receipt.landed, MIRROR);
    }
  });

test("enabling FINAL preserves an already settled acceptance through requeue and real landing", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[3]);
  await f.accept(); await pay(ENV);
  const before = f.profile(), identities = mirrorAcceptances(f.db, [1]);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = "1";
  f.store = new D1SubmitStore(f.dbx, {creditFinal:acceptCreditFinal()});
  assert.equal(acceptCreditFinal(), true);
  assert.equal((await queue("mirror_requeue", {seqs:[1], acceptances:identities, reason:"basis_changed"})).body.updated, 1);
  assert.equal(f.db.prepare("SELECT credit FROM sub_queue").get().credit, "ok");
  assert.deepEqual(f.profile(), before);
  assert.equal((await views(f)).status.would_credit_last_hour.credited, 1);
  t.mock.timers.setTime(Date.parse(LANDED));
  await f.store.claim(1, 10000, CLAIM, 3600, new Date(), LANDED);
  await queue("report", {claim:CLAIM, results:[{seq:1, outcome:"landed", sha:MIRROR}]});
  assert.deepEqual(await owed(), []);
  assert.equal((await verdict(MIRROR)).body.already_credited, true);
  assert.deepEqual(f.profile(), before);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
});

test("production submitenv threads the effective FINAL switch into the store", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  for (const mode of [MODES[1], MODES[3], MODES[6]]) {
    const f = await setup(t, mode, true);
    assert.equal((await f.accept()).status, 200);
    assert.deepEqual({...f.db.prepare("SELECT state, credit, landed_at FROM sub_queue").get()}, {
      state:mode.live ? "accepted" : "claimed", credit:mode.live && !mode.final ? "owed" : null,
      landed_at:mode.live && !mode.final ? ACCEPTED : null,
    });
    assert.deepEqual(await owed(), mode.live && !mode.final ? [[1, ENV]] : []);
  }
});

test("switching CREDIT off keeps provisional credit hidden and unpayable, regardless of FINAL", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  await f.accept();
  // Older pending rows may have a provisional label, but no score time or settled credit.
  f.db.prepare("UPDATE sub_queue SET credit = 'owed' WHERE seq = 1").run();
  let previous;
  for (const final of [undefined, "0", "1"]) {
    globalThis.__creditEnv.OMA_ACCEPT_CREDIT = "0";
    globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = final;
    f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
    assert.equal(acceptCreditFinal(), false);
    const response = await f.accept();
    assert.equal(response.body.shadow, true);
    assert.equal(response.body.results[0].credited, false);
    assert.equal((await queue("credit", {results:[{seq:1, credit:"ok"}]})).body.updated, 0);
    assert.equal((await verdict(ENV)).status, 409);
    assert.equal((await verdict(MIRROR)).status, 409);
    assert.deepEqual(await owed(), []);
    const v = await views(f);
    assert.equal(v.points, 12);
    assert.equal(v.receipt.status, "checked, waiting to land");
    for (const key of ["credited", "credit", "final", "landingFinal"]) assert.equal(v.receipt[key], undefined);
    assert.doesNotMatch(v.taken.hint, /credited|[1-9][0-9]* points/);
    assert.equal(v.status.switches.accept_credit_final, false);
    assert.equal(v.status.would_credit_last_hour.credited, 0);
    assert.equal(v.counts.credit_owed ?? 0, 0);
    const stable = {receipt:v.receipt, taken:v.taken, hour:v.status.would_credit_last_hour, points:v.points, counts:v.counts};
    if (previous) assert.deepEqual(stable, previous, "FINAL alone changes none of the OFF-mode views");
    previous = stable;
  }
});

test("disabling FINAL with CREDIT still on cannot display provisional acceptance as credited", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6], true);
  assert.equal((await f.accept()).body.results[0].credited, false);
  const identities = mirrorAcceptances(f.db, [1]);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = "0";
  f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
  assert.equal(acceptCreditLive(), true);
  assert.equal(acceptCreditAtAcceptance(), true);
  for (let retry = 0; retry < 2; retry++) {
    const response = await f.accept();
    assert.equal(response.status, 200);
    assert.equal(response.body.shadow, false);
    assert.equal(response.body.results[0].accepted, true);
    assert.equal(response.body.results[0].credited, false);
    assert.deepEqual({...f.db.prepare("SELECT q.credit, q.landed_at, a.credited_at FROM sub_queue q JOIN sub_accept a USING (seq)").get()},
      {credit:null, landed_at:null, credited_at:null});
    const v = await views(f);
    assert.match(v.taken.hint, /checked, waiting to land/);
    assert.doesNotMatch(v.taken.hint, /credited/);
    assert.equal(v.points, 12);
    assert.deepEqual(await owed(), []);
    for (const sha of [ENV, MIRROR]) assert.equal((await verdict(sha)).status, 409);
  }
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  assert.equal((await f.accept()).body.results[0].credited, true);
  assert.deepEqual(await owed(), [[1, MIRROR]]);
  await pay(MIRROR);
  assert.equal(f.profile().points, 19);
});

test("base mode mirror before the sweep preserves acceptance score time and env-commit credit", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[3]);
  await f.accept();
  const identities = mirrorAcceptances(f.db, [1]);
  t.mock.timers.setTime(Date.parse(LANDED));
  assert.equal((await queue("mirrored", {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED})).body.updated, 1);
  assert.deepEqual({...f.db.prepare("SELECT credit, landed_at, landed_sha FROM sub_queue").get()},
    {credit:"owed", landed_at:ACCEPTED, landed_sha:null});
  assert.deepEqual(await owed(), [[1, ENV]]);
  assert.equal((await verdict(MIRROR)).status, 409);
  await pay(ENV, false);
  await pay(ENV);
  assert.equal(f.profile().points, 19);
  assert.deepEqual(await owed(), []);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
});

test("base mode reacceptance keeps owed or settled credit and its original score time", async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[3]);
  await f.accept();
  for (const credit of ["owed", "ok"]) {
    const claim = `${CLAIM}-${credit}`;
    const identities = mirrorAcceptances(f.db, [1]);
    assert.equal((await queue("mirror_requeue", {seqs:[1], acceptances:identities, reason:"basis_changed"})).body.updated, 1);
    assert.deepEqual({...f.db.prepare("SELECT credit, landed_at FROM sub_queue").get()}, {credit, landed_at:ACCEPTED});
    assert.deepEqual(await owed(), []);
    assert.deepEqual((await f.store.claim(1, 10000, claim, 3600, new Date(), ACCEPTED)).map(x => x.seq), [1]);
    assert.equal((await f.accept(claim)).body.results[0].credited, true);
    assert.deepEqual({...f.db.prepare("SELECT credit, landed_at FROM sub_queue").get()}, {credit, landed_at:ACCEPTED});
    assert.deepEqual(await owed(), credit === "owed" ? [[1, ENV]] : []);
    if (credit === "owed") await pay(ENV);
    else assert.equal((await verdict(ENV)).body.already_credited, true);
    assert.equal(f.profile().points, 19);
  }
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_solutions WHERE pr_url = ?").get(LINK).n, 1);
  assert.equal(f.db.prepare("SELECT COUNT(*) AS n FROM oma_desk_events WHERE detail = ?").get(LINK).n, 1);
});

for (const mode of [MODES[4], MODES[6]]) for (const final of [undefined, "0", "1"])
for (const action of ["mirrored", "mirror_requeue"])
test(`drain after ${mode.name}: CREDIT=SHADOW=0, FINAL=${final}, ${action}`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, mode, true);
  await f.accept();
  const identities = mirrorAcceptances(f.db, [1]);
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT = "0";
  globalThis.__creditEnv.OMA_ACCEPT_SHADOW = "0";
  globalThis.__creditEnv.OMA_ACCEPT_CREDIT_FINAL = final;
  f.store = (await import(`../lib/submitenv.ts?credit-switch=${++storeModule}`)).submitStore();
  assert.equal(acceptShadowEnv(), null);
  assert.equal((await queue("mirror_pending")).body.files.length, 1);
  assert.deepEqual(await owed(), mode.final ? [] : [[1, ENV]]);
  if (mode.final) assert.equal((await verdict(ENV)).status, 409);
  t.mock.timers.setTime(Date.parse(LANDED));
  const report = {seqs:[1], acceptances:identities, mirror_sha:MIRROR, mergedAt:LANDED, reason:"credit disabled"};
  for (const kill of ["env", "db"]) {
    if (kill === "env") globalThis.__creditEnv.OMA_ACCEPT_KILL = "1";
    else f.db.exec("INSERT INTO sub_meta VALUES ('accept_kill', 'stop')");
    assert.equal((await queue(action, report)).body.error, "accept_killed");
    if (kill === "env") globalThis.__creditEnv.OMA_ACCEPT_KILL = "0";
    else f.db.exec("DELETE FROM sub_meta WHERE k = 'accept_kill'");
  }
  assert.equal((await queue(action, report)).body.updated, 1);
  assert.equal((await queue(action, report)).body.updated, 0);
  assert.deepEqual((await queue("mirror_pending")).body, {ok:true, more:false, creditFinal:true, files:[], parked:0});
  if (action === "mirror_requeue") {
    const row = f.db.prepare("SELECT credit, landed_at FROM sub_queue").get();
    assert.deepEqual({...row}, {credit:mode.final ? null : "owed", landed_at:mode.final ? null : ACCEPTED});
    assert.equal(f.db.prepare("SELECT credited_at FROM sub_accept").get().credited_at, mode.final ? null : ACCEPTED);
    assert.deepEqual(await owed(), []);
    assert.equal((await f.store.claim(1, 10000, CLAIM, 3600, new Date(), LANDED)).length, 1);
    assert.deepEqual((await queue("report", {claim:CLAIM, results:[{seq:1, outcome:"landed", sha:MIRROR}]})).body.results, [{seq:1, ok:true}]);
  }
  const [[seq, sha]] = await owed();
  assert.equal(seq, 1);
  await pay(sha);
  assert.equal(f.profile().points, 19);
  assert.deepEqual(await owed(), []);
  assert.equal((await verdict(sha)).body.already_credited, true);
  assert.equal(f.db.prepare("SELECT landed_at FROM sub_queue").get().landed_at, mode.final ? LANDED : ACCEPTED);
});

for (const order of [[1, 2], [2, 1], "together"])
test(`provisional same-path receipts pay only the first landing: ${order}`, async t => {
  t.mock.timers.enable({apis:["Date"], now:new Date(ACCEPTED)});
  const f = await setup(t, MODES[6]);
  await f.accept();
  // Model two historical/racing acceptances which admission normally keeps apart.
  f.db.exec(`INSERT INTO sub_receipts SELECT 2, received_at, handle, path, git_blob, sha256, submission,
    sig_digest, prev_hash, entry_hash FROM sub_receipts WHERE seq = 1`);
  f.db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (2, 'sub1', 'claimed', ?, ?, ?)")
    .run(CLAIM, LANDED, ACCEPTED);
  f.db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    SELECT 2, claim, path, sha256, env_commit, key_id, sig_ok, accepted_at, updated_at, 1, 1 FROM sub_accept WHERE seq = 1`).run();
  await f.dbx.batch(f.store.acceptCreditStmts(2, CLAIM, new Date()));
  for (const seq of [1, 2]) assert.equal((await f.store.receiptForCredit(seq)).pathCredited, false, "provisional is not credited");
  const report = async seqs => queue("mirrored", {seqs, acceptances:mirrorAcceptances(f.db, seqs), mirror_sha:MIRROR, mergedAt:LANDED});
  t.mock.timers.setTime(Date.parse(LANDED));
  if (order === "together") assert.equal((await report([2, 1])).body.updated, 2);
  else {
    assert.equal((await report([order[0]])).body.updated, 1);
    assert.deepEqual(await owed(), [[order[0], MIRROR]], "the other provisional receipt cannot block payment");
    assert.equal((await report([order[1]])).body.updated, 1);
  }
  const winner = order === "together" ? 1 : order[0];
  assert.deepEqual(await owed(), [[winner, MIRROR]]);
  assert.equal((await views(f)).status.would_credit_last_hour.credited, 1);
  const awards = [], creditSink = f.creditSink;
  f.creditSink = args => {awards.push(args); return creditSink(args);};
  for (const seq of [winner, 3 - winner]) {
    const res = await verdictRoute.POST(new Request("https://site.test/api/verdict", {
      method:"POST", body:JSON.stringify({receipt:seq, oidc:"batch", mergeSha:MIRROR}),
    }));
    assert.equal(res.status, 200);
    assert.equal((await queue("credit", {results:[{seq, credit:"ok"}]})).body.updated, seq === winner ? 1 : 0);
  }
  assert.equal(awards.length, 1, "distinct receipt URLs cannot both reach the points service");
  assert.deepEqual(await owed(), []);
  assert.equal(f.profile().points, 19);
});
