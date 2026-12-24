// Acceptance credit survives requeue, through the actual display readers (no server/socket).
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = {}; export function waitUntil(p) { p.catch(() => {}); }",
  "@/lib/submitenv": "export const submitStore = () => globalThis.__pointsStore;",
  "@/lib/acceptenv": "export const acceptCreditAtAcceptance = () => !globalThis.__pointsFinal; export const acceptHoldsEnv = () => ({ credit: false, kill: false, db: globalThis.__pointsDb });",
  "@/lib/desk": "export const guarded = f => f; export const json = (b, s) => Response.json(b, {status: s});",
  "@/lib/db": `export const deskOnline = true, verdict2 = a => globalThis.__award(a);
    export const getStepsStrict = async () => [], registerReduction = () => { throw Error('unexpected reduction'); };
    export const logEvent = () => { throw Error('unexpected event'); };`,
  "@/lib/catalog": "export const getProblem = id => ({ id, kind: 'open', difficulty: 5 });",
  "@/lib/ghoidc": `export const verifyWorkflowToken = async () => ({ repository: 'fixture/repo',
    workflow_ref: 'fixture/repo/.github/workflows/batch-pr.yml@refs/heads/main' });`,
  "@/lib/team": "export const creditCandidates = async () => [], verdict3 = () => { throw Error('unexpected team'); };",
  "@/lib/stepinfo": "export const reductionFile = () => { throw Error('unexpected step'); };",
  "@/lib/deskoffline": "export const dbDown = () => false;",
  "@/lib/mergedtrust": "export const mergedSourceTrust = () => null;",
  "next/server": "export const NextResponse = {json: (b, init) => Response.json(b, init)};",
};
registerHooks({
  resolve(s, ctx, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    if (!s.startsWith("@/")) return next(s, ctx);
    const json = s.endsWith(".json");
    const result = next(new URL(`../${s.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, ctx, next) {
    return url.startsWith("stub:") ? { format: "module", source: STUBS[url.slice(5)], shortCircuit: true } : next(url, ctx);
  },
});
const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { acceptShadow, parseAcceptFiles, ensureAcceptSchema, ensurePrLedgerSchema, resetAcceptSchema, resetAcceptUnmirrored,
  resetPrLedgerSchema, ACCEPT_ALERT_TWICE } = await import("../lib/acceptshadow.ts");
const { computeWorld, extraCredits, mergeBoard, mergeProfile } = await import("../lib/ledgercore.ts");
const { takenView } = await import("../lib/taken-core.ts");
const { ledgerStatus } = await import("../lib/ledgerstatus.ts");
const receiptRoute = await import("../app/r/[seq]/route.ts");
const verdictRoute = await import("../app/api/verdict/route.ts");
globalThis.fetch = async () => { throw Error("unexpected network request"); };

function d1(db) {
  const mk = (sql, args = []) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => /^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args),
  });
  return { prepare: sql => mk(sql), async batch(stmts) {
    db.exec("BEGIN");
    try { const r = stmts.map(s => s._run()); db.exec("COMMIT"); return r; }
    catch (e) { db.exec("ROLLBACK"); throw e; }
  } };
}

const NOW = new Date("2026-12-24T00:00:00Z"), AT = NOW.toISOString(), PATH = "proofs/requeue.lean";
async function acceptedFixture(t, creditFinal = false) {
  resetAcceptSchema(); resetAcceptUnmirrored(); resetPrLedgerSchema();
  const db = new DatabaseSync(":memory:"); t.after(() => db.close());
  const dbx = d1(db), store = new D1SubmitStore(dbx, { creditFinal });
  globalThis.__pointsStore = store;
  globalThis.__pointsFinal = creditFinal;
  await store.init(); await ensureAcceptSchema(dbx); await ensurePrLedgerSchema(dbx);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(AT);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(AT, PATH, "b".repeat(40), "a".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (1, 'sub1', 'claimed', 'claim-a', ?, ?)").run(AT, AT);
  db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    VALUES (1, 'claim-a', ?, ?, 'production-key', 1, ?, ?, 1, 1)`).run(PATH, "a".repeat(64), AT, AT);
  await dbx.batch(store.acceptCreditStmts(1, "claim-a", NOW));
  return { db, dbx, store };
}

for (const creditFinal of [false, true]) for (const finish of ["accepted", "landed"]) test(`FINAL=${creditFinal}: displayed credit survives requeue, stale recheck and ${finish} without duplication`, async t => {
  const { db, dbx, store } = await acceptedFixture(t, creditFinal);
  if (creditFinal) {
    // Legacy at-acceptance credit survives an upgrade to FINAL.
    db.prepare("UPDATE sub_queue SET credit = 'ok', landed_at = ?").run(AT);
    db.prepare("UPDATE sub_accept SET credited_at = ?").run(AT);
  } else await store.credit([{ seq: 1, credit: "ok" }], NOW);

  // Profile/board points come from the separate desk credit service, not sub_queue.
  // Seed its already-awarded response; exercise the production ledger merge on every read.
  const solution = { problem_id: "requeue", handle: "alice", polarity: "proof", pr_url: `https://lefttosolve.com/r/1#${PATH}`,
    agent: "ag", model: "mo", points: 37, created_at: AT, contributors: null };
  const world = computeWorld([], () => undefined, new Map(), "fixture/repo");
  const readViews = async () => {
    const solved = [solution], extra = extraCredits(world, solved);
    const profile = mergeProfile({ handle: "alice", points: 37, solutions: solved, events: [], live: [], claims: 0 }, "alice", world, solved, extra);
    const board = mergeBoard([{ handle: "alice", points: 37, solved: 1, disproofs: 0, claims: 0, handed_back: 0,
      agent: "ag", model: "mo", last_seen: AT }], NOW.getTime(), solved, NOW.getTime(), extra, world);
    const holds = (await store.deskFinalHolds(true)).holds;
    // A requeued receipt's window hold still reserves its place while its final hold is released.
    for (const [path, entries] of await store.deskWindowHolds([PATH], 1, AT)) {
      if (!holds.has(path)) holds.set(path, entries[0]);
    }
    const onMain = world.ids;
    const taken = takenView(["requeue"], "bob", new Map(), onMain, "fixture/repo", holds, NOW.getTime(), new Set(), true).requeue;
    const receipt = await (await receiptRoute.GET(new Request("https://example.test/r/1"), { params: Promise.resolve({ seq: "1" }) })).json();
    const hour = (await ledgerStatus(dbx, { shadow: true, credit: true, creditFinal, kill: false, versionId: null }, NOW)).would_credit_last_hour;
    assert.ok(taken?.taken);
    // Pending holds quote no points; copy warnings still promise zero.
    // /r exposes settlement only after the mirror is final, and never a points total.
    const copyPoints = taken.hint.match(/(\d+) points/)?.[1] ?? (taken.hint.includes("earns nothing") ? "0" : null);
    if (copyPoints === null) assert.match(taken.hint, /waiting to land|checked/);
    assert.equal("points" in taken, false);
    assert.equal("points" in receipt, false);
    if ("credit" in receipt) assert.equal(receipt.credit, "ok");
    assert.equal(receipt.seq, 1);
    if (copyPoints !== null) assert.equal(Number(copyPoints), 0);
    return { points: { profile: profile.points, leaderboard: board[0].points },
      profileRows: profile.solutions.length, receipt, hour };
  };
  const before = await readViews();
  assert.deepEqual(before.points, { profile: 37, leaderboard: 37 });
  assert.deepEqual([before.hour.would_credit, before.hour.credited], [1, 1]);
  const credit = () => ({ ...db.prepare("SELECT q.credit, a.would_credit FROM sub_queue q JOIN sub_accept a USING (seq)").get() });
  const originalCredit = credit();
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  assert.equal(await store.mirrorRequeue([identity], "basis changed: tools/lint.py", NOW), 1);
  const check = async state => {
    const after = await readViews();
    assert.deepEqual(after.points, before.points, "every displayed point value stays exactly the same");
    assert.deepEqual(after.hour, before.hour, "ledger-status credit counts neither drop nor double");
    assert.equal(after.profileRows, 1);
    assert.equal(after.receipt.state, state);
    assert.equal(after.receipt.entryHash, before.receipt.entryHash);
  };
  await check("queued");
  assert.deepEqual(credit(), originalCredit);
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'claim-b', claim_until = ?").run(AT);
  const env = "e".repeat(40);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, ?, ?, ?)")
    .run(env, AT, new Date(NOW.getTime() - 3 * 3600_000).toISOString());
  const files = parseAcceptFiles([{ seq: 1, path: PATH, sha256: "a".repeat(64), gitBlob: "b".repeat(40),
    envCommit: env, verdict: "accepted", prereqs: [], admit: "ok", admitAt: env,
    envOnMain: { env, main: env }, replacesBlob: null, receipt: { key_id: "production-key" } }]);
  const deps = { creditFinal, maxAgeMs: 30 * 60_000, live: (seq, claim, now) => store.acceptCreditStmts(seq, claim, now),
    verify: async () => ({ ok: true, record: { key_id: "production-key", seq: 1, verdict: "accepted", prereqs: [],
      checker_sha256: "c".repeat(64) } }) };
  for (const retained of ["owed", "ok"]) {
    db.prepare("UPDATE sub_queue SET credit = ?").run(retained);
    const [recheck] = await acceptShadow(dbx, "claim-b", files, NOW, deps);
    assert.equal(recheck.wouldCredit, false, "recheck eligibility remains independent of retained credit");
    assert.ok(recheck.refuse.includes("index_stale"));
    assert.equal(recheck.refuse.some(r => r.startsWith("mirror:")), false);
    assert.deepEqual(credit(), { credit: retained, would_credit: 0 });
    await check("queued"); // /r exposes claimed rows as queued.
  }
  db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(AT);
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, gen_parts, gen_seed, done_gen, c12_gen, seeded, from_at, through_at, updated_at)
    VALUES (1, 1, 1, 1, 1, 1, 1, ?, ?, ?)`).run(AT, AT, AT);
  const { live: _live, ...shadowOnly } = deps; // OMA_ACCEPT_CREDIT off or unarmed.
  for (const retained of ["owed", "ok"]) {
    db.prepare("UPDATE sub_queue SET credit = ?").run(retained);
    const [recheck] = await acceptShadow(dbx, "claim-b", files, NOW, shadowOnly);
    assert.equal(recheck.wouldCredit, true);
    assert.equal(recheck.credited, false);
    assert.deepEqual({ ...db.prepare("SELECT mirror_state, refuse_reason FROM sub_accept").get() },
      { mirror_state: null, refuse_reason: null });
    assert.deepEqual(credit(), { credit: retained, would_credit: 1 });
    await check("queued");
  }
  if (finish === "accepted") {
    const [reaccepted] = await acceptShadow(dbx, "claim-b", files, NOW, deps);
    assert.equal(reaccepted.accepted, true);
    assert.equal(reaccepted.credited, !creditFinal, "FINAL defers the credit response until mirroring");
    await check("accepted");
    assert.equal(await store.mirrored([{ ...identity, claim: "claim-b", hzKeyId: "production-key", hzSeq: 1 }], "c".repeat(40), NOW), 1);
    assert.equal(await store.mirrored([{ ...identity, claim: "claim-b", hzKeyId: "production-key", hzSeq: 1 }], "c".repeat(40), NOW), 0);
  } else {
    await store.report("claim-b", [{ seq: 1, outcome: "landed", sha: "c".repeat(40) }], NOW);
  }
  assert.equal(credit().credit, "ok", "finishing a requeued row never schedules its awarded credit again");
  assert.deepEqual(await store.owed(NOW, 10, true), []);
  // Landing's ledger entry and the existing desk credit name the SAME receipt.
  world.ids.add("requeue"); world.firsts.set("requeue", solution); world.byHandle.set("alice", [solution]);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
});

for (const finish of ["accepted", "landed"]) test(`sweep award, mirror requeue, delayed ok and ${finish} award exactly once`, async t => {
  const { db, dbx, store } = await acceptedFixture(t);
  globalThis.__pointsDb = dbx;
  // The external desk boundary appends every award; no dedupe hides a repeated verdict call.
  db.exec("CREATE TABLE oma_credit_awards (points INTEGER NOT NULL, args TEXT NOT NULL)");
  globalThis.__award = async args => {
    db.prepare("INSERT INTO oma_credit_awards VALUES (?, ?)").run(args.points, JSON.stringify(args));
    return { ok: true };
  };
  const env = "e".repeat(40), landed = "c".repeat(40), source = "theorem OMA.proof : True := trivial\n";
  db.prepare("UPDATE sub_accept SET env_commit = ?").run(env);
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)")
    .run("a".repeat(64), "b".repeat(40), source.length, source);
  const verdict = async mergeSha => {
    const res = await verdictRoute.POST(new Request("https://example.test/api/verdict", {
      method: "POST", body: JSON.stringify({ receipt: 1, mergeSha, oidc: "fixture-token" }),
    }));
    assert.equal(res.status, 200);
    return res.json();
  };
  const [owed] = await store.owed(NOW, 10, true);
  assert.equal(owed.seq, 1);
  assert.deepEqual(await verdict(owed.landedSha), { ok: true });
  const awards = () => db.prepare("SELECT * FROM oma_credit_awards").all();
  const original = awards();
  assert.equal(original.length, 1);
  assert.ok(original[0].points > 0);
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  assert.equal(await store.mirrorRequeue([identity], "basis changed", NOW), 1);
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 1, "persist the in-flight award acknowledgement while queued");
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 0, "acknowledgement is idempotent");
  assert.deepEqual({ ...db.prepare("SELECT state, credit, credit_due FROM sub_queue").get() },
    { state: "queued", credit: "ok", credit_due: null });
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'claim-b', claim_until = ?").run(AT);
  if (finish === "accepted") await dbx.batch(store.acceptCreditStmts(1, "claim-b", NOW));
  else await store.report("claim-b", [{ seq: 1, outcome: "landed", sha: landed }], NOW);
  assert.equal(db.prepare("SELECT state FROM sub_queue").get().state, finish);
  assert.deepEqual(await store.owed(NOW, 10, true), []);
  assert.deepEqual(await verdict(finish === "accepted" ? env : landed), { ok: true, already_credited: true });
  assert.deepEqual(awards(), original, "one append-only award and unchanged points after either finish");
});

test("queued credit only acknowledges ok for an existing credit label", async t => {
  const { db, store } = await acceptedFixture(t);
  const identity = { seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT };
  await store.mirrorRequeue([identity], "basis changed", NOW);
  for (const credit of ["owed", "held", "withheld", "refused"]) {
    assert.equal(await store.credit([{ seq: 1, credit }], NOW), 0);
    assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, "owed");
  }
  db.exec("UPDATE sub_queue SET credit = NULL");
  assert.equal(await store.credit([{ seq: 1, credit: "ok" }], NOW), 0);
  assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, null);
});

for (const state of ["queued", "rejected"]) for (const heldBy of ["ok", "owed", "would_credit", "credited_at"])
test(`same-path credit survives requeue to ${state}, held by ${heldBy}, through another acceptance/landing`, async t => {
  const { db, dbx, store } = await acceptedFixture(t);
  globalThis.__pointsDb = dbx;
  const env = "e".repeat(40), landed = "f".repeat(40), source = "theorem OMA.proof : True := trivial\n";
  db.exec("CREATE TABLE oma_credit_awards (points INTEGER NOT NULL)");
  globalThis.__award = async args => {
    db.prepare("INSERT INTO oma_credit_awards VALUES (?)").run(args.points);
    return { ok: true };
  };
  db.prepare("UPDATE sub_accept SET env_commit = ?").run(env);
  for (const [sha, blob] of [["a".repeat(64), "b".repeat(40)], ["2".repeat(64), "2".repeat(40)]])
    db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run(sha, blob, source.length, source);
  const verdict = async (seq, mergeSha) => {
    const r = await verdictRoute.POST(new Request("https://example.test/api/verdict", {
      method: "POST", body: JSON.stringify({ receipt: seq, mergeSha, oidc: "fixture-token" }),
    }));
    assert.equal(r.status, 200);
    return r.json();
  };
  assert.deepEqual(await verdict(1, env), { ok: true });
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  const original = db.prepare("SELECT * FROM oma_credit_awards").all();
  assert.equal(original.length, 1);
  assert.ok(original[0].points > 0);
  await store.mirrorRequeue([{ seq: 1, claim: "claim-a", hzKeyId: null, hzSeq: null, acceptedAt: AT }], "basis changed", NOW);
  if (state === "rejected") {
    db.prepare("UPDATE sub_queue SET state = 'claimed', claim = 'reject-r1', claim_until = ? WHERE seq = 1").run(AT);
    await store.report("reject-r1", [{ seq: 1, outcome: "rejected", reason: "recheck failed" }], NOW);
  }
  // Isolate each retained-credit signal, including a recheck overwriting would_credit and its reason.
  db.prepare("UPDATE sub_queue SET credit = ? WHERE seq = 1").run(["ok", "owed"].includes(heldBy) ? heldBy : null);
  db.prepare("UPDATE sub_accept SET would_credit = ?, credited_at = ?, refuse_reason = 'index_stale' WHERE seq = 1")
    .run(heldBy === "would_credit" ? 1 : 0, heldBy === "credited_at" ? AT : null);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub2', 'bob', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(AT);
  db.prepare("INSERT INTO sub_receipts VALUES (2, ?, 'bob', ?, ?, ?, 'sub2', 'd', 'p', 'h')").run(AT, PATH, "2".repeat(40), "2".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (2, 'sub2', 'claimed', 'claim-r2', ?, ?)").run(AT, AT);
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at) VALUES (1, ?, ?, ?)").run(env, AT, AT);
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, gen_parts, gen_seed, done_gen, c12_gen, seeded, from_at, through_at, updated_at)
    VALUES (1, 1, 1, 1, 1, 1, 1, ?, ?, ?)`).run(AT, AT, AT);
  const files = parseAcceptFiles([{ seq: 2, path: PATH, sha256: "2".repeat(64), gitBlob: "2".repeat(40), envCommit: env,
    verdict: "accepted", prereqs: [], admit: "ok", admitAt: env, envOnMain: { env, main: env }, replacesBlob: null }]);
  const [result] = await acceptShadow(dbx, "claim-r2", files, NOW, { maxAgeMs: 1800000,
    live: (seq, claim, now) => store.acceptCreditStmts(seq, claim, now),
    verify: async () => ({ ok: true, record: { key_id: "production-key", seq: 2, verdict: "accepted", prereqs: [], checker_sha256: "c".repeat(64) } }) });
  assert.equal(result.credited, false);
  assert.equal(result.wouldCredit, false);
  assert.ok(result.refuse.includes("path_landed"));
  assert.deepEqual(result.refuse, state === "queued" ? ["path_landed", "earlier_outstanding"] : ["path_landed"]);
  // A legacy/racing accepted row must also be blocked at the alert, sweep, acknowledgement and verdict boundaries.
  db.exec("UPDATE sub_queue SET state = 'accepted', credit = 'owed' WHERE seq = 2");
  db.prepare(ACCEPT_ALERT_TWICE).run(AT, "[2]", "same-path");
  assert.equal(db.prepare("SELECT detail FROM sub_accept_alert WHERE seq = 2 AND kind = 'accepted_twice'").get().detail, "also accepted: 1");
  for (const finish of ["accepted", "landed"]) {
    if (finish === "landed") {
      db.exec("UPDATE sub_queue SET state = 'claimed' WHERE seq = 2");
      await store.report("claim-r2", [{ seq: 2, outcome: "landed", sha: landed }], NOW);
    }
    assert.deepEqual(await store.owed(NOW, 10, true), []);
    assert.deepEqual(await store.owed(NOW, 10), []);
    assert.equal(await store.credit([{ seq: 2, credit: "ok" }], NOW), 0);
    assert.deepEqual(await verdict(2, finish === "accepted" ? env : landed), { ok: true, already_credited: true });
    assert.deepEqual(db.prepare("SELECT * FROM oma_credit_awards").all(), original, "exactly one award for this path");
  }
});
