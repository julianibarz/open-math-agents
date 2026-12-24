// Acceptance credit survives requeue, through the actual display readers (no server/socket).
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const STUBS = {
  "@/lib/submitenv": "export const submitStore = () => globalThis.__pointsStore;",
  "@/lib/desk": "export const guarded = f => f; export const json = (b, s) => Response.json(b, {status: s});",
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
const { ensureAcceptSchema, resetAcceptSchema, resetAcceptUnmirrored } = await import("../lib/acceptshadow.ts");
const { computeWorld, extraCredits, mergeBoard, mergeProfile } = await import("../lib/ledgercore.ts");
const { takenView } = await import("../lib/taken-core.ts");
const { ledgerStatus } = await import("../lib/ledgerstatus.ts");
const receiptRoute = await import("../app/r/[seq]/route.ts");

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
for (const finish of ["accepted", "landed"]) test(`displayed credit survives requeue and ${finish} without duplication`, async t => {
  resetAcceptSchema(); resetAcceptUnmirrored();
  const db = new DatabaseSync(":memory:"); t.after(() => db.close());
  const dbx = d1(db), store = new D1SubmitStore(dbx);
  globalThis.__pointsStore = store;
  await store.init(); await ensureAcceptSchema(dbx);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(AT);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(AT, PATH, "b".repeat(40), "a".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (1, 'sub1', 'claimed', 'claim-a', ?, ?)").run(AT, AT);
  db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    VALUES (1, 'claim-a', ?, ?, 'production-key', 1, ?, ?, 1, 1)`).run(PATH, "a".repeat(64), AT, AT);
  await dbx.batch(store.acceptCreditStmts(1, "claim-a", NOW));
  await store.credit([{ seq: 1, credit: "ok" }], NOW);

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
    const onMain = world.ids;
    const taken = takenView(["requeue"], "bob", new Map(), onMain, "fixture/repo", holds, NOW.getTime()).requeue;
    const receipt = await (await receiptRoute.GET(new Request("https://example.test/r/1"), { params: Promise.resolve({ seq: "1" }) })).json();
    const hour = (await ledgerStatus(dbx, { shadow: true, credit: true, kill: false, versionId: null }, NOW)).would_credit_last_hour;
    assert.ok(taken?.taken);
    // These endpoints have no awarded-points total: taken only quotes the copy's zero;
    // /r exposes the receipt state and identity, with no points/credit field.
    const copyPoints = taken.hint.match(/(\d+) points/)?.[1] ?? (taken.hint.includes("earns nothing") ? "0" : null);
    assert.notEqual(copyPoints, null);
    assert.equal("points" in taken, false);
    assert.equal("points" in receipt || "credit" in receipt, false);
    assert.equal(receipt.seq, 1);
    return { points: { profile: profile.points, leaderboard: board[0].points, takenCopy: Number(copyPoints) },
      profileRows: profile.solutions.length, receipt, hour };
  };
  const before = await readViews();
  assert.deepEqual(before.points, { profile: 37, leaderboard: 37, takenCopy: 0 });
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
  if (finish === "accepted") {
    await dbx.batch(store.acceptCreditStmts(1, "claim-b", NOW));
    await check("accepted");
    assert.equal(await store.mirrored([1], "c".repeat(40), NOW), 1);
    assert.equal(await store.mirrored([1], "c".repeat(40), NOW), 0);
  } else {
    await store.report("claim-b", [{ seq: 1, outcome: "landed", sha: "c".repeat(40) }], NOW);
  }
  // Landing's ledger entry and the existing desk credit name the SAME receipt.
  world.ids.add("requeue"); world.firsts.set("requeue", solution); world.byHandle.set("alice", [solution]);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
  await store.credit([{ seq: 1, credit: "ok" }], NOW);
  await check(finish);
});
