// Acceptance credit survives requeue, through the actual display readers (no server/socket).
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const STUBS = {
  "@/lib/acceptenv": "export const acceptCreditAtAcceptance = () => false;",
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
const { acceptShadow, parseAcceptFiles, ensureAcceptSchema, ensurePrLedgerSchema, resetAcceptSchema, resetAcceptUnmirrored,
  resetPrLedgerSchema } = await import("../lib/acceptshadow.ts");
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
for (const finish of ["accepted", "landed"]) test(`displayed credit survives requeue, stale recheck and ${finish} without duplication`, async t => {
  resetAcceptSchema(); resetAcceptUnmirrored(); resetPrLedgerSchema();
  const db = new DatabaseSync(":memory:"); t.after(() => db.close());
  const dbx = d1(db), store = new D1SubmitStore(dbx, { creditFinal: true });
  globalThis.__pointsStore = store;
  await store.init(); await ensureAcceptSchema(dbx); await ensurePrLedgerSchema(dbx);
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(AT);
  db.prepare("INSERT INTO sub_receipts VALUES (1, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(AT, PATH, "b".repeat(40), "a".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (1, 'sub1', 'claimed', 'claim-a', ?, ?)").run(AT, AT);
  db.prepare(`INSERT INTO sub_accept (seq, claim, path, sha256, key_id, sig_ok, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    VALUES (1, 'claim-a', ?, ?, 'production-key', 1, ?, ?, 1, 1)`).run(PATH, "a".repeat(64), AT, AT);
  await dbx.batch(store.acceptCreditStmts(1, "claim-a", NOW));
  // Seed a legacy award: the new live-acceptance path deliberately grants no provisional credit.
  db.prepare("UPDATE sub_queue SET credit = 'ok', landed_at = ?").run(AT);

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
    const hour = (await ledgerStatus(dbx, { shadow: true, credit: true, creditFinal: true, kill: false, versionId: null }, NOW)).would_credit_last_hour;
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
  const deps = { creditFinal: true, maxAgeMs: 30 * 60_000, live: (seq, claim, now) => store.acceptCreditStmts(seq, claim, now),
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
    assert.equal(reaccepted.credited, false, "the mirror has not finalized this acceptance yet");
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
