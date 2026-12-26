// OMA_ESCROW_STORE_FROM on (lib/ledger.ts getWorld): no world is built from a failed, empty or partial read of the
// store's steps: getWorld fails as a failed ledger read does (lib/db.ts ledgerBase keeps its last base and publishes
// nothing); a new isolate checks its first read against the mark kept in KV. No total goes down.
// Run: node --experimental-strip-types --no-warnings --test tests/escrow-store-read.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": `export const env = { get DESK_KV() { return globalThis.__KV; }, get OMA_ESCROW_STORE_FROM() { return globalThis.__STORE_FROM; },
    get OMA_STATEMENT_HOLD_FROM() { return globalThis.__STMT_FROM; }, get SUBMISSIONS() { return globalThis.__D1; } };
    export function waitUntil(p) { if (!globalThis.__waitUntil) throw new Error("no request context"); globalThis.__waitUntil(p); }`,
  "@/lib/catalog": "export const getProblem = (id) => (id === 'Demo' ? { kind: 'open', difficulty: 40 } : undefined);",
  "@/lib/site": "export const REPO = 'example/demo';",
  "@/data/gen/statement_holds.json": "export default new Proxy({}, { get: (_, k) => globalThis.__HOLDS?.[k] });",
  // (the switch's frozen list, made for its date: lib/escrowfrozen.ts)
  "@/content/escrow_store_frozen.json": "export default { from: '2026-12-01', ids: ['Demo.R9'] };",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

let now = Date.parse("2026-12-10T12:00:00Z");
Date.now = () => now;
const { heldFromTable, mergeProfile, extraCredits } = await import("../lib/ledgercore.ts");

function fakeKV() {
  const data = new Map();
  return { data, async get(k, o) { if (!data.has(k)) return null; return o?.type === "text" ? data.get(k) : JSON.parse(data.get(k)); }, async put(k, v) { data.set(k, v); } };
}
const e = (pr, path, handle, merged_at, hyps = null) => ({ pr, path, kind: path.startsWith("reductions/") ? "reduction" : "proof", id: path.replace(/^\w+\/|\.lean$/g, ""), handle, agent: null, model: null, merged_at, polarity: "proof", hyps });
function putLedger(kv, list, v) {
  kv.data.set("ledger:v1:s0", JSON.stringify({ v, list }));
  kv.data.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: list.length, v } }, count: list.length, at: "" }));
}
// Demo.R1 is in the ledger and proved (both steps); Demo.R2 is in the store only, H1 proved after the date, H2 open.
// Store read: compact rows [id, points, solved, reduction_by, created_at, pr].
const STORE = "2026-12-01";
const rows = [
  ["Demo.R1.H1", 19, 1, "rex", "2026-11-30T00:00:00Z", ""], ["Demo.R1.H2", 19, 1, "rex", "2026-11-30T00:00:00Z", ""],
  ["Demo.R2.H1", 19, 1, "sam", "2026-11-30T00:00:00Z", ""], ["Demo.R2.H2", 19, 0, "sam", "2026-11-30T00:00:00Z", ""],
];
const list = [
  e(1, "reductions/Demo.R1.lean", "rex", "2026-11-30T20:00:00.000Z", 2),
  e(2, "proofs/Demo.R1.H1.lean", "ann", "2026-12-02T00:00:00.000Z"),
  e(3, "proofs/Demo.R1.H2.lean", "bob", "2026-12-02T01:00:00.000Z"),
  e(4, "proofs/Demo.R2.H1.lean", "cy", "2026-12-02T02:00:00.000Z"),
];
let iso = 0;
const totals = (w) => { const t = {}; for (const c of w.credits) t[c.handle] = (t[c.handle] ?? 0) + c.points; return t; };
const view = (w) => {
  const table = heldFromTable(JSON.parse(JSON.stringify(w.escrowTable())));
  const profile = (h) => mergeProfile(null, h, w, [], extraCredits(w, []))?.points ?? 0;
  return { world: totals(w), table: w.credits.map((c) => table(c)), profiles: Object.fromEntries(["ann", "bob", "cy"].map((h) => [h, profile(h)])) };
};
const notLower = (a, b) => { for (const k of Object.keys(a.world)) assert.ok((b.world[k] ?? 0) >= a.world[k], k); for (const k of Object.keys(a.profiles)) assert.ok(b.profiles[k] >= a.profiles[k], k); };

test("switch on: the steps read fails, is empty, is short, then works; no world from a bad read, no total goes down", async () => {
  const kv = fakeKV(); globalThis.__KV = kv; globalThis.__STORE_FROM = STORE;
  putLedger(kv, list, "a");
  const L = await import(`../lib/ledger.ts?isolate=${++iso}`);
  // no world yet: a failed or empty read fails as a failed ledger read does
  await assert.rejects(L.getWorld(async () => { throw new Error("down"); }), /steps read unusable/);
  await assert.rejects(L.getWorld(async () => []), /steps read unusable/);
  const good = await L.getWorld(async () => rows);
  const g = view(good);
  assert.equal(g.world.cy ?? 0, 0, "Demo.R2.H1 held: Demo.R2.H2 open in the store");
  // the same ledger: its world, without a read
  assert.equal(await L.getWorld(async () => { throw new Error("down"); }), good);
  // the ledger changes; the steps read then fails, is empty, then is short: no world for it (the caller keeps its own)
  putLedger(kv, [...list, e(5, "proofs/Other.lean", "dee", "2026-12-03T00:00:00.000Z")], "b");
  for (const bad of [async () => { throw new Error("down"); }, async () => [], async () => rows.slice(0, 2)]) {
    now += 61_000;
    await assert.rejects(L.getWorld(bad), /steps read unusable/);
  }
  // it works again: a new world, nothing lower
  now += 61_000;
  const back = await L.getWorld(async () => rows);
  assert.notEqual(back, good);
  notLower(g, view(back));
  assert.deepEqual(view(back).table, g.table.concat(view(back).table.slice(g.table.length)));
  // a new isolate: its first read is checked against the mark the first one kept
  assert.equal(kv.data.get("ledger:v1:stepsmark"), "4");
  const L2 = await import(`../lib/ledger.ts?isolate=${++iso}`);
  await assert.rejects(L2.getWorld(async () => rows.slice(0, 3)), /steps read unusable/);
  notLower(g, view(await L2.getWorld(async () => rows)));
});

test("switch off: as before, a failed steps read still builds a world", async () => {
  const kv = fakeKV(); globalThis.__KV = kv; globalThis.__STORE_FROM = undefined;
  putLedger(kv, list, "a");
  const L = await import(`../lib/ledger.ts?isolate=${++iso}`);
  const w = await L.getWorld(async () => { throw new Error("down"); });
  assert.ok(w.credits.length > 0);
});

test("switch on, no world at hand: every step proof from the date is held on board, solved list and profile (never paid for the moment)", async () => {
  const kv = fakeKV(); globalThis.__KV = kv; globalThis.__STORE_FROM = STORE;
  const L = await import(`../lib/ledger.ts?isolate=${++iso}`);
  const { mergeBoard, mergeSolved } = await import("../lib/ledgercore.ts");
  const w = await L.holdingWorld();
  assert.deepEqual(w.compensation ?? [], [], "no compensation: whether a step's is held needs the ledger");
  const row = (id, handle, points, at) => ({ problem_id: id, handle, agent: null, model: null, polarity: "proof", pr_url: `https://github.com/example/demo/pull/${points}`, points, contributors: null, created_at: at });
  const dbSolved = [row("Demo.R7.H1", "ann", 19, "2026-12-02T00:00:00.000Z"), row("Demo.R7.H2", "bob", 18, "2026-11-20T00:00:00.000Z"), row("Other", "cy", 30, "2026-12-02T00:00:00.000Z")];
  const extra = extraCredits(w, dbSolved);
  const board = mergeBoard(["ann", "bob", "cy"].map((h) => ({ handle: h, solved: 1, disproofs: 0, points: dbSolved.find((r) => r.handle === h).points, agent: null, model: null, claims: 0, handed_back: 0, last_seen: null })), undefined, dbSolved, undefined, extra, w);
  assert.deepEqual(["ann", "bob", "cy"].map((h) => board.find((r) => r.handle === h).points), [0, 18, 30]);
  assert.deepEqual(mergeSolved(dbSolved, extra, w).map((s) => s.points), [0, 18, 30]);
  const p = mergeProfile({ handle: "ann", solutions: [{ ...dbSolved[0], handle: undefined }], points: 19, live: [], events: [], claims: 0 }, "ann", w, dbSolved, extra);
  assert.equal(p.points, 0);
  globalThis.__STORE_FROM = undefined;
  assert.equal(await (await import(`../lib/ledger.ts?isolate=${++iso}`)).holdingWorld(), null, "switch off: the database's rows as before");
});

test("both switches on, the statement holds' D1 read fails: holdingWorld still holds the steps and every mo-* statement (never the database's rows)", async () => {
  const kv = fakeKV(); globalThis.__KV = kv; globalThis.__STORE_FROM = STORE; globalThis.__STMT_FROM = "2026-12-01";
  globalThis.__HOLDS = { v: 2, upTo: "2026-12-09", built: "2026-12-09T00:00:00.000Z", known: "mo-5", s: { "mo-5": ["2026-12-02", "r", "k5"] } };
  globalThis.__D1 = { prepare: () => ({ bind: () => ({}) }), async batch() { throw new Error("D1 down"); } };
  try {
    const L = await import(`../lib/ledger.ts?isolate=${++iso}`);
    await assert.rejects(L.getWorld(async () => []), "the full world is not built from it (nothing published)");
    const w = await L.holdingWorld();
    assert.ok(w, "a holding world, not null");
    const p = (id, at) => ({ problem_id: id, handle: "ann", polarity: "proof", created_at: at, pr_url: "https://github.com/example/demo/pull/9", points: 5 });
    assert.ok(w.held(p("mo-5", "2026-12-03T00:00:00.000Z")), "a mo-* proof from the date: held");
    assert.ok(w.held(p("mo-77", "2026-12-03T00:00:00.000Z")), "any mo-* statement: held (fails closed)");
    assert.ok(w.held(p("Demo.R7.H1", "2026-12-03T00:00:00.000Z")), "a step proof from the store date: held");
    assert.equal(w.held(p("mo-5", "2026-11-20T00:00:00.000Z")), false, "before the date: as before");
  } finally { globalThis.__STMT_FROM = undefined; globalThis.__D1 = undefined; globalThis.__STORE_FROM = undefined; }
});
