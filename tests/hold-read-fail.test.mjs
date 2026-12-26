// A hold switch on (OMA_STATEMENT_HOLD_FROM, OMA_ESCROW_STORE_FROM) and a read of the holds or the steps that fails: no
// visitor path shows a total made from it. Without a last good copy the request is an error; with one, the answer is
// the same as from that copy. Never a total lowered for a moment by holds assumed on failure. lib/db.ts with KV, the
// data centre's cache, the database and D1 in memory. Data are EXAMPLES.
// Run: node --experimental-strip-types --no-warnings --test tests/hold-read-fail.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const SETTLED = [], META = {}; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: id, kind: 'open', difficulty: 30, fields: [], source: 'demo' });",
  "@/data/gen/statement_holds.json": "export default new Proxy({}, { get: (_, k) => globalThis.__HOLDS?.[k] });",
  "@/content/escrow_store_frozen.json": "export default { from: '2026-12-01', ids: ['Demo9.R9'] };",
};
const query = (u) => { try { return new URL(u).search; } catch { return ""; } };
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${encodeURIComponent(name)}`, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    // (every module of an isolate carries its number: a fresh isolate has its own copy of each)
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${query(ctx.parentURL)}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { source: STUBS[decodeURIComponent(url.slice(5))], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });

let now = Date.parse("2026-12-24T18:00:00Z");
Date.now = () => now;
const kv = new Map(), ends = new Map();
let colo = new Map(), d1Down = false;
g.__pending = [];
const live = (k) => { if ((ends.get(k) ?? Infinity) <= now) { kv.delete(k); ends.delete(k); } return kv.get(k); };
g.__env = {
  DESK_KV: {
    async get(k, o) { const t = live(k); if (t === undefined) return null; if (o?.type === "stream") return new Response(t).body; if (o?.type === "arrayBuffer") return new TextEncoder().encode(t).buffer; return o?.type === "json" ? JSON.parse(t) : t; },
    async put(k, v, o) { kv.set(k, typeof v === "string" ? v : await new Response(v).text()); ends.set(k, now + (o?.expirationTtl ?? 1e9) * 1000); },
    async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name })) }; },
  },
  SUBMISSIONS: { prepare: (q) => ({ bind: (...a) => ({ q, a }) }), async batch(st) { if (d1Down) throw new Error("D1 down"); return st.map((s) => (/^\s*SELECT/i.test(s.q) ? { results: [] } : {})); } },
  OMA_STATEMENT_HOLD_FROM: "2026-12-01",
};
g.caches = { default: { async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); }, async put(r, res) { colo.set(r.url, await res.text()); }, async delete(r) { return colo.delete(r.url); } } };
const DB = {
  solved_compact: [["Demo1.demo_1", "alice", null, null, 0, "g:1", 30, "2026-12-20T00:00:00Z"]], steps_compact: [], live: [], active_ids: [], profile: null,
  stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [], solvedToday: 0, claimsToday: 0, contributors: 1 },
  leaderboard2: [{ handle: "alice", points: 30, solved: 1, disproofs: 0, claims: 0, handed_back: 0, last_seen: null, agent: null, model: null }],
};
g.fetch = async (_u, init) => { const { p_fn } = JSON.parse(init.body); return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 }); };
const entry = (pr, id, handle, merged_at) => ({ pr, path: `proofs/${id}.lean`, kind: "proof", id, handle, agent: null, model: null, merged_at, polarity: "proof", hyps: null });
kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: [entry(1, "Demo1.demo_1", "alice", "2026-12-20T00:00:00.000Z"), entry(2, "mo-5", "bob", "2026-12-21T00:00:00.000Z")] }));
kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 2, v: "v1" } }, count: 2, at: "" }));
// a build list that holds a re-opened statement (its hold start read from D1)
g.__HOLDS = { v: 2, upTo: "2026-12-23", built: "2026-12-23T00:00:00.000Z", treeAt: "2026-12-23T00:00:00.000Z", known: "mo-5", s: { "mo-5": ["2026-12-02", "r", "k5"] } };
const settle = async () => { while (g.__pending.length) await Promise.allSettled(g.__pending.splice(0)); };
let n = 0;
const isolate = () => import(`../lib/db.ts?i=${++n}`);
const PATHS = {
  "/api/solved": (db) => db.getSolved(),
  "board": (db) => db.getLeaderboard2(),
  "profile": (db) => db.getProfileRead("alice").then((r) => r.value),
};

for (const [name, read] of Object.entries(PATHS)) {
  test(`${name}: the holds unreadable and no last good copy: an error, never a total made without them or with holds assumed`, async () => {
    colo = new Map(); d1Down = true;
    try {
      const db = await isolate();
      await assert.rejects(read(db), /no base while a hold switch is on/);
      await settle();
    } finally { d1Down = false; }
  });
  test(`${name}: the holds then the steps unreadable with a last good copy: the same answer as from it`, async () => {
    colo = new Map(); d1Down = false;
    const db = await isolate();
    const before = JSON.stringify(await read(db));
    await settle();
    // past every copy's age: the next read rebuilds, and the steps' read fails (OMA_ESCROW_STORE_FROM on now)
    now += 3_600_000; colo = new Map(); g.__env.OMA_ESCROW_STORE_FROM = "2026-12-01"; const steps = DB.steps_compact; delete DB.steps_compact;
    try {
      assert.equal(JSON.stringify(await read(db)), before);
    } finally { DB.steps_compact = steps; delete g.__env.OMA_ESCROW_STORE_FROM; await settle(); }
  });
}

test("weekly ranks and the profile slices: the holds unreadable gives no table (the last copy stays), never one made without them", async () => {
  d1Down = true;
  try {
    const T = await import(`../lib/tablesmake.ts?i=${++n}`), K = await import(`../lib/profileslicekv.ts?i=${++n}`);
    kv.set("pslice:v1:escrow", JSON.stringify({ at: now, r: [] }));
    assert.equal(await T.heldIn(["mo-5.R1.H1"]), null);
    assert.equal(await K.readEscrowHeld(), null);
  } finally { d1Down = false; }
});
