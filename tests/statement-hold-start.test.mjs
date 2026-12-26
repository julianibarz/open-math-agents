// OMA_STATEMENT_HOLD_FROM (lib/holdsenv.ts): when a "r"/"e" hold starts. One episode per statement in D1 (stmt_hold):
// it starts when a deploy carrying it is first served plus a margin, stays while deploys carry the same state, ends when a
// newer deploy no longer holds it (a later hold: a new start). An older deploy never overwrites a newer one. A failed read
// throws and keeps nothing. Data are EXAMPLES.
// Run: node --experimental-strip-types --no-warnings --test tests/statement-hold-start.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": `export const env = { get SUBMISSIONS() { return globalThis.__D1; }, get OMA_STATEMENT_HOLD_FROM() { return "2026-12-20"; } };
    export function waitUntil(p) { p.catch(() => {}); }`,
  "@/lib/catalog": "export const getProblem = () => undefined;",
  "@/lib/site": "export const REPO = 'example/demo';",
  "@/data/gen/statement_holds.json": "export default new Proxy({}, { get: (_, k) => globalThis.__HOLDS?.[k] });",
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

import { DatabaseSync } from "node:sqlite";
let now = Date.parse("2026-12-25T10:20:00Z");
Date.now = () => now;
let failing = false;
const sql = new DatabaseSync(":memory:");
globalThis.__D1 = { prepare: (q) => ({ bind: (...a) => ({ q, a }) }), async batch(st) {
  if (failing) throw new Error("D1 down");
  sql.exec("BEGIN");
  try { const out = st.map(({ q, a }) => (/^\s*SELECT/i.test(q) ? { results: sql.prepare(q).all(...a) } : (sql.prepare(q).run(...a), {}))); sql.exec("COMMIT"); return out; }
  catch (e) { sql.exec("ROLLBACK"); throw e; }
} };
const holds = (built, s) => ({ v: 2, upTo: "2026-12-24", built, treeAt: "2026-12-25T09:50:00.000Z", known: "mo-4 mo-7", s });
let iso = 0;
const fresh = () => import(`../lib/holdsenv.ts?isolate=${++iso}`);
const T = (x) => Date.parse(x);
const D1 = "2026-12-25T10:00:00.000Z", D2 = "2026-12-25T11:00:00.000Z", D3 = "2026-12-25T12:00:00.000Z";
const both = { "mo-4": ["2026-12-21", "e", "k4"], "mo-7": ["2026-12-21", "r", "k7"] };

test("first served + 10 min, one start for every isolate; a later deploy with the same state keeps it; an older one never overwrites", async () => {
  globalThis.__HOLDS = holds(D1, both);
  const m = await (await fresh()).statementHoldsFromEnv();
  assert.equal(m.get("mo-4"), T("2026-12-25T10:30:00Z"));
  assert.equal(m.get("*"), T("2026-12-25T09:50:00Z"), "a statement not known: from the commit the build read");
  now = T("2026-12-25T13:00:00Z");
  assert.equal((await (await fresh()).statementHoldsFromEnv()).get("mo-4"), T("2026-12-25T10:30:00Z"), "another isolate");
  globalThis.__HOLDS = holds(D2, both);
  assert.equal((await (await fresh()).statementHoldsFromEnv()).get("mo-7"), T("2026-12-25T10:30:00Z"), "a later deploy, same state");
  globalThis.__HOLDS = holds(D1, { "mo-4": ["2026-12-21", "e", "k4-old"] });
  const old = await (await fresh()).statementHoldsFromEnv();
  assert.equal(old.get("mo-4"), T("2026-12-25T10:30:00Z"), "an older deploy reads the newer row, writes nothing");
  assert.equal(sql.prepare("SELECT key FROM stmt_hold WHERE id = 'mo-4'").get().key, "k4");
});

test("released by a newer deploy, then held again with the same key: a new episode, never the old start", async () => {
  now = T("2026-12-25T14:00:00Z");
  globalThis.__HOLDS = holds(D3, { "mo-4": ["2026-12-21", "e", "k4"] }); // mo-7 read again: released
  await (await fresh()).statementHoldsFromEnv();
  globalThis.__HOLDS = holds(D2, both);
  assert.equal((await (await fresh()).statementHoldsFromEnv()).has("mo-7"), false, "an older isolate: released as the newer deploy says");
  now = T("2026-12-25T15:00:00Z");
  globalThis.__HOLDS = holds("2026-12-25T15:00:00.000Z", both);
  assert.equal((await (await fresh()).statementHoldsFromEnv()).get("mo-7"), T("2026-12-25T15:10:00Z"), "a new start");
});

test("a failed D1 read throws and keeps nothing: the next request asks again", async () => {
  const L = await fresh();
  failing = true;
  await assert.rejects(L.statementHoldsFromEnv());
  failing = false;
  assert.equal((await L.statementHoldsFromEnv()).get("mo-7"), T("2026-12-25T15:10:00Z"));
});
