// OMA_STATEMENT_HOLD_FROM (lib/ledger.ts statementHoldsFromEnv): when a "r"/"e" state starts. The first time an isolate
// meets its key, plus a margin for the deploy before to stop serving, rounded up: kept in KV, one key per state, written
// once, never moved. A failed KV read writes nothing and is not kept. Data are EXAMPLES.
// Run: node --experimental-strip-types --no-warnings --test tests/statement-hold-start.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": `export const env = { get DESK_KV() { return globalThis.__KV; }, get OMA_STATEMENT_HOLD_FROM() { return "2026-12-20"; } };
    export function waitUntil(p) { p.catch(() => {}); }`,
  "@/lib/catalog": "export const getProblem = () => undefined;",
  "@/lib/site": "export const REPO = 'example/demo';",
  "@/data/gen/statement_holds.json": "export default globalThis.__HOLDS;",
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

let now = Date.parse("2026-12-25T10:20:00Z");
Date.now = () => now;
let failing = false;
const data = new Map();
globalThis.__KV = { async get(k) { if (failing) throw new Error("KV down"); return data.get(k) ?? null; }, async put(k, v) { data.set(k, v); } };
globalThis.__HOLDS = { v: 2, upTo: "2026-12-24", built: "2026-12-25T10:00:00.000Z", treeAt: "2026-12-25T09:50:00.000Z", known: "mo-4 mo-7",
  s: { "mo-4": ["2026-12-21", "e", "k4"], "mo-7": ["2026-12-21", "r", "k7"] } };
let iso = 0;
const fresh = () => import(`../lib/holdsenv.ts?isolate=${++iso}`);
const T = (s) => Date.parse(s);

test("first served: now + 10 min, rounded up to 15 min, kept per key; a later isolate or deploy reads it back", async () => {
  data.set("ledger:v1:stmtseen:k7", String(T("2026-12-24T08:00:00Z")));
  const m = await (await fresh()).statementHoldsFromEnv();
  assert.equal(m.get("mo-7"), T("2026-12-24T08:00:00Z"), "kept: never moved");
  assert.equal(m.get("mo-4"), T("2026-12-25T10:30:00Z"), "10:20 + 10 min, rounded up");
  assert.equal(data.get("ledger:v1:stmtseen:k4"), String(T("2026-12-25T10:30:00Z")));
  assert.equal(m.get("*"), T("2026-12-25T09:50:00Z"), "a statement not known: from the commit the build read");
  now += 3 * 3_600_000;
  assert.equal((await (await fresh()).statementHoldsFromEnv()).get("mo-4"), T("2026-12-25T10:30:00Z"), "a later isolate: the same start");
});

test("a failed KV read writes nothing and is not kept: the next request asks again", async () => {
  data.clear();
  data.set("ledger:v1:stmtseen:k7", String(T("2026-12-24T08:00:00Z")));
  const L = await fresh();
  failing = true;
  const m = await L.statementHoldsFromEnv();
  assert.ok(m.get("mo-7") > T("2026-12-24T08:00:00Z"), "this request only");
  assert.equal(data.get("ledger:v1:stmtseen:k7"), String(T("2026-12-24T08:00:00Z")), "not overwritten");
  failing = false;
  assert.equal((await L.statementHoldsFromEnv()).get("mo-7"), T("2026-12-24T08:00:00Z"));
});
