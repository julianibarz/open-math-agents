// GET /api/compensation (app/api/compensation/route.ts): valid records only; pr a number or receipt:<seq>; &step picks a
// cap-forgotten record among those of a shared batch pull request. Records are EXAMPLES; the profile is stubbed.
// Run: node --experimental-strip-types --no-warnings --test tests/compensation-route.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const REPO = "example/demo";
const STUBS = {
  "next/server": "export const NextResponse = { json: (body, init = {}) => new Response(JSON.stringify(body), { status: init.status ?? 200, headers: init.headers }) };",
  "@/lib/db": "export const getProfile = async (h) => globalThis.__profiles[h.toLowerCase()] ?? null;",
  "@/lib/compensation": `import { compensationRecords } from ${JSON.stringify(new URL("../lib/ledgercore.ts", import.meta.url).href)}; export const compensationList = () => compensationRecords(globalThis.__records, ${JSON.stringify(REPO)});`,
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
const cap = (handle, problem, pr, extra = {}) => ({ handle, problem, pr, points: 5, landed_pr: pr, landed_at: "2026-11-29T00:00:00Z", at: "2026-11-29T00:00:00Z", kind: "cap-forgotten", added_on: "2026-12-26", reason: "EXAMPLE", ...extra });
globalThis.__records = [
  cap("alice", "Demo.R4.H1", 300, { added_on: "2026-12-25" }), // (not valid: never answered)
  cap("alice", "Demo.R4.H1", 300), cap("bob", "Demo.R4.H2", 300), cap("carol", "Demo.R6.H1", "receipt:4512"),
];
globalThis.__profiles = {
  alice: { compensation: [{ problem_id: "Demo.R4.H1", pr_url: `https://github.com/${REPO}/pull/300#Demo.R4.H1`, points: 5, created_at: "2026-12-26T00:00:00.000Z" }] },
  bob: { compensation: [{ problem_id: "Demo.R4.H2", pr_url: `https://github.com/${REPO}/pull/300#Demo.R4.H2`, points: 5, created_at: "2026-12-26T00:00:00.000Z" }] },
  carol: { compensation: [{ problem_id: "Demo.R6.H1", pr_url: "receipt:4512", points: 5, created_at: "2026-12-26T00:00:00.000Z" }] },
};
const { GET } = await import("../app/api/compensation/route.ts");
const ask = async (q) => { const r = await GET(new Request(`https://example.test/api/compensation?${q}`)); return [r.status, await r.json()]; };

test("a receipt, a shared batch pull request by step, and only valid records", async () => {
  const [s1, carol] = await ask("pr=receipt:4512");
  assert.deepEqual([s1, carol.handle, carol.live, carol.shown], [200, "carol", true, 5]);
  const [, first] = await ask("pr=300");
  assert.deepEqual([first.handle, first.live, first.others], ["alice", true, 1]);
  const [, bob] = await ask("pr=300&step=Demo.R4.H2");
  assert.deepEqual([bob.handle, bob.problem, bob.live], ["bob", "Demo.R4.H2", true]);
  assert.equal((await ask("pr=300&step=Nope"))[0], 404);
  assert.equal((await ask("pr=receipt:x"))[0], 400);
  assert.equal((await ask("pr=4512"))[0], 404);
});
