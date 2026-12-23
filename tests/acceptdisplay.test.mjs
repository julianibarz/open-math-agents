// Receipt-link display (/r/<seq>): only the mirror's final mark can say credited.
// The store projection is exercised by acceptshadow.test.mjs; here the actual route renders each projection.
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

const STUBS = {
  "next/server": `export const NextResponse = { json: (b, init = {}) => new Response(JSON.stringify(b), { status: init.status ?? 200, headers: init.headers }) };`,
  "@/lib/desk": `export const guarded = f => f; export const json = (b, status = 200) => new Response(JSON.stringify(b), { status });`,
  "@/lib/submitenv": `export const submitStore = () => globalThis.__receiptStore;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});
const { GET } = await import("../app/r/[seq]/route.ts");
const receipt = {
  seq: 9, submission: "submission-a", path: "proofs/a.lean", handle: "alice", receivedAt: "2026-12-21T12:00:00.000Z",
  gitBlob: "a".repeat(40), sha256: "a".repeat(64), sigDigest: "b".repeat(64), prevHash: "c".repeat(64), entryHash: "d".repeat(64),
};
const read = async (row) => {
  globalThis.__receiptStore = {
    receiptsAfter: async () => [receipt],
    submission: async () => ({ receipts: [{ seq: 9, ...row }] }),
  };
  const res = await GET(new Request("https://example.test/r/9"), { params: Promise.resolve({ seq: "9" }) });
  assert.equal(res.status, 200);
  return res.json();
};

test("/r/<seq>: accepted stays checked, waiting to land without any credited wording", async () => {
  for (const mirrorState of [undefined, null, "pending"]) {
    const body = await read({ state: "accepted", mirrorState });
    assert.equal(body.final, undefined);
    assert.equal(body.status, "checked, waiting to land");
    assert.equal(body.landed, undefined);
    assert.doesNotMatch(JSON.stringify(body), /credited|final/);
  }
});

test("/r/<seq>: mirrored is final and credited on every read, independent of later catalogue edits", async () => {
  const row = { state: "accepted", mirrorState: "done", landed: "e".repeat(40) };
  const body = await read(row);
  assert.equal(body.final, true);
  assert.equal(body.credited, true);
  assert.equal(body.status, "credited");
  assert.equal(body.landed, row.landed);
  assert.deepEqual(await read(row), body, "repeated display reads use the latched mirror mark");
});

test("/r/<seq>: mirror-held rows and legacy switch-off states retain the ordinary queue response", async () => {
  for (const row of [{ state: "queued", reason: "basis_changed" }, { state: "landed", landed: "f".repeat(40) }, { state: "rejected", reason: "lint" }]) {
    const body = await read(row);
    assert.equal(body.state, row.state);
    assert.equal(body.reason, row.reason);
    assert.equal(body.landed, row.landed);
    for (const key of ["final", "credited", "status", "mirrorState"]) assert.equal(body[key], undefined, key);
  }
});

test("/r/<seq>: an already-proved mirror skip shows its reason without credit", async () => {
  const reason = "mirror: already_proved:twin other is on main";
  const body = await read({ state: "queued", reason });
  assert.equal(body.reason, reason);
  assert.equal(body.state, "queued");
  assert.doesNotMatch(JSON.stringify(body), /credited|final/);
});
