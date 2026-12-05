// The site's index of main (lib/mainindex.ts, lib/submitstore.ts main_files/main_sync, POST /api/queue main_sync):
// normLen against tools/prooflen.py (the batch job's "comments and spaces not counted") on fixed and random sources and
// Python's whitespace over every code point; the D1 store's sync (full loads in chunks, deltas, the base check, a sync
// in progress, added_at kept) on node:sqlite; freshMainIndex failing open; the route's action behind the workflow token.
// Run: node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs   (Node 22.13+, python3)
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { MAIN_INDEX_MAX_AGE_MS, MAIN_SYNC_MAX, freshMainIndex, isShorter, mainSyncAction, normLen, parseMainSync, stripLean } from "../lib/mainindex.ts";

const TOOLS = fileURLToPath(new URL("../tools", import.meta.url));
// prooflen.py on each source, read as the job reads a file (UTF-8 bytes, errors replaced, universal newlines)
function pyLens(sources) {
  const prog = `import io, json, sys; sys.path.insert(0, sys.argv[1]); import prooflen
src = json.load(sys.stdin)
print(json.dumps([len(prooflen.strip(io.TextIOWrapper(io.BytesIO(s.encode("utf-8")), encoding="utf-8", errors="replace").read())) for s in src]))`;
  return JSON.parse(execFileSync("python3", ["-I", "-c", prog, TOOLS], { input: JSON.stringify(sources), maxBuffer: 1 << 26 }).toString());
}

test("normLen is tools/prooflen.py's length: fixed cases", () => {
  const cases = [
    "", "a b\n  c -- note\n/- x /- nested -/ y -/d", 's := "-- x /- y" ++ t', 'theorem x : True := by\n  trivial',
    "a -- comment\r\nb", "a -- comment\rb", "a\r\n\r\nb", 'x "unterminated -- string', 'x "esc \\" -- still string" y',
    'x "ends with backslash\\', "/- never closed", "a /- -/ b -/ c", "a -/ b", "-- only a comment", "a---b", "a/--b-/c",
    "λ x, x ∘ y -- ∀", "𝔽 𝕜 -- astral", '"𝔽\\𝔽" --x', "a\u00a0b\u2003c\u3000d\u0085e\u001cf\ufeffg\u200bh", "tab\tvtab\vff\f",
    "\ufefftheorem t", "a\u2028b\u2029c", "/-/ x -/ y", "/--/ y", "\"\"--", "''-- x", "a -/- b",
  ];
  assert.deepEqual(cases.map(normLen), pyLens(cases));
  assert.equal(stripLean("a b\n  c -- note\n/- x /- nested -/ y -/d"), "abcd");
  assert.equal(stripLean('s := "-- x /- y" ++ t'), 's:="--x/-y"++t');
});

test("normLen is tools/prooflen.py's length: random sources", () => {
  const alphabet = ["-", "-", "/", "/", '"', "\\", " ", "\n", "\r", "\t", "a", "b", "λ", "𝔽", "\u00a0", "\u0085", "\u001f", "\ufeff", "\u3000", "{", "}"];
  let seed = 12345;
  const rnd = (n) => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed % n; };
  const sources = Array.from({ length: 3000 }, () => Array.from({ length: rnd(60) }, () => alphabet[rnd(alphabet.length)]).join(""));
  const py = pyLens(sources);
  const bad = sources.map((s, i) => [s, normLen(s), py[i]]).filter(([, a, b]) => a !== b);
  assert.deepEqual(bad.slice(0, 5), []);
});

test("normLen's whitespace is Python's, over every code point", () => {
  const prog = "import re, sys, json; print(json.dumps([c for c in range(sys.maxunicode + 1) if re.match(r'\\s', chr(c))]))";
  const py = new Set(JSON.parse(execFileSync("python3", ["-I", "-c", prog]).toString()));
  const js = new Set();
  for (let c = 0; c <= 0x10ffff; c++) {
    if (c >= 0xd800 && c <= 0xdfff) continue;
    if (normLen("a" + String.fromCodePoint(c) + "b") === 2) js.add(c);
  }
  // (\r is not whitespace to the scan but a newline, as Python's universal newlines read it: removed all the same)
  assert.deepEqual([...js].sort((a, b) => a - b), [...py].sort((a, b) => a - b));
});

test("the shortest-proof thresholds (prooflen.py shorter)", () => {
  assert.ok(isShorter(1000, 950)); assert.ok(!isShorter(1000, 951)); assert.ok(!isShorter(100, 81)); assert.ok(isShorter(100, 80));
});

// --- the D1 store ------------------------------------------------------------------------------------------------------
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
function d1(db) {   // as tests/submit.test.mjs
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const C1 = "1".repeat(40), C2 = "2".repeat(40), C3 = "3".repeat(40), B = (c) => c.repeat(40);
const e = (path, blob, normLen, addedAt) => ({ path, blob: B(blob), normLen, addedAt });
const T0 = new Date("2026-12-05T10:00:00Z"), later = (min) => new Date(T0.getTime() + min * 60_000);

test("the D1 store: a full load in chunks, deltas, the base check, a sync in progress", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  assert.equal(await s.mainIndex(), null);
  assert.deepEqual(await s.mainSyncState(), { commit: null, syncedAt: null, pending: null, pendingAt: null });
  assert.equal(await freshMainIndex(s, T0), null);
  // a delta with no index: refused (the job sends a full load)
  assert.equal(await s.mainSync(C1, C2, [], [], T0), "base_mismatch");
  assert.equal(await s.mainSync(C1, null, [], [], T0), "base_mismatch", "base null without reset");
  // a full load in two chunks: no index until the last
  assert.equal(await s.mainSync(C1, null, [e("statements/a.lean", "a", null, "2026-11-01T00:00:00.000Z"), e("proofs/a.lean", "b", 120, "2026-11-02T00:00:00.000Z")], [], T0, { reset: true, more: true }), "ok");
  assert.equal(await s.mainIndex(), null);
  assert.equal(await freshMainIndex(s, T0), null);
  assert.deepEqual(await s.mainSyncState(), { commit: null, syncedAt: null, pending: C1, pendingAt: T0.toISOString() });
  // (another commit's chunk meanwhile: refused)
  assert.equal(await s.mainSync(C2, null, [e("statements/z.lean", "f", null, "2026-11-01T00:00:00Z")], [], T0), "base_mismatch");
  assert.equal(await s.mainSync(C1, null, [e("reductions/a.R1.lean", "c", null, "2026-11-03T00:00:00.000Z")], [], later(1)), "ok");
  assert.deepEqual(await s.mainIndex(), { commit: C1, syncedAt: later(1).toISOString() });
  assert.deepEqual(await freshMainIndex(s, later(2)), { commit: C1, syncedAt: later(1).toISOString() });
  const all = await s.mainFiles(["statements/a.lean", "proofs/a.lean", "reductions/a.R1.lean", "statements/z.lean", "proofs/a.lean"]);
  assert.deepEqual(Object.fromEntries(all), {
    "statements/a.lean": { blob: B("a"), normLen: null, addedAt: "2026-11-01T00:00:00.000Z" },
    "proofs/a.lean": { blob: B("b"), normLen: 120, addedAt: "2026-11-02T00:00:00.000Z" },
    "reductions/a.R1.lean": { blob: B("c"), normLen: null, addedAt: "2026-11-03T00:00:00.000Z" },
  });
  // stale after MAIN_INDEX_MAX_AGE_MS; an empty sync confirms it again
  assert.equal(await freshMainIndex(s, new Date(later(1).getTime() + MAIN_INDEX_MAX_AGE_MS + 1)), null);
  assert.equal(await s.mainSync(C1, C1, [], [], later(40)), "ok");
  assert.ok(await freshMainIndex(s, later(41)));
  // a delta: a shorter proof replaces one (its first time kept), a statement removed, one added
  assert.equal(await s.mainSync(C2, C1, [e("proofs/a.lean", "d", 90, "2026-12-05T09:00:00Z"), e("statements/b.lean", "e", null, "2026-12-05T09:00:00Z")], ["statements/a.lean"], later(42)), "ok");
  const d = await s.mainFiles(["proofs/a.lean", "statements/a.lean", "statements/b.lean"]);
  assert.deepEqual(d.get("proofs/a.lean"), { blob: B("d"), normLen: 90, addedAt: "2026-11-02T00:00:00.000Z" });
  assert.equal(d.has("statements/a.lean"), false);
  assert.equal(d.get("statements/b.lean").addedAt, "2026-12-05T09:00:00Z");
  // an old base (another job synced first): nothing written
  assert.equal(await s.mainSync(C3, C1, [e("statements/c.lean", "f", null, "2026-12-05T09:00:00Z")], [], later(43)), "base_mismatch");
  assert.equal((await s.mainFiles(["statements/c.lean"])).size, 0);
  assert.equal((await s.mainIndex()).commit, C2);
  // a delta in chunks: the index is not used in between; a third commit's chunk is refused meanwhile
  assert.equal(await s.mainSync(C3, C2, [e("statements/c.lean", "f", null, "2026-12-05T09:30:00Z")], [], later(44), { more: true }), "ok");
  assert.deepEqual(await s.mainIndex(), { commit: C2, syncedAt: later(42).toISOString(), pending: C3 });
  assert.equal(await freshMainIndex(s, later(44)), null);
  assert.equal(await s.mainSync(C1, C2, [], [], later(44)), "base_mismatch");
  assert.equal(await s.mainSync(C3, C2, [], ["statements/b.lean"], later(45)), "ok");
  assert.deepEqual(await s.mainSyncState(), { commit: C3, syncedAt: later(45).toISOString(), pending: null, pendingAt: null });
  assert.deepEqual([...(await s.mainFiles(["statements/b.lean", "statements/c.lean"])).keys()], ["statements/c.lean"]);
  // a reset empties the index whatever it held
  assert.equal(await s.mainSync(C1, null, [e("proofs/x.lean", "9", 5, "2026-11-01T00:00:00Z")], [], later(50), { reset: true }), "ok");
  assert.deepEqual([...(await s.mainFiles(["proofs/a.lean", "statements/c.lean", "proofs/x.lean"])).keys()], ["proofs/x.lean"]);
  assert.equal((await s.mainIndex()).commit, C1);
  // many paths at once (over the 500 a statement)
  const many = Array.from({ length: MAIN_SYNC_MAX }, (_, i) => e(`proofs/m${i}.lean`, "a", i, "2026-11-01T00:00:00Z"));
  assert.equal(await s.mainSync(C2, C1, many, [], later(51)), "ok");
  const got = await s.mainFiles(many.map((x) => x.path).concat(["proofs/nope.lean"]));
  assert.equal(got.size, MAIN_SYNC_MAX);
  assert.equal(got.get("proofs/m1999.lean").normLen, 1999);
});

test("freshMainIndex fails open", async () => {
  const at = (syncedAt, extra = {}) => ({ mainIndex: async () => ({ commit: C1, syncedAt, ...extra }) });
  assert.equal(await freshMainIndex(null, T0), null);
  assert.equal(await freshMainIndex({}, T0), null, "a store without the index");
  assert.equal(await freshMainIndex({ mainIndex: async () => { throw new Error("D1 down"); } }, T0), null);
  assert.equal(await freshMainIndex({ mainIndex: async () => null }, T0), null);
  assert.equal(await freshMainIndex(at(T0.toISOString(), { pending: C2 }), T0), null, "a sync in progress");
  assert.equal(await freshMainIndex(at("not a time"), T0), null);
  assert.equal(await freshMainIndex(at(later(5).toISOString()), T0), null, "from the future");
  assert.ok(await freshMainIndex(at(later(-29).toISOString()), T0));
  assert.equal(await freshMainIndex(at(later(-31).toISOString()), T0), null);
  assert.ok(await freshMainIndex(at(later(-31).toISOString()), T0, 60 * 60_000), "maxAgeMs");
});

test("main_sync bodies are validated", () => {
  const ok = { commit: C1, base: null, reset: true, added: [e("proofs/a.lean", "a", 3, "2026-11-01T00:00:00Z")], removed: [] };
  const p = parseMainSync(ok);
  assert.deepEqual(p, { commit: C1, base: null, reset: true, more: false, added: [e("proofs/a.lean", "a", 3, "2026-11-01T00:00:00.000Z")], removed: [] });
  const bad = (o) => assert.equal(parseMainSync({ ...ok, ...o }).error, "bad_request", JSON.stringify(o));
  bad({ commit: "abc" }); bad({ base: "x" }); bad({ base: C2 });   // (reset needs base null)
  bad({ added: [{ ...ok.added[0], path: "data/x.lean" }] }); bad({ added: [{ ...ok.added[0], path: "proofs/../x.lean" }] });
  bad({ added: [{ ...ok.added[0], blob: "x" }] }); bad({ added: [{ ...ok.added[0], normLen: -1 }] }); bad({ added: [{ ...ok.added[0], normLen: 1.5 }] });
  bad({ added: [{ ...ok.added[0], addedAt: "soon" }] }); bad({ removed: ["x"] }); bad({ added: "x" });
  bad({ added: Array.from({ length: MAIN_SYNC_MAX }, () => ok.added[0]), removed: ["proofs/a.lean"] });
  assert.equal(parseMainSync({ ...ok, added: [{ ...ok.added[0], normLen: null }] }).added[0].normLen, null);
  assert.equal(parseMainSync({ commit: C1, base: C2, added: [], removed: [] }).reset, false);
});

// --- the route ---------------------------------------------------------------------------------------------------------
const STUBS = {
  "@/lib/desk": `export const json = (b, status = 200) => new Response(JSON.stringify(b), { status }); export const guarded = (f) => f;`,
  "@/lib/ghoidc": `export const verifyWorkflowToken = async (t) => t === "good" ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/batch-pr.yml@refs/heads/main" }
    : t === "other" ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/check-proof.yml@refs/heads/main" } : null;`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitRestoreGuard = async () => ({});`,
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

test("POST /api/queue main_sync: the batch workflow's token only; GET shows the recorded commit", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  globalThis.__store = new D1SubmitStore(d1(db));
  const { GET, POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const body = { action: "main_sync", commit: C1, base: null, reset: true, added: [e("statements/a.lean", "a", null, "2026-11-01T00:00:00Z")], removed: [] };
  assert.equal((await post({ ...body, oidc: "bad" }))[0], 401);
  assert.equal((await post({ ...body, oidc: "other" }))[0], 401);
  assert.equal(await globalThis.__store.mainIndex(), null);
  assert.equal((await post({ ...body, oidc: "good", commit: "zz" }))[0], 400);
  const [st, ans] = await post({ ...body, oidc: "good" });
  assert.equal(st, 200);
  assert.equal(ans.result, "ok"); assert.equal(ans.ok, true);
  assert.equal(ans.state.commit, C1); assert.equal(ans.state.pending, null);
  const [, mis] = await post({ ...body, oidc: "good", commit: C3, base: C2, reset: false });
  assert.deepEqual([mis.ok, mis.result, mis.state.commit], [false, "base_mismatch", C1]);
  const g = await (await GET(new Request("https://x.y/api/queue"))).json();
  assert.equal(g.main.commit, C1);
  assert.equal((await post({ action: "nope", oidc: "good" }))[1].hint.includes("main_sync"), true);
  // mainSyncAction alone
  const r = await mainSyncAction(globalThis.__store, { commit: C2, base: C1, added: [], removed: ["statements/a.lean"] }, later(1));
  assert.deepEqual([r.status, r.body.result, r.body.state.commit], [200, "ok", C2]);
  assert.equal((await globalThis.__store.mainFiles(["statements/a.lean"])).size, 0);
});
