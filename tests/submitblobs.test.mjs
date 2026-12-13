// File bodies of site submissions in R2 by SHA-256 (lib/submitblobs.ts, lib/submitstore.ts): the mode switch (d1, dual,
// r2), reads with fallback (D1 then R2, R2 then D1), hash checks on read, the D1 size cap counting metadata only in r2
// mode, configurable intake caps (lib/submitcore.ts intakeLimits) and the one-off backfill (scripts/backfill_sub_blobs.mjs),
// against an R2 stub and, for the store, node:sqlite. No network, no ssh-keygen.
// Run: node --experimental-strip-types --no-warnings --test tests/submitblobs.test.mjs   (Node 22.13+)
import test from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { BlobBodies, BlobUnavailableError, EMPTY_SHA256, blobKey, parseBlobMode, inD1 } from "../lib/submitblobs.ts";
import { D1SubmitStore, RESERVE_META_BYTES } from "../lib/submitstore.ts";
import { INTAKE_DEFAULTS, LIMITS, intakeLimits } from "../lib/submitcore.ts";
import { backfill, blobKey as scriptKey, EMPTY_SHA256 as scriptEmpty } from "../scripts/backfill_sub_blobs.mjs";

const sha = (s) => createHash("sha256").update(Buffer.from(s, "utf8")).digest("hex");

/** An R2 bucket in memory: counts reads and writes; put checks opts.sha256 as R2 does; `failPut` makes writes throw. */
class R2Stub {
  objects = new Map(); gets = 0; puts = 0; failPut = false;
  async get(key) { this.gets++; return this.objects.has(key) ? { text: async () => this.objects.get(key) } : null; }
  async put(key, value, opts = {}) {
    if (this.failPut) throw new Error("r2 down");
    if (opts.sha256 && sha(value) !== opts.sha256) throw new Error("r2: sha256 mismatch");
    this.puts++; this.objects.set(key, value);
  }
}
const quiet = () => {};

test("the switch: d1 by default, dual and r2 only when asked and bound", () => {
  for (const [v, m] of [[undefined, "d1"], ["", "d1"], ["d1", "d1"], [" DUAL ", "dual"], ["r2", "r2"], ["R2", "r2"], ["on", "d1"], ["1", "d1"]]) assert.equal(parseBlobMode(v), m, String(v));
  assert.equal(new BlobBodies(null, "r2").mode, "d1", "no binding: d1 whatever the switch says");
  assert.equal(new BlobBodies(new R2Stub(), "r2").mode, "r2");
  assert.equal(new BlobBodies(new R2Stub(), "r2").bodiesInD1, false);
  assert.equal(new BlobBodies(new R2Stub(), "dual").bodiesInD1, true);
  assert.equal(blobKey("ab" + "0".repeat(62)), `sub/blobs/ab/ab${"0".repeat(62)}`);
  assert.equal(scriptKey("cd" + "1".repeat(62)), blobKey("cd" + "1".repeat(62)), "the backfill writes where the Worker reads");
  assert.equal(scriptEmpty, EMPTY_SHA256);
  assert.equal(EMPTY_SHA256, sha(""));
  assert.equal(inD1({ sha256: sha("x"), content: "" }), false);
  assert.equal(inD1({ sha256: EMPTY_SHA256, content: "" }), true, "an empty file is its own body");
});

test("reads: dual reads D1 first, then R2; r2 reads R2 first, then D1; R2 bodies are checked against their hash", async () => {
  const r2 = new R2Stub();
  const a = "theorem a : True := trivial\n", b = "theorem b : True := trivial\n", c = "theorem c : True := trivial\n";
  r2.objects.set(blobKey(sha(b)), b);
  r2.objects.set(blobKey(sha(c)), "tampered");
  // dual: a D1 body is used as is (no R2 read); an emptied row is read from R2
  const dual = new BlobBodies(r2, "dual", quiet);
  const rows = await dual.resolve([{ sha256: sha(a), content: a }, { sha256: sha(b), content: "" }]);
  assert.deepEqual(rows.map((x) => x.content), [a, b]);
  assert.equal(r2.gets, 1);
  // d1 mode with the binding: rows whose body went to R2 (a rollback from r2) still read
  assert.equal((await new BlobBodies(r2, "d1", quiet).resolve([{ sha256: sha(b), content: "" }]))[0].content, b);
  // r2: R2 first; missing there: the D1 copy (an old row)
  r2.gets = 0;
  const r = new BlobBodies(r2, "r2", quiet);
  assert.deepEqual((await r.resolve([{ sha256: sha(b), content: b }, { sha256: sha(a), content: a }])).map((x) => x.content), [b, a]);
  assert.equal(r2.gets, 2);
  // a mismatching R2 object is never served: the D1 copy if any...
  assert.equal((await r.resolve([{ sha256: sha(c), content: c }]))[0].content, c);
  // ...else the body is unavailable (throw), or left null (skip)
  await assert.rejects(r.resolve([{ sha256: sha(c), content: "" }]), (e) => e instanceof BlobUnavailableError && e.why === "mismatch");
  await assert.rejects(r.resolve([{ sha256: sha("gone"), content: "" }]), (e) => e instanceof BlobUnavailableError && e.why === "missing");
  await assert.rejects(dual.resolve([{ sha256: sha(c), content: "" }]), BlobUnavailableError);
  assert.equal((await r.resolve([{ sha256: sha(c), content: "" }], "skip"))[0].content, null);
  // rows of one hash share one read; an empty file needs none
  r2.gets = 0;
  await r.resolve([{ sha256: sha(b), content: "" }, { sha256: sha(b), content: "" }, { sha256: sha(b), content: "" }]);
  assert.equal(r2.gets, 1);
  assert.equal((await dual.resolve([{ sha256: EMPTY_SHA256, content: "" }]))[0].content, "");
});

test("writes: r2 writes R2 only (a failure refuses), dual writes both (a failure is logged), d1 writes D1 only", async () => {
  const r2 = new R2Stub(), logs = [];
  const blobs = [{ sha256: sha("p"), content: "p" }, { sha256: sha("p"), content: "p" }];
  await new BlobBodies(r2, "d1", quiet).put(blobs);
  assert.equal(r2.puts, 0);
  await new BlobBodies(r2, "dual", quiet).put(blobs);
  assert.equal(r2.puts, 1, "one write per hash");
  assert.equal(new BlobBodies(r2, "dual").d1Content({ content: "p" }), "p");
  assert.equal(new BlobBodies(r2, "r2").d1Content({ content: "p" }), "");
  r2.failPut = true;
  await new BlobBodies(r2, "dual", (m) => logs.push(m)).put(blobs);
  assert.equal(logs.length, 1);
  await assert.rejects(new BlobBodies(r2, "r2", quiet).put(blobs), /r2 down/);
});

test("intake caps: configurable, LIMITS by default", () => {
  assert.deepEqual(intakeLimits({}), INTAKE_DEFAULTS);
  assert.equal(INTAKE_DEFAULTS.siteBytesPerDay, LIMITS.siteBytesPerDay);
  assert.equal(INTAKE_DEFAULTS.dbMaxBytes, LIMITS.dbMaxBytes);
  const l = intakeLimits({ SUBMIT_SITE_BYTES_PER_DAY: "20000000000", SUBMIT_BYTES_PER_DAY: " 500000000 ", SUBMIT_FILES_PER_DAY: "x", SUBMIT_SUBMISSIONS_PER_HOUR: "-3", SUBMIT_DB_MAX_BYTES: "1.5" });
  assert.deepEqual(l, { ...INTAKE_DEFAULTS, siteBytesPerDay: 20_000_000_000, bytesPerDay: 500_000_000 });
});

// --- the store, on SQLite --------------------------------------------------------------------------------------------
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
const dbSize = (db) => Number(db.prepare("PRAGMA page_count").get().page_count) * Number(db.prepare("PRAGMA page_size").get().page_size);
function d1(db) {   // (as tests/submit.test.mjs)
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: dbSize(db) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: withMeta({}).meta } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const FAR = "2999-01-01T00:00:00.000Z";
const limits = (now, over = {}) => ({
  sinceHour: new Date(now.getTime() - 3600_000).toISOString(), sinceDay: new Date(now.getTime() - 86_400_000).toISOString(),
  perHour: LIMITS.submissionsPerHour, bytesPerDay: LIMITS.bytesPerDay, siteBytesPerDay: LIMITS.siteBytesPerDay,
  staleBefore: new Date(now.getTime() - 5 * 60_000).toISOString(), dbMaxBytes: LIMITS.dbMaxBytes, ...over,
});
let nsub = 0;
/** One live submission of `files` (path -> content), committed straight through reserve + commit. */
async function send(s, files, now = new Date(), handle = "alice") {
  const id = String(++nsub).padStart(24, "0"), hold = { key: id, token: "t".repeat(32) };
  const blobs = Object.values(files).map((c) => ({ sha256: sha(c), gitBlob: "0".repeat(40), size: Buffer.byteLength(c), content: c }));
  assert.equal(await s.reserve(handle, hold, 1000, now, limits(now)), "ok");
  let prev = await s.head();
  const receivedAt = now.toISOString();
  const receipts = Object.entries(files).map(([path, c]) => {
    const r = { seq: prev.seq + 1, receivedAt, handle, path, gitBlob: "0".repeat(40), sha256: sha(c), submission: id, sigDigest: "d", prevHash: prev.hash, entryHash: sha(`${prev.hash}${path}${c}`) };
    prev = { seq: r.seq, hash: r.entryHash };
    return r;
  });
  const sub = { id, handle, receivedAt, agent: "a", model: "m", manifest: "", signature: "", keyType: "ssh-ed25519", files: receipts.length, accepted: receipts.length, state: "live", rejected: [] };
  const out = await s.commit(sub, id, receipts, { sinceHour: limits(now).sinceHour, sinceDay: limits(now).sinceDay, perHour: 60, perDay: 5000 }, blobs, hold);
  return { out, receipts };
}
const count = (db, sql, ...a) => Number(db.prepare(sql).get(...a).n);

test("the store, r2 mode: bodies to R2 only, D1 keeps metadata; claims and credits read R2, old rows D1", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date();
  // before the switch: a body in D1 only
  const old = new D1SubmitStore(d1(db));
  const pOld = "theorem old : True := trivial\n";
  assert.equal((await send(old, { "proofs/old.lean": pOld }, t0)).out, "ok");
  assert.equal(db.prepare("SELECT content FROM sub_blobs WHERE sha256 = ?").get(sha(pOld)).content, pOld);
  // the switch on: r2
  const r2 = new R2Stub();
  const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
  const pNew = "theorem new : True := trivial\n", sNew = "theorem new_stmt : Prop := True\n";
  const { out, receipts } = await send(s, { "proofs/new.lean": pNew, "statements/new.lean": sNew }, t0);
  assert.equal(out, "ok");
  assert.deepEqual({ ...db.prepare("SELECT content, size FROM sub_blobs WHERE sha256 = ?").get(sha(pNew)) }, { content: "", size: Buffer.byteLength(pNew) }, "D1: metadata only");
  assert.equal(r2.objects.get(blobKey(sha(pNew))), pNew);
  assert.equal(r2.objects.has(blobKey(sha(pOld))), false);
  // a claim gets every body: the new from R2, the old from D1
  const got = await s.claim(10, 8e6, "claimr2aaaa", 3600, t0, FAR);
  assert.deepEqual(Object.fromEntries(got.map((f) => [f.path, f.content])), { "proofs/old.lean": pOld, "proofs/new.lean": pNew, "statements/new.lean": sNew });
  // the credit's read too
  assert.equal((await s.receiptForCredit(receipts[0].seq)).content, pNew);
  // the retried claim, after the R2 object went bad: never served, the claim answers an error (503 at the route)
  r2.objects.set(blobKey(sha(pNew)), "tampered");
  await assert.rejects(s.claim(10, 8e6, "claimr2aaaa", 3600, t0, FAR), BlobUnavailableError);
  await assert.rejects(s.receiptForCredit(receipts[0].seq), BlobUnavailableError);
  r2.objects.delete(blobKey(sha(pNew)));
  await assert.rejects(s.claim(10, 8e6, "claimr2aaaa", 3600, t0, FAR), (e) => e instanceof BlobUnavailableError && e.why === "missing");
  // R2 back: served again
  r2.objects.set(blobKey(sha(pNew)), pNew);
  assert.equal((await s.claim(10, 8e6, "claimr2aaaa", 3600, t0, FAR)).length, 3);
  // a store without the binding (rolled back to no R2) cannot serve R2-only rows: same error path, nothing wrong served
  const unbound = new D1SubmitStore(d1(db), { bodies: new BlobBodies(null, "r2", quiet) });
  await assert.rejects(unbound.receiptForCredit(receipts[0].seq), BlobUnavailableError);
  // an R2 write that fails refuses the submission: nothing in D1
  r2.failPut = true;
  const before = count(db, "SELECT COUNT(*) AS n FROM sub_receipts");
  assert.equal((await send(s, { "proofs/lost.lean": "theorem lost : True := trivial\n" }, t0)).out, "lost");
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_receipts"), before);
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs WHERE sha256 = ?", sha("theorem lost : True := trivial\n")), 0);
});

test("the store, dual mode: bodies in both; D1 read first; a failed R2 write still receipts", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date(), r2 = new R2Stub();
  const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "dual", quiet) });
  const p = "theorem d : True := trivial\n";
  assert.equal((await send(s, { "proofs/d.lean": p }, t0)).out, "ok");
  assert.equal(db.prepare("SELECT content FROM sub_blobs WHERE sha256 = ?").get(sha(p)).content, p);
  assert.equal(r2.objects.get(blobKey(sha(p))), p);
  r2.gets = 0;
  assert.equal((await s.claim(10, 8e6, "claimdualaa", 3600, t0, FAR))[0].content, p);
  assert.equal(r2.gets, 0, "dual: D1 first");
  r2.failPut = true;
  assert.equal((await send(s, { "proofs/e.lean": "theorem e : True := trivial\n" }, t0)).out, "ok");
});

test("the store: the database cap counts bodies in d1 and dual, metadata only in r2", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  for (const [mode, want] of [["d1", "db_full"], ["dual", "db_full"], ["r2", "ok"]]) {
    const db = new sqlite.DatabaseSync(":memory:");
    const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(new R2Stub(), mode, quiet) });
    await s.init();
    const now = new Date(), cap = dbSize(db) + RESERVE_META_BYTES + 200_000;
    // 5 MB of files: past the cap if counted, under it as metadata
    assert.equal(await s.reserve("bob", { key: `k${mode}`, token: "x".repeat(32) }, 5_000_000, now, limits(now, { dbMaxBytes: cap })), want, mode);
  }
});

test("the backfill: dry run by default, idempotent, hash-checked, and the D1 copy emptied only once R2 holds it", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date();
  const s = new D1SubmitStore(d1(db));
  const files = Object.fromEntries(Array.from({ length: 7 }, (_, i) => [`proofs/b${i}.lean`, `theorem b${i} : True := trivial -- ${"x".repeat(i * 100)}\n`]));
  files["proofs/empty.lean"] = "";
  assert.equal((await send(s, files, t0)).out, "ok");
  // a corrupt D1 row (never copied)
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 3, 'bad')").run("f".repeat(64), "0".repeat(40));
  const q = { query: async (sql, params) => (/^\s*SELECT/i.test(sql) ? db.prepare(sql).all(...params) : (db.prepare(sql).run(...params), [])) };
  const r2 = new R2Stub();
  // (the script's bucket: get -> text or null, put(key, body, sha256); the same objects as the Worker's)
  const bucket = { get: async (k) => (await r2.get(k))?.text() ?? null, put: (k, v, h) => r2.put(k, v, { sha256: h }) };
  const dry = await backfill(q, bucket, { batch: 3, batchBytes: 300 });
  assert.deepEqual([dry.scanned, dry.copied, dry.present, dry.mismatched, dry.cleared, r2.puts], [9, 8, 0, 1, 0, 0], "a dry run writes nothing");
  const run = await backfill(q, bucket, { apply: true, batch: 3, batchBytes: 300 });
  assert.deepEqual([run.copied, run.present, run.mismatched, r2.objects.size], [8, 0, 1, 8]);
  const again = await backfill(q, bucket, { apply: true, batch: 3 });
  assert.deepEqual([again.copied, again.present, r2.puts], [0, 8, 8], "a second run copies nothing");
  // resume after a hash; a limit
  const sorted = Object.values(files).map(sha).sort();
  assert.equal((await backfill(q, bucket, { after: sorted[4] })).scanned, 3 + 1);
  assert.equal((await backfill(q, bucket, { limit: 2 })).scanned, 2);
  // a bad R2 object is replaced
  r2.objects.set(blobKey(sorted[0]), "tampered");
  assert.equal((await backfill(q, bucket, { apply: true })).copied, 1);
  // --clear-d1: D1 keeps metadata only; the r2-mode store reads them back from R2 (the empty file keeps its '')
  const cl = await backfill(q, bucket, { apply: true, clear: true });
  assert.equal(cl.cleared, 7);
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs WHERE content <> ''"), 1, "only the corrupt row keeps its content");
  const after = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
  const got = await after.claim(20, 8e6, "claimbackfl", 3600, t0, FAR);
  assert.deepEqual(Object.fromEntries(got.map((f) => [f.path, f.content])), files);
  // and nothing left to do: rows emptied are not visited again
  assert.equal((await backfill(q, bucket, { apply: true, clear: true })).scanned, 2, "the empty file and the corrupt row only");
});
