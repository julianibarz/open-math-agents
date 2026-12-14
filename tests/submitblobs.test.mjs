// File bodies of site submissions in R2 by SHA-256 (lib/submitblobs.ts, lib/submitstore.ts): the mode switch (d1, dual,
// r2), reads with fallback (D1 then R2, R2 then D1), hash checks on read, the D1 size cap counting metadata only in r2
// mode, configurable intake caps (lib/submitcore.ts intakeLimits) and the one-off backfill (scripts/backfill_sub_blobs.mjs),
// against an R2 stub and, for the store, node:sqlite. No network, no ssh-keygen.
// Run: node --experimental-strip-types --no-warnings --test tests/submitblobs.test.mjs   (Node 22.13+)
import test from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { BlobBodies, BlobUnavailableError, EMPTY_SHA256, R2_PUTS_MAX, blobKey, parseBlobMode, inD1 } from "../lib/submitblobs.ts";
import { D1SubmitStore, RESERVE_META_BYTES } from "../lib/submitstore.ts";
import * as storeMod from "../lib/submitstore.ts";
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
  // the retried claim, after the R2 object went bad: never served; its submission is given back to the queue (not left
  // claimed to lapse), the rest served
  r2.objects.set(blobKey(sha(pNew)), "tampered");
  assert.deepEqual((await s.claim(10, 8e6, "claimr2aaaa", 3600, t0, FAR)).map((f) => f.path), ["proofs/old.lean"]);
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'queued' AND claim IS NULL"), 2);
  await assert.rejects(s.receiptForCredit(receipts[0].seq), BlobUnavailableError);
  r2.objects.delete(blobKey(sha(pNew)));
  const t1 = new Date(t0.getTime() + 3600_000);   // (past the wait a submission found unreadable is put aside for)
  assert.equal((await s.claim(10, 8e6, "claimr2bbbb", 3600, t1, FAR)).length, 0, "missing: not claimed");
  // R2 back: claimed and served again (once the wait is over)
  r2.objects.set(blobKey(sha(pNew)), pNew);
  // (and the old one again: claimr2aaaa's lease has run out by then)
  assert.deepEqual((await s.claim(10, 8e6, "claimr2cccc", 3600, new Date(t1.getTime() + 3600_000), FAR)).map((f) => f.path).sort(),
    ["proofs/new.lean", "proofs/old.lean", "statements/new.lean"]);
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

// --- round 1 review: one regression test per blocker (each fails on e039180) -----------------------------------------
const LONG = 7 * 86_400;   // (leases that never run out within a test: a lapse here would be the claim's doing)
const lapsesOf = (db, seqs) => count(db, `SELECT COUNT(*) AS n FROM sub_lapses WHERE seq IN (${seqs.join(",")})`);

test("blocker 1: a claim reads bodies before claiming; an unreadable body skips its submission only, no lapse, its place kept", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date(), r2 = new R2Stub();
  const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
  const pA = "theorem pa : True := trivial\n", sA = "theorem sa : Prop := True\n", pB = "theorem pb : True := trivial\n", pC = "theorem pc : True := by trivial\n";
  const A = await send(s, { "proofs/p.lean": pA, "statements/p.lean": sA }, t0, "alice");
  const B = await send(s, { "proofs/q.lean": pB }, t0, "bob");
  const C = await send(s, { "proofs/p.lean": pC }, t0, "bob");   // (a later receipt of A's path: it waits behind A)
  assert.deepEqual([A.out, B.out, C.out], ["ok", "ok", "ok"]);
  r2.objects.delete(blobKey(sha(pA)));   // A's proof body gone from R2
  const aSeqs = A.receipts.map((r) => r.seq);
  // six claims over 15 hours of the object missing: never an error, B served, A never claimed, C still behind A
  for (let i = 0; i < 6; i++) {
    const at = new Date(t0.getTime() + i * 3 * 3600_000);
    const got = await s.claim(10, 8e6, `claimmiss${i}`, LONG, at, FAR);
    assert.deepEqual(got.map((f) => f.path), i === 0 ? ["proofs/q.lean"] : [], `claim ${i}`);
    const rows = db.prepare(`SELECT state, claim, attempts FROM sub_queue WHERE seq IN (${aSeqs.join(",")})`).all().map((x) => ({ ...x }));
    assert.deepEqual(rows, aSeqs.map(() => ({ state: "queued", claim: null, attempts: 0 })), "A: queued, never claimed, no attempt");
    assert.equal(lapsesOf(db, aSeqs), 0, "no lapse counted against A");
    assert.equal(count(db, `SELECT COUNT(*) AS n FROM sub_keeps WHERE seq IN (${aSeqs.join(",")})`), 0, "no keep (no lost priority)");
  }
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(C.receipts[0].seq).state, "queued");
  // the object back: A is claimed whole, with its bodies, before C (filing order kept)
  r2.objects.set(blobKey(sha(pA)), pA);
  const got = await s.claim(10, 8e6, "claimback1", LONG, new Date(t0.getTime() + 20 * 3600_000), FAR);
  assert.deepEqual(Object.fromEntries(got.map((f) => [f.path, f.content])), { "proofs/p.lean": pA, "statements/p.lean": sA });
  // a retried claim whose body went missing since: its submission given back, not answered 503 and left to lapse
  r2.objects.delete(blobKey(sha(sA)));
  assert.deepEqual(await s.claim(10, 8e6, "claimback1", LONG, new Date(t0.getTime() + 21 * 3600_000), FAR), []);
  assert.deepEqual(db.prepare(`SELECT state, claim, attempts FROM sub_queue WHERE seq IN (${aSeqs.join(",")})`).all().map((x) => ({ ...x })),
    aSeqs.map(() => ({ state: "queued", claim: null, attempts: 0 })));
  // (its claim history kept: the earlier answer may have been delivered: round 2, below)
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_claim_files WHERE claim = 'claimback1'"), aSeqs.length);
  assert.equal(lapsesOf(db, aSeqs), 0);
});

test("blocker 2: a body is never stored empty: a switch back to d1 (bound or not) or dual fills a row whose body was in R2 only", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  for (const back of ["d1-unbound", "d1", "dual"]) {
    const db = new sqlite.DatabaseSync(":memory:");
    const t0 = new Date(), r2 = new R2Stub();
    const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
    const p = `theorem e_${back.replace("-", "_")} : True := trivial\n`;
    assert.equal((await send(s, { "proofs/e.lean": p }, t0, "alice")).out, "ok");
    assert.equal(db.prepare("SELECT content FROM sub_blobs WHERE sha256 = ?").get(sha(p)).content, "");
    // the switch back; the same bytes sent again (another path, another author)
    const bodies = back === "d1-unbound" ? undefined : new BlobBodies(r2, back === "dual" ? "dual" : "d1", quiet);
    const s2 = new D1SubmitStore(d1(db), { bodies });
    assert.equal((await send(s2, { "proofs/e2.lean": p }, t0, "bob")).out, "ok");
    assert.equal(db.prepare("SELECT content FROM sub_blobs WHERE sha256 = ?").get(sha(p)).content, p, back);
    // a row with a body keeps it whatever is sent (an r2 store sends '')
    assert.equal((await send(s, { "proofs/e3.lean": p }, t0, "carol")).out, "ok");
    assert.equal(db.prepare("SELECT content FROM sub_blobs WHERE sha256 = ?").get(sha(p)).content, p);
    // so even a store with no binding serves every receipt of it
    const got = await new D1SubmitStore(d1(db)).claim(10, 8e6, `claimempty${back.length}`, LONG, t0, FAR);
    assert.ok(got.length >= 2 && got.every((f) => f.content === p), back);
  }
});

test("blocker 3: the database cap counts what each request in flight writes to D1, whatever mode its Worker runs in", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const now = new Date();
  // (a) cut-over: a d1-mode Worker holds 5 MB of bodies in flight; an r2-mode Worker near the cap must count them
  {
    const db = new sqlite.DatabaseSync(":memory:");
    const r2 = new R2Stub();
    const old = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "d1", quiet) });
    const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
    await s.init();
    assert.equal(await old.reserve("alice", { key: "kd1", token: "a".repeat(32) }, 5_000_000, now, limits(now)), "ok");
    const cap = dbSize(db) + 2 * RESERVE_META_BYTES + 200_000;
    assert.equal(await s.reserve("bob", { key: "kr2", token: "b".repeat(32) }, 5_000_000, now, limits(now, { dbMaxBytes: cap })), "db_full");
    // once the d1 request is done (given back), the r2 one fits: metadata only
    await old.unreserve({ key: "kd1", token: "a".repeat(32) });
    assert.equal(await s.reserve("bob", { key: "kr2", token: "b".repeat(32) }, 5_000_000, now, limits(now, { dbMaxBytes: cap })), "ok");
    // and another r2 request beside it still fits (each r2 reservation counts its metadata only)
    assert.equal(await s.reserve("carol", { key: "kr3", token: "c".repeat(32) }, 5_000_000, now, limits(now, { dbMaxBytes: cap })), "ok");
  }
  // (b) a reservation by a Worker from before this change (no d1_bytes): all its bytes count
  {
    const db = new sqlite.DatabaseSync(":memory:");
    const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(new R2Stub(), "r2", quiet) });
    await s.init();
    db.prepare("INSERT INTO sub_reserve (key, token, handle, at, bytes, state) VALUES ('legacy', ?, 'dave', ?, 5000000, 'held')").run("d".repeat(32), now.toISOString());
    const cap = dbSize(db) + 2 * RESERVE_META_BYTES + 200_000;
    assert.equal(await s.reserve("bob", { key: "kr4", token: "e".repeat(32) }, 5_000_000, now, limits(now, { dbMaxBytes: cap })), "db_full");
  }
});

test("blocker 4: R2 writes once per body, never again in the commit's retries, and at most R2_PUTS_MAX a request", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date(), r2 = new R2Stub();
  const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
  assert.equal((await send(s, { "proofs/first.lean": "theorem first : True := trivial\n" }, t0)).out, "ok");
  const puts0 = r2.puts;
  // a submission of 3 files whose first commit loses the chain (its receipt number taken), then commits
  const files = { "proofs/r1.lean": "theorem r1 : True := trivial\n", "proofs/r2.lean": "theorem r2 : True := trivial\n", "proofs/r3.lean": "theorem r3 : True := trivial\n" };
  const id = "r".repeat(24), hold = { key: id, token: "t".repeat(32) };
  const blobs = Object.values(files).map((c) => ({ sha256: sha(c), gitBlob: "0".repeat(40), size: Buffer.byteLength(c), content: c }));
  assert.equal(await s.reserve("alice", hold, 1000, t0, limits(t0)), "ok");
  const mk = (head) => {
    let prev = head;
    return Object.entries(files).map(([path, c]) => {
      const r = { seq: prev.seq + 1, receivedAt: t0.toISOString(), handle: "alice", path, gitBlob: "0".repeat(40), sha256: sha(c), submission: id, sigDigest: "d", prevHash: prev.hash, entryHash: sha(`${prev.hash}${path}${c}`) };
      prev = { seq: r.seq, hash: r.entryHash };
      return r;
    });
  };
  const sub = { id, handle: "alice", receivedAt: t0.toISOString(), agent: "a", model: "m", manifest: "", signature: "", keyType: "ssh-ed25519", files: 3, accepted: 3, state: "live", rejected: [] };
  const cl = { sinceHour: limits(t0).sinceHour, sinceDay: limits(t0).sinceDay, perHour: 60, perDay: 5000 };
  assert.equal(await s.putBodies(blobs), true);   // (lib/submitcore.ts receipt: once, before the attempts)
  assert.equal(r2.puts - puts0, 3);
  assert.equal(await s.commit(sub, id, mk({ seq: 0, hash: "0".repeat(64) }), cl, blobs, hold), "conflict");
  assert.equal(await s.commit(sub, id, mk(await s.head()), cl, blobs, hold), "ok");
  assert.equal(r2.puts - puts0, 3, "no write repeated by the commit's attempts");
  // a store used without putBodies (commit alone) still writes each body once across its retries
  const r2b = new R2Stub(), sb = new D1SubmitStore(d1(new sqlite.DatabaseSync(":memory:")), { bodies: new BlobBodies(r2b, "r2", quiet) });
  assert.equal(await sb.reserve("alice", hold, 1000, t0, limits(t0)), "ok");
  const head0 = { seq: 0, hash: "0".repeat(64) };
  const dup = mk(head0);
  assert.equal(await sb.commit(sub, id, [...dup, dup[0]], cl, blobs, hold), "conflict");   // (a duplicate seq: the batch fails)
  assert.equal(await sb.commit(sub, id, mk(head0), cl, blobs, hold), "ok");
  assert.equal(r2b.puts, 3);
  // the cap: more distinct bodies than R2_PUTS_MAX in one request are refused before any write
  const many = Array.from({ length: R2_PUTS_MAX + 1 }, (_, i) => ({ sha256: sha(`m${i}`), content: `m${i}` }));
  const r2c = new R2Stub();
  await assert.rejects(new BlobBodies(r2c, "r2", quiet).put(many), /R2_PUTS_MAX/);
  assert.equal(r2c.puts, 0);
  await new BlobBodies(r2c, "r2", quiet).put(many.slice(0, R2_PUTS_MAX));
  assert.equal(r2c.puts, R2_PUTS_MAX);
});

test("blocker 5: the first failed R2 write stops the other writers (pool)", async () => {
  for (const mode of ["r2", "dual"]) {
    let calls = 0;
    const blobs = Array.from({ length: 100 }, (_, i) => ({ sha256: sha(`w${i}`), content: `w${i}` }));
    const bucket = {
      get: async () => null,
      put: async (key) => {
        calls++;
        if (key === blobKey(blobs[0].sha256)) throw new Error("r2 down");
        await new Promise((res) => setTimeout(res, 5));
      },
    };
    const b = new BlobBodies(bucket, mode, quiet);
    if (mode === "r2") await assert.rejects(b.put(blobs), /r2 down/);
    else await b.put(blobs);
    await new Promise((res) => setTimeout(res, 300));   // (writers left running would have started the rest by now)
    assert.ok(calls <= 8, `${mode}: ${calls} writes started after the first failure (8 workers at most)`);
  }
});

// --- round 2 review: one regression test per blocker (each fails on d59652a) -----------------------------------------

test("round 2, P1: a submission given back because a body went unreadable keeps the history of the claim that was delivered", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date(), r2 = new R2Stub();
  const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
  const p = "theorem h1 : True := trivial\n", st = "theorem h1s : Prop := True\n";
  const A = await send(s, { "proofs/h.lean": p, "statements/h.lean": st }, t0, "alice");
  const seqs = A.receipts.map((r) => r.seq);
  // the claim's answer is delivered (its job has the files and may land them) ...
  const got = await s.claim(10, 8e6, "claimdeliv", LONG, new Date(t0.getTime() + 60_000), FAR);
  assert.deepEqual(got.map((f) => f.path).sort(), ["proofs/h.lean", "statements/h.lean"]);
  // ... then the same claim is retried (the answer looked lost) while R2 cannot serve a body: given back ...
  r2.objects.delete(blobKey(sha(p)));
  assert.deepEqual(await s.claim(10, 8e6, "claimdeliv", LONG, new Date(t0.getTime() + 120_000), FAR), []);
  assert.deepEqual(db.prepare(`SELECT state FROM sub_queue WHERE seq IN (${seqs.join(",")})`).all().map((x) => x.state), ["queued", "queued"]);
  // ... with the history of the delivered claim kept, so its landing is still recognised and credited
  assert.deepEqual(db.prepare(`SELECT seq FROM sub_claim_files WHERE claim = 'claimdeliv' ORDER BY seq`).all().map((x) => Number(x.seq)), seqs);
  // the next claim (R2 back, past the wait) names both claims for each file (tools/site_batch.sh "landed earlier")
  r2.objects.set(blobKey(sha(p)), p);
  const again = await s.claim(10, 8e6, "claimnext", LONG, new Date(t0.getTime() + 2 * 3600_000), FAR);
  assert.deepEqual(again.map((f) => f.claims), [["claimdeliv", "claimnext"], ["claimdeliv", "claimnext"]]);
});

test("round 2, P2: unreadable submissions never fill a claim's window: a healthy one behind 200 of them is served", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date(), r2 = new R2Stub();
  const s = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
  const bad = [];
  for (let i = 0; i < 200; i++) {
    const c = `theorem u${i} : True := trivial\n`;
    const x = await send(s, { [`proofs/u${i}.lean`]: c }, t0, `h${i}`);
    assert.equal(x.out, "ok");
    r2.objects.delete(blobKey(sha(c)));
    bad.push(x.receipts[0].seq);
  }
  const good = "theorem ok1 : True := trivial\n";
  assert.equal((await send(s, { "proofs/ok1.lean": good }, t0, "zed")).out, "ok");
  const at = new Date(t0.getTime() + 60_000);
  const got = await s.claim(10, 8e6, "claimstarve", LONG, at, FAR);
  assert.deepEqual(got.map((f) => [f.path, f.content]), [["proofs/ok1.lean", good]]);
  // the unreadable ones: still queued, never claimed, no attempt, their place kept; put aside for a while only
  assert.equal(count(db, `SELECT COUNT(*) AS n FROM sub_queue WHERE seq IN (${bad.join(",")}) AND state = 'queued' AND claim IS NULL AND attempts = 0`), 200);
  assert.equal(lapsesOf(db, bad), 0);
  // a later claim, past the wait, with the objects back: they are served again, oldest first
  for (let i = 0; i < 200; i++) { const c = `theorem u${i} : True := trivial\n`; r2.objects.set(blobKey(sha(c)), c); }
  const later = await s.claim(10, 8e6, "claimlater", LONG, new Date(at.getTime() + 3600_000), FAR);
  assert.equal(later.length, 10);
  assert.deepEqual(later.map((f) => f.seq), bad.slice(0, 10));
});

// --- round 3 review: one regression test per blocker (each fails on f1ee987) -----------------------------------------

/** A Worker's subrequests in one request: every D1 call (a statement's first/all/run, a batch) and every R2 call counted
 * together; past the Workers limit (1000) the call throws, as the runtime does ("Too many subrequests"). */
const SUBREQUESTS = 1000;
function metered(db, r2) {
  // (counted from reset(), the start of the request measured: the setup's sends are not)
  const m = { n: 0, on: false, reset() { this.n = 0; this.on = true; } };
  const tick = () => { if (m.on && ++m.n > SUBREQUESTS) throw new Error("Too many subrequests"); };
  const inner = d1(db);
  const wrap = (s) => ({
    bind: (...a) => wrap(s.bind(...a)),
    first: async () => { tick(); return s.first(); },
    all: async () => { tick(); return s.all(); },
    run: async () => { tick(); return s.run(); },
    _run: () => s._run(),
  });
  const mdb = { prepare: (sql) => wrap(inner.prepare(sql)), batch: async (stmts) => { tick(); return inner.batch(stmts); } };
  if (r2) {
    const get = r2.get.bind(r2), put = r2.put.bind(r2);
    r2.get = async (k) => { tick(); return get(k); };
    r2.put = async (k, v, o) => { tick(); return put(k, v, o); };
  }
  return { m, mdb };
}
const budget = () => storeMod.CLAIM_CALLS ?? SUBREQUESTS;

test("round 3, P2: every binding call of a claim (D1 and R2) counts against one budget; a claim that reaches it answers what it took, and its retry the same", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date(), r2 = new R2Stub();
  const { m, mdb } = metered(db, r2);
  const s = new D1SubmitStore(mdb, { bodies: new BlobBodies(r2, "r2", quiet) });
  // 450 unreadable submissions interleaved with 200 healthy ones (one file each)
  const good = new Map();
  for (let i = 0; i < 650; i++) {
    const c = `theorem b${i} : True := trivial\n`;
    const x = await send(s, { [`proofs/b${i}.lean`]: c }, t0, `h${i % 40}`);
    assert.equal(x.out, "ok");
    if (i % 13 < 9) r2.objects.delete(blobKey(sha(c))); else good.set(x.receipts[0].seq, c);
  }
  assert.equal(good.size, 200);
  m.reset();
  const at = new Date(t0.getTime() + 60_000);
  const got = await s.claim(200, 8e6, "claimbudget1", LONG, at, FAR);   // (on f1ee987: throws past 1000 calls)
  assert.ok(m.n <= budget() && budget() < SUBREQUESTS, `calls ${m.n} within the claim's budget ${budget()}`);
  assert.ok(got.length > 0, "it answers what it took");
  for (const f of got) assert.equal(f.content, good.get(f.seq), "healthy ones only, with their bodies");
  // the same claim id again (its answer lost): the same files, not nothing
  m.reset();
  const again = await s.claim(200, 8e6, "claimbudget1", LONG, new Date(at.getTime() + 1000), FAR);
  assert.deepEqual(again.map((f) => [f.seq, f.content]), got.map((f) => [f.seq, f.content]));
  assert.ok(m.n <= budget());
  // the set-asides were written together: far fewer writes than unreadable submissions found
  // (and the next claims, each within the budget, serve every healthy one)
  let served = got.length;
  for (let i = 0; i < 6 && served < good.size; i++) {
    m.reset();
    const more = await s.claim(200, 8e6, `claimbudget${i + 2}`, LONG, new Date(at.getTime() + (i + 1) * 60_000), FAR);
    assert.ok(m.n <= budget(), `claim ${i + 2}: ${m.n} calls`);
    for (const f of more) assert.equal(f.content, good.get(f.seq));
    served += more.length;
  }
  assert.equal(served, good.size);
});

test("round 3, partial: no number of unreadable submissions starves a healthy one; set aside until a recheck reads them, not for a while", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date(), r2 = new R2Stub();
  const { m, mdb } = metered(db, r2);
  const s = new D1SubmitStore(mdb, { bodies: new BlobBodies(r2, "r2", quiet) });
  const bad = [];
  for (let i = 0; i < 1000; i++) {
    const c = `theorem z${i} : True := trivial\n`;
    assert.equal((await send(s, { [`proofs/z${i}.lean`]: c }, t0, `h${i % 50}`)).out, "ok");
    r2.objects.delete(blobKey(sha(c)));
    bad.push(c);
  }
  const ok1 = "theorem fine1 : True := trivial\n";
  assert.equal((await send(s, { "proofs/fine1.lean": ok1 }, t0, "zed")).out, "ok");
  // claims a minute apart: each within the budget, never a throw; the healthy one served within a few, and every
  // unreadable one found set aside (sub_blob_wait) within a few more
  const aside = () => count(db, "SELECT COUNT(*) AS n FROM sub_blob_wait");
  let served = null, k = 0;
  for (; k < 8 && !(served && aside() === 1000); k++) {
    m.reset();
    const got = await s.claim(10, 8e6, `claimmany${k}`, LONG, new Date(t0.getTime() + (k + 1) * 60_000), FAR);
    assert.ok(m.n <= budget(), `claim ${k}: ${m.n} calls`);
    if (got.length) { assert.equal(served, null); served = got; }
  }
  assert.ok(k <= 4, `${k} claims`);
  assert.deepEqual(served?.map((f) => [f.path, f.content]), [["proofs/fine1.lean", ok1]]);
  assert.equal(aside(), 1000);
  // an hour on (long past f1ee987's 15-minute exclusions), the bodies still missing: a new healthy submission is served
  // by the first claim, which reads at most the recheck's R2 reads and the new one's
  const ok2 = "theorem fine2 : True := trivial\n";
  const t1 = new Date(t0.getTime() + 3600_000);
  assert.equal((await send(s, { "proofs/fine2.lean": ok2 }, t1, "zed")).out, "ok");
  for (let i = 0; i < 3; i++) {
    m.reset(); r2.gets = 0;
    const got = await s.claim(10, 8e6, `claimhour${i}`, LONG, new Date(t1.getTime() + i * 3600_000 + 60_000), FAR);
    assert.deepEqual(got.map((f) => f.path), i === 0 ? ["proofs/fine2.lean"] : [], `hour ${i}`);
    assert.ok(r2.gets <= storeMod.BLOB_RECHECK_READS + 1, `hour ${i}: ${r2.gets} R2 reads`);
    assert.ok(m.n <= budget());
  }
  // every unreadable one still queued, never claimed, no attempt, no lapse
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'queued' AND claim IS NULL AND attempts = 0"), 1000);
  // the bodies back: the rechecks release them (oldest due first, BLOB_RECHECK_READS a claim), each claim within the
  // budget, until none is set aside
  for (const c of bad) r2.objects.set(blobKey(sha(c)), c);
  const byPath = new Map(bad.map((c, i) => [`proofs/z${i}.lean`, c]));
  let taken = 0;
  for (let i = 0; i < 12 && taken < 1000; i++) {
    m.reset();
    const back = await s.claim(200, 8e6, `claimback${i}`, LONG, new Date(t1.getTime() + 5 * 3600_000 + i * 60_000), FAR);
    assert.ok(m.n <= budget(), `back ${i}: ${m.n} calls`);
    for (const f of back) assert.equal(f.content, byPath.get(f.path));
    taken += back.length;
  }
  assert.equal(taken, 1000);
  assert.equal(aside(), 0);
});

test("round 3, switch-off: with SUBMIT_BLOB_MODE=d1 (or dual) and the bodies in D1, a bound claim makes exactly the calls of one without R2", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const run = async (bodies) => {
    const db = new sqlite.DatabaseSync(":memory:");
    const t0 = new Date("2026-12-01T00:00:00Z");
    const { m, mdb } = metered(db, null);
    const s = new D1SubmitStore(mdb, { bodies });
    for (let i = 0; i < 100; i++) assert.equal((await send(s, { [`proofs/d${i}.lean`]: `theorem d${i} : True := trivial\n` }, t0, `h${i % 7}`)).out, "ok");
    const out = [];
    for (let k = 0; k < 3; k++) {
      m.reset();
      const got = await s.claim(40, 8e6, `claimoff${k}`, LONG, new Date(t0.getTime() + (k + 1) * 60_000), FAR);
      out.push({ calls: m.n, files: got.map((f) => [f.path, f.content]) });
    }
    m.reset();
    await s.claim(40, 8e6, "claimoff0", LONG, new Date(t0.getTime() + 5 * 60_000), FAR);   // (a retry)
    out.push({ calls: m.n });
    return out;
  };
  const main = await run(undefined);   // D1_BODIES: the claim as on main
  for (const mode of ["d1", "dual"]) {
    const r2 = new R2Stub();
    const bound = await run(new BlobBodies(r2, mode, quiet));
    assert.deepEqual(bound, main, `${mode}: the same calls and files as without R2`);
    assert.equal(r2.gets, 0, `${mode}: no R2 read`);
  }
  assert.equal(main[0].files.length, 40);
});

// --- round 4 -----------------------------------------------------------------------------------------------------------
/** The commit of main this branch is compared with (pinned: a merge-base moves as main does, and the comparison with it). */
const MAIN_BASE = "9e198d679a8fbfcbccb2a0f48dac588a5a83b695";
/** main's store (lib/submitstore.ts at MAIN_BASE): only type imports, so it loads alone; null when git or that commit
 * is not there. */
async function mainStoreClass() {
  const repo = join(dirname(fileURLToPath(import.meta.url)), "..");
  const git = (...a) => execFileSync("git", ["-C", repo, ...a], { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], maxBuffer: 64e6 });
  let src;
  try { src = git("show", `${MAIN_BASE}:lib/submitstore.ts`); } catch { return null; }
  const dir = mkdtempSync(join(tmpdir(), "submitstore-main-"));
  // (loaded, then the directory removed: the module stays in memory)
  try {
    writeFileSync(join(dir, "package.json"), '{"type":"module"}');
    writeFileSync(join(dir, "submitstore.ts"), src);
    return (await import(pathToFileURL(join(dir, "submitstore.ts")).href)).D1SubmitStore;
  } finally { rmSync(dir, { recursive: true, force: true }); }
}
/** d1(db), recording every call (its kind, SQL and arguments; a batch's statements) while `rec.on`. */
function recording(db) {
  const rec = { on: false, log: [] };
  const inner = d1(db);
  const wrap = (s, sql, args) => ({
    sql, args,
    bind: (...a) => wrap(s.bind(...a), sql, a),
    first: async () => { if (rec.on) rec.log.push(["first", sql, args]); return s.first(); },
    all: async () => { if (rec.on) rec.log.push(["all", sql, args]); return s.all(); },
    run: async () => { if (rec.on) rec.log.push(["run", sql, args]); return s.run(); },
    _run: () => s._run(),
  });
  return { rec, rdb: { prepare: (sql) => wrap(inner.prepare(sql), sql, []), batch: async (stmts) => { if (rec.on) rec.log.push(["batch", stmts.map((x) => [x.sql, x.args])]); return inner.batch(stmts); } } };
}
/** Keeps that make the backstops reject `seqs` at `now`: "lone" (expireLone: KEEP_LONE_HOURS of failing alone) or "kept"
 * (expireKept: first kept KEEP_MAX_HOURS ago), both kept within the last hour. */
function dueKeeps(db, seqs, kind, now) {
  const h = (x) => new Date(now.getTime() - x * 3600_000).toISOString();
  const ins = db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, lone_since, lone_at, first_at) VALUES (?, 1, ?, ?, 1, ?, ?, ?)");
  for (const q of seqs) {
    if (kind === "lone") ins.run(q, h(1), h(1), h(storeMod.KEEP_LONE_HOURS + 30), h(1), h(1));
    else ins.run(q, h(storeMod.KEEP_MAX_HOURS + 100), h(1), null, null, h(storeMod.KEEP_MAX_HOURS + 100));
  }
}

test("round 4, partial: the backstops' calls are bounded with a binding (round 7: one batch each); behind a 1,000-call limit no claim throws", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const t0 = new Date("2026-12-01T00:00:00Z"), r2 = new R2Stub();
  const { m, mdb } = metered(db, r2);
  const s = new D1SubmitStore(mdb, { bodies: new BlobBodies(r2, "r2", quiet) });
  const seqs = [];
  for (let i = 0; i < 1000; i++) seqs.push((await send(s, { [`proofs/e${i}.lean`]: `theorem e${i} : True := trivial\n` }, t0, `h${i % 40}`)).receipts[0].seq);
  const ok = "theorem fresh : True := trivial\n";
  assert.equal((await send(s, { "proofs/fresh.lean": ok }, t0, "zed")).out, "ok");
  const at = new Date(t0.getTime() + 60_000);
  dueKeeps(db, seqs.slice(0, 500), "lone", at);
  dueKeeps(db, seqs.slice(500), "kept", at);
  // the first claim: 500 lone and 500 kept due (main's backstops alone: 1,003 calls; on abaef92 it threw at 1,001)
  m.reset();
  const got = await s.claim(1, 8e6, "claimexp0", LONG, at, FAR);
  assert.ok(m.n <= budget(), `${m.n} calls`);
  assert.deepEqual(got.map((f) => [f.path, f.content]), [["proofs/fresh.lean", ok]]);
  const rejected = () => count(db, "SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'rejected'");
  // (round 7: every one main's backstops would reject, by the first claim, as main: each backstop's rejections in one batch)
  assert.equal(rejected(), 1000, "all rejected by the first claim");
  // the next claims, each within the budget: none of the due ones claimed (the fresh one is held: nothing to serve)
  for (let k = 1; k < 3; k++) {
    m.reset();
    assert.deepEqual(await s.claim(1, 8e6, `claimexp${k}`, LONG, new Date(at.getTime() + k * 60_000), FAR), []);
    assert.ok(m.n <= budget(), `claim ${k}: ${m.n} calls`);
  }
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_claim_files WHERE seq IN (SELECT value FROM json_each(?))", JSON.stringify(seqs)), 0, "no due receipt ever claimed");
});

test("round 4, P1: rolled back to d1 (or dual), a submission whose body is in R2 only is read before it is claimed: unreadable, it gets no claim history", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  for (const mode of ["d1", "dual"]) {
    const db = new sqlite.DatabaseSync(":memory:");
    const t0 = new Date("2026-12-01T00:00:00Z"), r2 = new R2Stub();
    // written in r2 mode: two submissions, bodies in R2 only; one object then lost
    const before = new D1SubmitStore(d1(db), { bodies: new BlobBodies(r2, "r2", quiet) });
    const lost = "theorem lost : True := trivial\n", kept = "theorem kept : True := trivial\n", here = "theorem here : True := trivial\n";
    const a = await send(before, { "proofs/lost.lean": lost }, t0, "ann");
    assert.equal((await send(before, { "proofs/kept.lean": kept }, t0, "bob")).out, "ok");
    r2.objects.delete(blobKey(sha(lost)));
    // switched back: bound, bodies to D1 again
    const { m, mdb } = metered(db, r2);
    const s = new D1SubmitStore(mdb, { bodies: new BlobBodies(r2, mode, quiet) });
    assert.equal((await send(s, { "proofs/here.lean": here }, t0, "cat")).out, "ok");
    m.reset(); r2.gets = 0;
    const got = await s.claim(10, 8e6, "claimback1", LONG, new Date(t0.getTime() + 60_000), FAR);
    assert.deepEqual(Object.fromEntries(got.map((f) => [f.path, f.content])), { "proofs/kept.lean": kept, "proofs/here.lean": here }, mode);
    const seq = a.receipts[0].seq;
    // never claimed: no history (tools/site_batch.sh would read a first real delivery as a retry), no attempt, set aside
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_claim_files WHERE seq = ?", seq), 0, `${mode}: no claim history`);
    assert.deepEqual({ ...db.prepare("SELECT state, claim, attempts FROM sub_queue WHERE seq = ?").get(seq) }, { state: "queued", claim: null, attempts: 0 });
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blob_wait WHERE submission = ?", a.receipts[0].submission), 1);
    assert.equal(r2.gets, 2, `${mode}: the two R2-only bodies read, the D1 one not`);
    // the object back: its first real delivery, with one claim in its history
    r2.objects.set(blobKey(sha(lost)), lost);
    const again = await s.claim(10, 8e6, "claimback2", LONG, new Date(t0.getTime() + 3600_000), FAR);
    assert.deepEqual(again.map((f) => [f.path, f.content]), [["proofs/lost.lean", lost]]);
    assert.deepEqual(db.prepare("SELECT claim FROM sub_claim_files WHERE seq = ?").all(seq).map((x) => x.claim), ["claimback2"]);
  }
});

test("round 4, P2: with no binding (default d1) the claim is main's: the same calls and answers, 800 receipts due to expire and 1 healthy", { skip: !sqlite && "node:sqlite unavailable" }, async (t) => {
  const Main = await mainStoreClass();
  if (!Main) { t.skip("main's lib/submitstore.ts not reachable (no git or main ref)"); return; }
  const run = async (Store, bodies) => {
    const db = new sqlite.DatabaseSync(":memory:");
    const t0 = new Date("2026-12-01T00:00:00Z");
    const { rec, rdb } = recording(db);
    const s = new Store(rdb, bodies ? { bodies } : {});
    nsub = 900_000;   // (the same submission ids in every run)
    const seqs = [];
    for (let i = 0; i < 800; i++) seqs.push((await send(s, { [`proofs/x${i}.lean`]: `theorem x${i} : True := trivial\n` }, t0, `h${i % 30}`)).receipts[0].seq);
    assert.equal((await send(s, { "proofs/ok.lean": "theorem ok : True := trivial\n" }, t0, "zed")).out, "ok");
    const at = new Date(t0.getTime() + 60_000);
    dueKeeps(db, seqs.slice(0, 400), "lone", at);
    dueKeeps(db, seqs.slice(400), "kept", at);
    const out = [];
    for (const [id, when] of [["claimdiff1", at], ["claimdiff1", new Date(at.getTime() + 1000)], ["claimdiff2", new Date(at.getTime() + 60_000)]]) {
      rec.on = true; rec.log = [];
      const got = await s.claim(10, 8e6, id, LONG, when, FAR);
      rec.on = false;
      out.push({ calls: rec.log, files: got });
    }
    out.push({ rejected: count(db, "SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'rejected'") });
    return out;
  };
  const want = await run(Main, null);
  assert.deepEqual(want[0].files.map((f) => f.path), ["proofs/ok.lean"], "main serves the healthy one");
  assert.equal(want[3].rejected, 800);
  assert.ok(want[0].calls.length > storeMod.CLAIM_CALLS, `main: ${want[0].calls.length} calls`);
  for (const bodies of [undefined, new BlobBodies(null, "d1", quiet), new BlobBodies(null, "r2", quiet)]) {
    const have = await run(D1SubmitStore, bodies);
    for (let k = 0; k < 3; k++) {
      const i = have[k].calls.findIndex((c, j) => JSON.stringify(c) !== JSON.stringify(want[k].calls[j]));
      assert.equal(i, -1, `claim ${k + 1}: first call unlike main's: ${JSON.stringify(have[k].calls[i])?.slice(0, 300)} vs ${JSON.stringify(want[k].calls[i])?.slice(0, 300)}`);
      assert.equal(have[k].calls.length, want[k].calls.length, `claim ${k + 1}: as many calls as main`);
    }
    assert.deepEqual(have, want, "the same calls, in order, and the same answers as main");
  }
});

// --- round 5 -----------------------------------------------------------------------------------------------------------
test("round 5, P2: with a binding, a receipt the backstops would reject is never claimed (round 7: none left queued by an expiry cap)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // (n: the claim's size; stale: the keeps' last one over KEEP_RECENT_HOURS old, so the due receipts are not sorted
  // after clean work, and a claim of one file takes the oldest: the due one the cap left, on b9722ba)
  const cases = [["d1", "lone", 10], ["dual", "lone", 10], ["r2", "lone", 10], ["d1", "kept", 10], ["r2", "kept", 10], ["d1", "kept", 1, true], ["r2", "kept", 1, true]];
  for (const [mode, kind, n, stale] of cases) {
    const db = new sqlite.DatabaseSync(":memory:");
    const t0 = new Date("2026-12-01T00:00:00Z"), r2 = new R2Stub();
    const { m, mdb } = metered(db, r2);
    const s = new D1SubmitStore(mdb, { bodies: new BlobBodies(r2, mode, quiet) });
    // 200 due receipts (other handles), then another author's proof (b9722ba's cap rejected 199 of them; round 7: all 200)
    const seqs = [];
    for (let i = 0; i < 200; i++) seqs.push((await send(s, { [`proofs/d${i}.lean`]: `theorem d${i} : True := trivial\n` }, t0, `ann${i % 20}`)).receipts[0].seq);
    const ok = "theorem other : True := trivial\n";
    assert.equal((await send(s, { "proofs/other.lean": ok }, t0, "bob")).out, "ok");
    const at = new Date(t0.getTime() + 60_000);
    dueKeeps(db, seqs, kind, at);
    if (stale) db.prepare("UPDATE sub_keeps SET last_at = ?").run(new Date(at.getTime() - (storeMod.KEEP_RECENT_HOURS + 6) * 3600_000).toISOString());
    m.reset();
    const got = await s.claim(n, 8e6, "claimdue1", LONG, at, FAR);
    assert.ok(m.n <= budget(), `${mode}/${kind}/${n}: ${m.n} calls`);
    // as main: the other author's proof, no due receipt
    assert.deepEqual(got.map((f) => [f.path, f.content]), [["proofs/other.lean", ok]], `${mode}/${kind}/${n}: the other author's proof`);
    const claimedDue = () => count(db, "SELECT COUNT(*) AS n FROM sub_claim_files WHERE seq IN (SELECT value FROM json_each(?))", JSON.stringify(seqs));
    assert.equal(claimedDue(), 0, `${mode}/${kind}/${n}: no due receipt claimed`);
    // the next claims (all claimable: received before the cut-off) reject the rest, never claim one
    for (let k = 2; k < 5; k++) {
      m.reset();
      assert.deepEqual(await s.claim(n, 8e6, `claimdue${k}`, LONG, new Date(at.getTime() + k * 60_000), FAR), [], `${mode}/${kind}/${n}: claim ${k}`);
      assert.ok(m.n <= budget());
    }
    assert.equal(claimedDue(), 0, `${mode}/${kind}/${n}: none claimed later`);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'rejected'"), 200, `${mode}/${kind}/${n}: all 200 rejected`);
  }
});

// --- round 6 -----------------------------------------------------------------------------------------------------------
test("round 6, P2: with a binding, lone-expired receipts whose run's window closes a minute later are all rejected by the first claim, as main; the other author's proof served", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // Codex's case: 200 receipts whose lone run passed KEEP_LONE_HOURS, the latest lone keep 30 s short of KEEP_GAP_HOURS
  // old, then another author's proof; the next claim one minute later, when that window has closed (main: all 200
  // rejected by the first claim, the proof served)
  for (const [mode, same] of [["d1", false], ["d1", true], ["dual", false], ["r2", false], ["r2", true]]) {
    const db = new sqlite.DatabaseSync(":memory:");
    const t0 = new Date("2026-12-01T00:00:00Z"), r2 = new R2Stub();
    const { m, mdb } = metered(db, r2);
    const s = new D1SubmitStore(mdb, { bodies: new BlobBodies(r2, mode, quiet) });
    const seqs = [];
    for (let i = 0; i < 200; i++) seqs.push((await send(s, { [`proofs/d${i}.lean`]: `theorem d${i} : True := trivial\n` }, t0, `ann${i % 20}`)).receipts[0].seq);
    const ok = "theorem other : True := trivial\n", bobPath = same ? "proofs/d199.lean" : "proofs/other.lean";
    assert.equal((await send(s, { [bobPath]: ok }, t0, "bob")).out, "ok");
    const at = new Date(t0.getTime() + 60_000);
    const h = (x) => new Date(at.getTime() - x * 3600_000).toISOString();
    const ins = db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, lone_since, lone_at, first_at) VALUES (?, 0, ?, ?, 1, ?, ?, ?)");
    const loneAt = new Date(at.getTime() - storeMod.KEEP_GAP_HOURS * 3600_000 + 30_000).toISOString();
    for (const q of seqs) ins.run(q, h(storeMod.KEEP_LONE_HOURS + 1), loneAt, h(storeMod.KEEP_LONE_HOURS + 1), loneAt, h(storeMod.KEEP_LONE_HOURS + 1));
    const claimedDue = () => count(db, "SELECT COUNT(*) AS n FROM sub_claim_files WHERE seq IN (SELECT value FROM json_each(?))", JSON.stringify(seqs));
    const rejected = () => count(db, "SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'rejected'");
    const served = [];
    for (let k = 1; k <= 4; k++) {
      m.reset();
      const got = await s.claim(10, 8e6, `claimwin${k}`, LONG, new Date(at.getTime() + (k - 1) * 60_000), FAR);
      assert.ok(m.n <= budget(), `${mode}/${same}: claim ${k}: ${m.n} calls`);
      served.push(...got.map((f) => [f.path, f.content]));
      assert.equal(claimedDue(), 0, `${mode}/${same}: claim ${k}: no lone-expired receipt claimed`);
      // (the first claim already: every due receipt rejected, as main, so none keeps a later receipt of its path waiting)
      if (k === 1) {
        assert.equal(rejected(), 200, `${mode}/${same}: all rejected by the first claim`);
        assert.deepEqual(served, [[bobPath, ok]], `${mode}/${same}: served by the first claim`);
      }
    }
    assert.deepEqual(served, [[bobPath, ok]], `${mode}/${same}: the other author's proof served, once`);
    assert.equal(rejected(), 200, `${mode}/${same}: all 200 rejected`);
  }
});

// --- round 7: main's expiry and filing order, evaluated at each claim; a differential harness against main ------------
/** Drives one store through a schedule: sends, claims, renewals and reports at given hours. Returns what each claim
 * served (seq and path, in order) and, at the end, every queue row, keep and path claim, for a comparison with main. */
async function drive(Store, variant, plan, opts = {}) {
  const db = new sqlite.DatabaseSync(":memory:");
  const r2 = new R2Stub();
  let dbh = d1(db), m = null;
  if (variant.bound) ({ m, mdb: dbh } = metered(db, r2));
  const s = new Store(dbh, variant.bound ? { ...opts, bodies: new BlobBodies(r2, variant.mode, quiet) } : opts);
  nsub = 700_000;   // (the same submission ids in every run)
  const t0 = new Date("2026-12-01T00:00:00Z");
  const at = (h) => new Date(t0.getTime() + Math.round(h * 3600_000));
  const log = [];
  let maxCalls = 0;
  const api = {
    db, at,
    async send(h, files, handle) { const r = await send(s, files, at(h), handle); assert.equal(r.out, "ok"); return r.receipts.map((x) => x.seq); },
    async claim(h, id, n = 10, leaseH = 1) {
      if (m) m.reset();
      const got = await s.claim(n, 8e6, id, leaseH * 3600, at(h), FAR);
      if (m) { assert.ok(m.n <= budget(), `${id}: ${m.n} calls`); maxCalls = Math.max(maxCalls, m.n); m.on = false; }
      const out = got.map((f) => [Number(f.seq), f.path]);
      log.push(["claim", h, id, out]);
      return out;
    },
    async renew(h, id, leaseH = 1) { log.push(["renew", h, id, await s.renew(id, leaseH * 3600, at(h))]); },
    async report(h, id, results) { log.push(["report", h, id, await s.report(id, results, at(h))]); },
  };
  await plan(api);
  const rows = (sql) => db.prepare(sql).all().map((x) => ({ ...x }));
  return {
    maxCalls, log,
    queue: rows("SELECT seq, state, claim, claim_until, attempts, reason, retry_at, updated_at, landed_at FROM sub_queue ORDER BY seq"),
    keeps: rows("SELECT * FROM sub_keeps ORDER BY seq"),
    taken: rows("SELECT * FROM sub_taken ORDER BY seq"),
  };
}
/** main's store and this branch's, through the same plan: no binding, and bound d1 and r2 (every call metered). */
const VARIANTS = [{ bound: false }, { bound: true, mode: "d1" }, { bound: true, mode: "r2" }];
function sameAsMain(have, want, what) {
  have = { ...have, maxCalls: 0 }; want = { ...want, maxCalls: 0 };
  const i = have.log.findIndex((e, j) => JSON.stringify(e) !== JSON.stringify(want.log[j]));
  assert.equal(i, -1, `${what}: first event unlike main's (#${i}): ${JSON.stringify(have.log[i])} vs main ${JSON.stringify(want.log[i])}`);
  assert.equal(have.log.length, want.log.length, `${what}: as many events as main`);
  assert.deepEqual(have.queue, want.queue, `${what}: the queue as main leaves it`);
  assert.deepEqual(have.keeps, want.keeps, `${what}: the keeps as main leaves them`);
  assert.deepEqual(have.taken, want.taken, `${what}: the path claims as main leaves them`);
}
const lone = (seq) => ({ seq, outcome: "defer", reason: "push failed", keep: "lone" });

test("round 7, P1/P2: a receipt past its lone deadline but held under a live lease keeps a later receipt of its path waiting, as on main", { skip: !sqlite && "node:sqlite unavailable" }, async (t) => {
  const Main = await mainStoreClass();
  if (!Main) { t.skip("main's lib/submitstore.ts not reachable (no git or pinned commit)"); return; }
  // Codex's repro: Alice's proof fails alone from h0 (a lone keep every 5 h), Bob's competing proof of the same path is
  // filed after it; Alice is claimed at 71h54m (her lease renewed); at 72h06m main serves nothing (Alice's live claim
  // keeps Bob waiting), so Bob never takes Alice's place
  const plan = async (a) => {
    const [alice] = await a.send(0, { "proofs/race.lean": "theorem race : True := trivial\n" }, "alice");
    await a.send(0.01, { "proofs/race.lean": "theorem race : True := by trivial\n" }, "bob");
    let k = 0;
    for (let h = 0.02; h < 71; h += 5) {
      assert.deepEqual((await a.claim(h, `c${++k}`)).map((x) => x[0]), [alice], `h${h}: Alice served`);
      await a.report(h + 0.01, `c${k}`, [lone(alice)]);
    }
    await a.claim(71.9, "c-alice");   // 71h54m
    await a.renew(72, "c-alice");
    await a.claim(72.1, "c-late");    // 72h06m: Bob waits behind Alice's live claim
    await a.report(72.2, "c-alice", [{ seq: alice, outcome: "landed", sha: "a".repeat(40) }]);
    await a.claim(72.3, "c-after");   // Alice landed: Bob now
  };
  const want = await drive(Main, { bound: false }, plan);
  const late = want.log.find((e) => e[0] === "claim" && e[2] === "c-late");
  assert.deepEqual(late[3], [], "main: Bob still waits at 72h06m");
  for (const v of VARIANTS) sameAsMain(await drive(D1SubmitStore, v, plan), want, JSON.stringify(v));
});

test("round 7, P2: the lone backstop is main's own test at the claim (the run's latest keep within KEEP_GAP_HOURS of now), not the run's deadline", { skip: !sqlite && "node:sqlite unavailable" }, async (t) => {
  const Main = await mainStoreClass();
  if (!Main) { t.skip("main's lib/submitstore.ts not reachable (no git or pinned commit)"); return; }
  // Codex's repro: a lone run from h0, its last keep at h71, the next claim at h80: the run is broken (9 h without a
  // keep), so main serves Alice (and her next lone keep starts a new run); the branch at b29d40f rejected her, before
  // the 96 h backstop and with no cap reached
  const plan = async (a) => {
    const [alice] = await a.send(0, { "proofs/gap.lean": "theorem gap : True := trivial\n" }, "alice");
    let k = 0;
    for (const h of [0.02, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 71]) {
      await a.claim(h, `g${++k}`);
      await a.report(h + 0.01, `g${k}`, [lone(alice)]);
    }
    assert.deepEqual((await a.claim(80, "g-80")).map((x) => x[0]), [alice], "h80: Alice served, as main");
    await a.report(80.01, "g-80", [lone(alice)]);
    await a.claim(81, "g-81");
  };
  const want = await drive(Main, { bound: false }, plan);
  for (const v of VARIANTS) sameAsMain(await drive(D1SubmitStore, v, plan), want, JSON.stringify(v));
});

/** A seeded generator (mulberry32). */
function rng(seed) {
  let a = seed >>> 0;
  return () => { a = (a + 0x6D2B79F5) >>> 0; let x = a; x = Math.imul(x ^ (x >>> 15), x | 1); x ^= x + Math.imul(x ^ (x >>> 7), x | 61); return ((x ^ (x >>> 14)) >>> 0) / 4294967296; };
}
/** A random schedule over ~100 h: a few handles sending one or two files on a small pool of paths (so receipts compete),
 * claims every 10 min to 3 h with leases of 0.5-3 h (some renewed, some left to lapse), and reports: lone, counted and
 * mark keeps (some files "stuck": failing alone at every claim, to reach KEEP_LONE_HOURS), landings, faults, rejections.
 * `burst`: 300 receipts more at the start whose keeps (written as the job would have left them) come due for the lone
 * backstop and the 96 h backstop at once, some of their runs' windows closing within the schedule. */
function schedule(seed, burst) {
  return async (a) => {
    const r = rng(seed);
    const pick = (xs) => xs[Math.floor(r() * xs.length)];
    const handles = ["alice", "bob", "carol", "dave"], stuck = new Set();
    let n = 0, c = 0;
    if (burst) {
      const seqs = [];
      for (let i = 0; i < 300; i++) seqs.push(...await a.send(0, { [`proofs/b${i % 280}.lean`]: `theorem b${i} : True := trivial\n` }, `bh${i % 25}`));
      const h = (x) => a.at(x).toISOString();
      const ins = a.db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, lone_since, lone_at, first_at) VALUES (?, 0, ?, ?, 1, ?, ?, ?)");
      for (const [i, q] of seqs.entries()) {
        if (i % 3 === 0) ins.run(q, h(-80), h(-1), h(-80), h(-1), h(-80));                    // lone: due, window closes at h5
        else if (i % 3 === 1) ins.run(q, h(-70), h(-0.5), h(-70), h(-0.5), h(-70));           // lone: due from h2 to h5.5
        else ins.run(q, h(-95), h(-2), null, null, h(-95));                                    // the 96 h backstop from h1
      }
    }
    const live = new Map();   // claim -> its files
    for (let t = 0.05; t < 100;) {
      t += 1 / 6 + r() * (11 / 6);
      const ev = r();
      if (ev < 0.3) {
        const paths = [...new Set([Math.floor(r() * 10), ...(r() < 0.3 ? [Math.floor(r() * 10)] : [])])];
        const seqs = await a.send(t, Object.fromEntries(paths.map((p) => [`proofs/p${p}.lean`, `theorem s${++n} : True := trivial\n`])), pick(handles));
        if (r() < 0.5) for (const q of seqs) stuck.add(q);
        continue;
      }
      if (ev < 0.38 && live.size) {   // a renewal of a live claim
        const id = pick([...live.keys()]);
        await a.renew(t, id, 0.5 + r() * 2.5);
        continue;
      }
      const id = `r${seed}-${++c}`;
      const got = await a.claim(t, id, 1 + Math.floor(r() * 8), 0.5 + r() * 2.5);
      if (!got.length) continue;
      if (r() < 0.12) { live.set(id, got); continue; }   // no report now: reported later, or left to lapse
      const results = got.map(([q]) => {
        const x = r();
        if (stuck.has(q)) return x < 0.9 ? lone(q) : { seq: q, outcome: "defer", keep: "mark", reason: "mark" };
        if (x < 0.3) return { seq: q, outcome: "landed", sha: "b".repeat(40) };
        if (x < 0.5) return lone(q);
        if (x < 0.62) return { seq: q, outcome: "defer", keep: "count", reason: "refused" };
        if (x < 0.7) return { seq: q, outcome: "defer", keep: "mark", reason: "mark" };
        if (x < 0.8) return { seq: q, outcome: "defer", reason: "waits", retryAt: a.at(t + r() * 3).toISOString() };
        if (x < 0.9) return { seq: q, outcome: "fault", reason: "runner" };
        return { seq: q, outcome: "rejected", reason: "lean: error" };
      });
      await a.report(t + 0.01, id, results);
      // an earlier claim held back: reported now (perhaps after its lease ran out: a landing then not taken)
      if (live.size && r() < 0.5) {
        const [old, files] = [...live.entries()][0];
        live.delete(old);
        await a.report(t + 0.02, old, files.map(([q]) => (r() < 0.5 ? { seq: q, outcome: "landed", sha: "c".repeat(40) } : lone(q))));
      }
    }
  };
}

test("round 7, differential: random schedules over ~100 h serve the same files in the same order as main, and leave the same queue", { skip: !sqlite && "node:sqlite unavailable" }, async (t) => {
  const Main = await mainStoreClass();
  if (!Main) { t.skip("main's lib/submitstore.ts not reachable (no git or pinned commit)"); return; }
  const seeds = Number(process.env.SUBMIT_DIFF_SEEDS ?? 12);
  let claims = 0, served = 0, loneN = 0, keptN = 0, maxCalls = 0;
  for (let seed = 1; seed <= seeds; seed++) {
    // (main's hours, and short ones, the backstops then reached many times within the schedule: keepLoneHours 10,
    // keepMaxHours 20; the run's gap, KEEP_GAP_HOURS, is 6 h in both)
    for (const [burst, opts] of [[false, {}], [true, {}], [false, { keepLoneHours: 10, keepMaxHours: 20 }]]) {
      const plan = schedule(seed, burst);
      const want = await drive(Main, { bound: false }, plan, opts);
      claims += want.log.filter((e) => e[0] === "claim").length;
      served += want.log.filter((e) => e[0] === "claim").reduce((k, e) => k + e[3].length, 0);
      // (rejected by a claim's backstops, expireLone and expireKept: their own reasons)
      loneN += want.queue.filter((x) => /^the push to main failed with this file alone/.test(String(x.reason))).length;
      keptN += want.queue.filter((x) => /^kept since /.test(String(x.reason))).length;
      for (const v of VARIANTS) {
        const have = await drive(D1SubmitStore, v, plan, opts);
        maxCalls = Math.max(maxCalls, have.maxCalls);
        sameAsMain(have, want, `seed ${seed}${burst ? " burst" : ""} ${JSON.stringify({ ...v, ...opts })}`);
      }
    }
  }
  t.diagnostic(`${seeds * 3} schedules: ${claims} claims, ${served} files served, ${loneN} + ${keptN} receipts rejected by a claim's lone and 96 h backstops, all as main; bound, at most ${maxCalls} calls a claim`);
  assert.ok(loneN > 0 && keptN > 0 && served > 0);
});

// --- rebase on main's replay() (52405a78d7, "Retry interrupted site claims safely") -----------------------------------
test("rebase: main's retry and replay hold with and without a binding: a failed first scan registers nothing, a registered id replays (onReplay) what it holds, an empty window registers", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  for (const v of [{ bound: false }, { bound: true, mode: "d1" }, { bound: true, mode: "dual" }, { bound: true, mode: "r2" }]) {
    const what = v.bound ? `bound ${v.mode}` : "no binding";
    const db = new sqlite.DatabaseSync(":memory:");
    const base = d1(db), r2 = new R2Stub();
    let fail = true, replayed = 0;
    const bodies = v.bound ? new BlobBodies(r2, v.mode, quiet) : undefined;
    const store = new D1SubmitStore({ ...base, prepare(sql) {
      if (fail && sql.includes("WITH c AS MATERIALIZED")) { fail = false; throw new Error("simulated D1 timeout"); }
      return base.prepare(sql);
    } }, { bodies });
    const now = new Date();
    for (const id of ["one", "two"]) assert.equal((await send(store, { [`proofs/${id}.lean`]: `theorem ${id} : True := trivial\n` }, now)).out, "ok", what);
    const acquire = () => store.claim(1, 8e6, "retrytimeout01", 3600, now, FAR, { onReplay: () => { replayed++; } });
    await assert.rejects(acquire(), /simulated D1 timeout/, what);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_claim_ids"), 0, `${what}: nothing registered before the scan succeeds`);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_claim_files"), 0, what);
    assert.deepEqual((await acquire()).map((f) => f.seq), [1], what);
    assert.equal(replayed, 0, what);
    const again = await acquire();
    assert.deepEqual(again.map((f) => f.seq), [1], what);
    assert.equal(again[0].content, "theorem one : True := trivial\n", `${what}: the replay serves the body`);
    assert.equal(replayed, 1, what);
    assert.equal(count(db, "SELECT SUM(attempts) AS n FROM sub_queue"), 1, what);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_claim_files"), 1, what);
    assert.deepEqual(await store.claim(1, 8e6, "earlyempty01", 3600, now, "2000-01-01T00:00:00Z"), [], what);
    assert.deepEqual(await store.claim(1, 8e6, "earlyempty01", 3600, now, FAR, { onReplay: () => { replayed++; } }), [], `${what}: an empty window registered the id`);
    assert.equal(replayed, 2, what);
    assert.deepEqual((await store.claim(1, 8e6, "newrequest02", 3600, now, FAR)).map((f) => f.seq), [2], what);
    // a replay whose body cannot be read now (r2 mode, the object lost since): given back and set aside, as before
    if (v.mode === "r2") {
      r2.objects.clear();
      assert.deepEqual(await store.claim(1, 8e6, "newrequest02", 3600, now, FAR, { onReplay: () => { replayed++; } }), [], what);
      assert.equal(replayed, 3, what);
      assert.deepEqual({ ...db.prepare("SELECT state, claim, attempts FROM sub_queue WHERE seq = 2").get() }, { state: "queued", claim: null, attempts: 0 }, what);
      assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blob_wait"), 1, what);
    }
    db.close();
  }
});

test("rebase: a claim that loses the registration race (its id registered by another request after its first scan) replays, taking nothing itself, with and without a binding", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  for (const v of [{ bound: false }, { bound: true, mode: "d1" }, { bound: true, mode: "r2" }]) {
    const what = v.bound ? `bound ${v.mode}` : "no binding";
    const db = new sqlite.DatabaseSync(":memory:");
    const base = d1(db), r2 = new R2Stub();
    let racer = null, replayed = 0;
    const store = new D1SubmitStore({ ...base, prepare(sql) {
      // (the other request registers the same id between this one's scan and its registration)
      if (racer && sql.startsWith("INSERT OR IGNORE INTO sub_claim_ids")) { const r = racer; racer = null; db.prepare("INSERT INTO sub_claim_ids (claim, at) VALUES (?, ?)").run(r, new Date().toISOString()); }
      return base.prepare(sql);
    } }, { bodies: v.bound ? new BlobBodies(r2, v.mode, quiet) : undefined });
    const now = new Date();
    assert.equal((await send(store, { "proofs/one.lean": "theorem one : True := trivial\n" }, now)).out, "ok", what);
    racer = "race01";
    assert.deepEqual(await store.claim(1, 8e6, "race01", 3600, now, FAR, { onReplay: () => { replayed++; } }), [], `${what}: the loser takes nothing`);
    assert.equal(replayed, 1, what);
    assert.deepEqual({ ...db.prepare("SELECT state, attempts FROM sub_queue WHERE seq = 1").get() }, { state: "queued", attempts: 0 }, what);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_claim_files"), 0, what);
    db.close();
  }
});

// --- rebase, round 2 ---------------------------------------------------------------------------------------------------
/** The round-0 candidate scan of a claim over `subs` live submissions (one file each), as main's store or this one (no
 * binding, or bound in `mode`): its SQL and arguments, and the number of body comparisons (`x.content = ''`) it evaluated. */
async function candidateScan(v, subs) {
  const db = new sqlite.DatabaseSync(":memory:");
  let evals = 0;
  db.function("counted_body", (x) => { evals++; return x; });
  const { rec, rdb } = recording(db);
  const Store = v.main ? await mainStoreClass() : D1SubmitStore;
  if (!Store) return null;
  const r2 = new R2Stub(), s = new Store(rdb, v.mode ? { bodies: new BlobBodies(r2, v.mode, quiet) } : undefined);
  const t0 = new Date("2026-12-01T00:00:00Z");
  for (let i = 0; i < subs; i++) assert.equal((await send(s, { [`proofs/e${i}.lean`]: `theorem e${i} : True := trivial\n${"-- pad\n".repeat(50)}` }, t0, `h${i % 9}`)).out, "ok");
  rec.on = true;
  const got = await s.claim(1, 8e6, "scan01", LONG, new Date(t0.getTime() + 60_000), FAR);
  rec.on = false;
  const scan = rec.log.find((x) => x[0] === "all" && x[1].includes("WITH c AS MATERIALIZED"));
  // (the same statement again, every body comparison counted: the claim has taken one submission since)
  const counted = scan[1].replace(/\b(\w+)\.content = ''/g, "counted_body($1.content) = ''");
  db.prepare(counted).all(...scan[2]);
  // (subqueries' numbers dropped: the set-aside test, bw, shifts them)
  const plan = db.prepare("EXPLAIN QUERY PLAN " + scan[1]).all(...scan[2]).map((r) => r.detail.replace(/(subquery-|SUBQUERY )\d+/g, "$1N"));
  db.close();
  return { sql: scan[1], plan, evals, files: got.map((f) => f.path) };
}

test("rebase, round 2, P2: with a binding in d1 or dual the claim's candidate scan keeps main's covering index on sub_blobs; r2only is read over the picked window only", { skip: !sqlite && "node:sqlite unavailable" }, async (t) => {
  const main = await candidateScan({ main: true }, 300);
  if (!main) { t.skip(`main (${MAIN_BASE}) not in this clone`); return; }
  const blobs = (p) => p.filter((d) => /\b(b|blob)\b USING/.test(d));
  assert.ok(main.plan.includes("SEARCH b USING COVERING INDEX sqlite_autoindex_sub_blobs_1 (sha256=?)"), main.plan.join("\n"));
  for (const v of [{}, { mode: "d1" }, { mode: "dual" }, { mode: "r2" }]) {
    const what = v.mode ? `bound ${v.mode}` : "no binding";
    const x = await candidateScan(v, 300);
    if (process.env.PLAN) console.log(`${what}\n  ${x.plan.join("\n  ")}`);
    assert.deepEqual(x.files, main.files, what);
    // the candidate aggregation: b by the covering index, as on main (no body, no size read across the backlog)
    assert.ok(x.plan.includes("SEARCH b USING COVERING INDEX sqlite_autoindex_sub_blobs_1 (sha256=?)"), `${what}:\n${x.plan.join("\n")}`);
    assert.ok(!x.plan.some((d) => /SEARCH b USING INDEX/.test(d)), what);
    // main's plan, plus only the set-aside test (bw) and, in d1 and dual with a binding, one more read of the picked
    // window's blobs (r2only, beside its size)
    const extra = [...x.plan];
    for (const d of main.plan) { const i = extra.indexOf(d); assert.ok(i >= 0, `${what}: main's step missing: ${d}\n${x.plan.join("\n")}`); extra.splice(i, 1); }
    const r2only = v.mode === "d1" || v.mode === "dual";
    assert.equal(blobs(x.plan).length, blobs(main.plan).length + (r2only ? 1 : 0), `${what}:\n${x.plan.join("\n")}`);
    for (const d of extra) assert.match(d, /\bbw\b|^CORRELATED SCALAR SUBQUERY N$|^(SCAN|SEARCH) item VIRTUAL TABLE\b|^SEARCH receipt USING INTEGER PRIMARY KEY|^SEARCH blob USING INDEX sqlite_autoindex_sub_blobs_1/, `${what}: ${d}`);
    if (!v.mode) assert.deepEqual(x.plan, main.plan, what);
    assert.equal(/MAX\(CASE WHEN b\.content/.test(x.sql), false, `${what}: no body test in the aggregation`);
    assert.equal(/blob\.content = ''/.test(x.sql), r2only, what);
  }
});

test("rebase, round 2, P2: body comparisons in a bound claim's scan are bounded by the window, not the backlog (none on main, none in r2 mode)", { skip: !sqlite && "node:sqlite unavailable" }, async (t) => {
  const main = await candidateScan({ main: true }, 50);
  if (!main) { t.skip(`main (${MAIN_BASE}) not in this clone`); return; }
  assert.equal(main.evals, 0);
  for (const subs of [50, 500]) {
    for (const mode of ["d1", "dual", "r2"]) {
      const x = await candidateScan({ mode }, subs);
      // d1 and dual: one a picked submission's file (the window, 200, and at most two guard rows), however many wait
      // (the scan counted after the claim took one: one fewer waits)
      const want = mode === "r2" ? 0 : Math.min(subs - 1, 200);
      assert.ok(x.evals >= want && x.evals <= want + (mode === "r2" ? 0 : 2), `${mode}, ${subs} waiting: ${x.evals} body comparisons`);
    }
    assert.equal((await candidateScan({}, subs)).evals, 0, `no binding, ${subs}`);
  }
});
