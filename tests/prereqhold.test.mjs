// Filed early at the site's queue (lib/submitstore.ts prereqHold): a proof received before its statement or reduction
// was on main is rejected at a claim, with the batch job's reason, once the site's main index shows it, and is not
// handed out while that prerequisite waits at the site from another submission; nothing changes while the index is
// missing or stale. Run: node --experimental-strip-types --no-warnings --test tests/prereqhold.test.mjs
// The main index's tables (main_files, main_sync: lib/mainindex.ts) are filled here directly, as the main_sync queue
// action writes them.
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { CONSENT_V1, MANIFEST_HEADER, NAMESPACE, acceptSubmission, gitBlobId, parseKeys, sha256hex } from "../lib/submitcore.ts";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { freshMainIndex, MAIN_INDEX_MAX_AGE_MS } from "../lib/mainindex.ts";
import { prerequisiteOf } from "../lib/prereq.ts";

let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
const skip = !sqlite && "node:sqlite unavailable";
const dir = mkdtempSync(join(tmpdir(), "oma-prereq-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const keys = {};
for (const h of ["alice", "bob"]) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", h, "-t", "ed25519", "-f", join(dir, h)]);
  keys[h] = readFileSync(join(dir, h + ".pub"), "utf8");
}
const lookup = async (h) => parseKeys(keys[h.toLowerCase()] ?? "");
const enc = new TextEncoder();
let n = 0;
async function send(s, handle, files, now) {
  const lines = [MANIFEST_HEADER, `handle ${handle}`, "agent a", "model m", `time ${now.toISOString().replace(/\.\d+Z$/, "Z")}`,
    `nonce ${(await sha256hex(String(Math.random()))).slice(0, 32)}`, `consent ${CONSENT_V1}`];
  for (const p of Object.keys(files).sort()) {
    const b = enc.encode(files[p]);
    lines.push(`file ${p} ${await gitBlobId(b)} ${await sha256hex(b)}`);
  }
  const manifest = lines.join("\n") + "\n", f = join(dir, `m${n++}.txt`);
  writeFileSync(f, manifest);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", join(dir, handle), "-n", NAMESPACE, f]);
  const out = await acceptSubmission(s, lookup, { manifest, signature: readFileSync(f + ".sig", "utf8"), files }, now, { live: true });
  assert.ok(out.ok, JSON.stringify(out));
  return Object.fromEntries(out.receipts.map((r) => [r.path, r.seq]));
}
function d1(db) {
  const meta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: 1 } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => meta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: { size_after: 1 } } : meta(db.prepare(sql).run(...args))),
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
// the stub of the main index: files on main (path -> when it reached main) and the sync time
function index(db, files, syncedAt) {
  for (const [path, at] of Object.entries(files)) {
    db.prepare("INSERT OR REPLACE INTO main_files (path, blob, norm_len, added_at) VALUES (?, ?, NULL, ?)").run(path, "b".repeat(40), at);
  }
  db.prepare("INSERT OR REPLACE INTO main_sync (k, commit_sha, synced_at) VALUES (1, ?, ?)").run("c".repeat(40), syncedAt);
}
const iso = (t, ms = 0) => new Date(t.getTime() + ms).toISOString();
const state = (db, seq) => ({ ...db.prepare("SELECT state, reason FROM sub_queue WHERE seq = ?").get(seq) });
async function fresh(opts = { prereqHold: { freshMainIndex, prerequisiteOf } }) {   // (as lib/submitenv.ts builds it)
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db), opts);
  await s.init();
  return { db, s };
}

test("prerequisiteOf (lib/prereq.ts) is tools/batch_lib.sh prerequisite_of, path for path", () => {
  const paths = [
    "statements/foo.lean", "proofs/foo.lean", "proofs/Erdos142.erdos_142.lean", "proofs/foo.R1.H2.lean", "proofs/foo.R12.H3.lean",
    "proofs/foo.R1.H2.R3.H4.lean", "proofs/foo.R1.lean", "proofs/foo.H1.lean", "proofs/foo.R1.H9.lean", "proofs/foo.R123.H1.lean",
    "reductions/foo.R1.lean", "reductions/foo.R1.H2.R3.lean", "reductions/foo.R1.H2.R3.H4.R5.lean", "reductions/mo-12.R2.lean",
    "reductions/a.Rb.R1.lean", "reductions/foo.lean", "reductions/x.R1.H1x.R2.lean", "proofs/o'neil_x-1.R7.H4.lean",
  ];
  const bash = execFileSync("bash", ["-c", 'source "$1"; shift; for p; do prerequisite_of "$p" || echo "-"; done', "bash",
    join(import.meta.dirname, "..", "tools", "batch_lib.sh"), ...paths], { encoding: "utf8" }).trimEnd().split("\n");
  assert.deepEqual(paths.map((p) => prerequisiteOf(p) ?? "-"), bash);
});

test("a proof whose statement waits at the site from another submission is held, then rejected as filed early", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const b = await send(s, "bob", { "statements/x.lean": "stmt x" }, t0);
  const a = await send(s, "alice", { "proofs/x.lean": "proof x", "proofs/y.lean": "proof y" }, new Date(t0.getTime() + 1000));
  const t1 = new Date(t0.getTime() + 60_000);
  index(db, {}, iso(t1));   // fresh, x's statement not on main
  // bob's statement and alice's other proof are claimed; her proof of x is not (her submission is split: nothing depends
  // on a proof)
  const got = await s.claim(10, 8e6, "claimhold01", 3600, t1, FAR);
  assert.deepEqual(got.map((f) => f.path).sort(), ["proofs/y.lean", "statements/x.lean"]);
  assert.equal(state(db, a["proofs/x.lean"]).state, "queued");
  // the statement lands after the proof was received: still held until the index shows it
  const t2 = new Date(t1.getTime() + 60_000);
  await s.report("claimhold01", [{ seq: b["statements/x.lean"], outcome: "landed", sha: "d".repeat(40) },
    { seq: a["proofs/y.lean"], outcome: "rejected", reason: "lean error" }], t2);
  assert.deepEqual(await s.claim(10, 8e6, "claimhold02", 3600, t2, FAR), []);
  assert.equal(state(db, a["proofs/x.lean"]).state, "queued");
  // the index shows it, reached main after the proof's receipt: rejected at the claim, with the job's reason, and its
  // path free again (the same bytes sent again are a new receipt)
  index(db, { "statements/x.lean": iso(t2, -30_000) }, iso(t2, 60_000));
  const t3 = new Date(t2.getTime() + 120_000);
  assert.deepEqual(await s.claim(10, 8e6, "claimhold03", 3600, t3, FAR), []);
  assert.deepEqual(state(db, a["proofs/x.lean"]), { state: "rejected",
    reason: "filed early: received before its prerequisite statements/x.lean was on main; send it again now that it is" });
  const again = await send(s, "alice", { "proofs/x.lean": "proof x" }, t3);
  assert.ok(again["proofs/x.lean"] > a["proofs/x.lean"]);
  assert.deepEqual((await s.claim(10, 8e6, "claimhold04", 3600, t3, FAR)).map((f) => f.path), ["proofs/x.lean"]);
  // decided receipts keep no prerequisite row
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_prereq WHERE seq = ?").get(a["proofs/x.lean"]).n, 0);
});

test("held, its prerequisite rejected: the proof is claimed as today (the checks decide)", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const b = await send(s, "bob", { "reductions/x.R1.lean": "red" }, t0);
  const a = await send(s, "alice", { "proofs/x.R1.H1.lean": "step" }, new Date(t0.getTime() + 1000));
  const t1 = new Date(t0.getTime() + 60_000);
  index(db, { "statements/x.lean": iso(t0, -3600_000) }, iso(t1));
  assert.deepEqual((await s.claim(10, 8e6, "claimrej001", 3600, t1, FAR)).map((f) => f.seq), [b["reductions/x.R1.lean"]]);
  await s.report("claimrej001", [{ seq: b["reductions/x.R1.lean"], outcome: "rejected", reason: "lint" }], t1);
  assert.deepEqual((await s.claim(10, 8e6, "claimrej002", 3600, t1, FAR)).map((f) => f.seq), [a["proofs/x.R1.H1.lean"]]);
});

test("not held: prerequisite on main when received, in the same submission, a replacement, or no index", { skip }, async () => {
  const { db, s } = await fresh();
  const t1 = new Date();
  const a = await send(s, "alice", { "proofs/on.lean": "p1", "statements/same.lean": "mine", "proofs/same.lean": "p2", "proofs/rep.lean": "p3" }, t1);
  const c = await send(s, "alice", { "proofs/stale.lean": "p4" }, t1);
  // another submission's copy of each prerequisite waits at the site (queued, not claimable now)
  const b = await send(s, "bob", { "statements/on.lean": "s1", "statements/same.lean": "s2", "statements/rep.lean": "s3", "statements/stale.lean": "s4" }, new Date(t1.getTime() + 1000));
  for (const seq of [...Object.values(b), c["proofs/stale.lean"]]) db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, seq);
  const t2 = new Date(t1.getTime() + 60_000);
  // on.lean's statement reached main in the second the proof was received (the job: rejected only when t > AT; an
  // added_at without milliseconds); rep.lean is a replacement (the proof on main)
  const rec = db.prepare("SELECT received_at FROM sub_receipts WHERE seq = ?").get(a["proofs/on.lean"]).received_at;
  index(db, { "statements/on.lean": rec.replace(/\.\d+Z$/, "Z"), "proofs/rep.lean": iso(t1, -86_400_000) }, iso(t2));
  const got = await s.claim(20, 8e6, "claimnot001", 3600, t2, FAR);
  assert.deepEqual(got.map((f) => f.path).sort(), ["proofs/on.lean", "proofs/rep.lean", "proofs/same.lean", "statements/same.lean"]);
  // stale.lean's statement waits at the site: held while the index is fresh, claimed as today once it is stale
  db.prepare("UPDATE sub_queue SET retry_at = NULL WHERE seq = ?").run(c["proofs/stale.lean"]);
  assert.deepEqual(await s.claim(20, 8e6, "claimnot002", 3600, t2, FAR), []);
  const late = new Date(t2.getTime() + MAIN_INDEX_MAX_AGE_MS + 1000);
  assert.deepEqual((await s.claim(20, 8e6, "claimnot003", 3600, late, FAR)).map((f) => f.path), ["proofs/stale.lean"]);
});

test("filed early per the index, never held: rejected at a claim; with a stale index, claimed as today", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const a = await send(s, "alice", { "proofs/pr.lean": "p" }, t0);
  // the statement merged by a pull request a minute later
  index(db, { "statements/pr.lean": iso(t0, 60_000) }, iso(t0, 30 * 60_000 + 60_000));
  const stale = new Date(t0.getTime() + 2 * MAIN_INDEX_MAX_AGE_MS + 120_000);
  const got = await s.claim(10, 8e6, "claimstale1", 3600, stale, FAR);
  assert.deepEqual(got.map((f) => f.seq), [a["proofs/pr.lean"]]);
  await s.report("claimstale1", [{ seq: a["proofs/pr.lean"], outcome: "defer", retryAt: iso(stale), reason: "later" }], stale);
  const ok = new Date(t0.getTime() + 30 * 60_000 + 120_000);   // the index a minute old
  assert.deepEqual(await s.claim(10, 8e6, "claimfresh1", 3600, ok, FAR), []);
  assert.equal(state(db, a["proofs/pr.lean"]).state, "rejected");
});

test("fail open: a store built without the hold, or a sync in progress, holds and rejects nothing", { skip }, async () => {
  for (const [name, opts, pending] of [["no deps", {}, null], ["sync in progress", undefined, "e".repeat(40)]]) {
    const { db, s } = await fresh(opts);
    const t0 = new Date();
    const a = await send(s, "alice", { "proofs/pr.lean": "p" }, t0);
    const b = await send(s, "bob", { "statements/w.lean": "w" }, t0);
    const c = await send(s, "alice", { "proofs/w.lean": "pw" }, new Date(t0.getTime() + 1000));
    db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, b["statements/w.lean"]);
    // filed early per the index (pr), and a proof whose statement waits at the site (w): both claimed as today
    index(db, { "statements/pr.lean": iso(t0, 60_000) }, iso(t0, 120_000));
    if (pending) db.prepare("UPDATE main_sync SET pending = ?, pending_at = ? WHERE k = 1").run(pending, iso(t0, 120_000));
    const got = await s.claim(10, 8e6, `claimopen${pending ? 1 : 0}`, 3600, new Date(t0.getTime() + 180_000), FAR);
    assert.deepEqual(got.map((f) => f.seq).sort((x, y) => x - y), [a["proofs/pr.lean"], c["proofs/w.lean"]], name);
  }
});
