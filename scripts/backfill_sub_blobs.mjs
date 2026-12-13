#!/usr/bin/env node
// One-off backfill: copies the bodies of files received through the site from D1 (oma-submissions, table sub_blobs) to
// R2 (bucket oma-submission-blobs, binding SUBMISSION_BLOBS), addressed by SHA-256 as lib/submitblobs.ts reads them.
//
//   node scripts/backfill_sub_blobs.mjs                 dry run (the default): counts what would be copied, writes nothing
//   node scripts/backfill_sub_blobs.mjs --apply         copies (each body hashed first; one already in R2 and matching is skipped)
//   node scripts/backfill_sub_blobs.mjs --apply --clear-d1
//                                                       also empties the D1 copy of each body verified in R2 (frees D1).
//                                                       ONLY once the Worker has the SUBMISSION_BLOBS binding (any mode
//                                                       then reads such rows from R2); never while it may be unbound.
//   options: --batch N (rows a page, default 50), --batch-bytes N (bodies read from D1 a query, default 8 MB),
//            --after <sha256> (start after this hash: resume), --limit N (stop after N rows)
//
// Idempotent: rows are visited in hash order, an object already in R2 with the right hash is not written again, and a
// run stopped anywhere is resumed by running it again (or with --after, the last hash it printed).
// Needs CLOUDFLARE_ACCOUNT_ID and CLOUDFLARE_API_TOKEN (D1 edit and R2 write); optional SUBMISSIONS_DB_ID
// (cloudflare.config.ts's oma-submissions id by default) and SUBMISSION_BLOBS_BUCKET (oma-submission-blobs).
// The logic is in backfill(), with no network, tested in tests/submitblobs.test.mjs.
import crypto from "node:crypto";
import { pathToFileURL } from "node:url";

export const EMPTY_SHA256 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
/** As lib/submitblobs.ts blobKey (the test checks they agree). */
export const blobKey = (sha256) => `sub/blobs/${sha256.slice(0, 2)}/${sha256}`;
const sha256hex = (s) => crypto.createHash("sha256").update(Buffer.from(s, "utf8")).digest("hex");

/**
 * db: { query(sql, params) -> rows }; r2: { get(key) -> string | null, put(key, body, sha256) }.
 * Returns { scanned, copied, present, mismatched, cleared, last, bytes }.
 */
export async function backfill(db, r2, o = {}) {
  const batch = Math.max(1, o.batch ?? 50), batchBytes = Math.max(1, o.batchBytes ?? 8_000_000);
  const apply = o.apply === true, clear = apply && o.clear === true, log = o.log ?? (() => {});
  const st = { scanned: 0, copied: 0, present: 0, mismatched: 0, cleared: 0, last: o.after ?? "", bytes: 0 };
  for (;;) {
    if (o.limit !== undefined && st.scanned >= o.limit) break;
    const n = o.limit !== undefined ? Math.min(batch, o.limit - st.scanned) : batch;
    // (metadata first: which rows still hold a body in D1, and their sizes)
    const page = await db.query(
      `SELECT sha256, size FROM sub_blobs WHERE sha256 > ? AND (content <> '' OR sha256 = '${EMPTY_SHA256}') ORDER BY sha256 LIMIT ?`,
      [st.last, n],
    );
    if (!page.length) break;
    // then the bodies, a few MB a query
    for (let i = 0; i < page.length;) {
      const take = [];
      let sum = 0;
      for (; i < page.length && (take.length === 0 || sum + Number(page[i].size) <= batchBytes); i++) { take.push(page[i].sha256); sum += Number(page[i].size); }
      const rows = await db.query(`SELECT sha256, content FROM sub_blobs WHERE sha256 IN (${take.map(() => "?").join(",")}) ORDER BY sha256`, take);
      for (const row of rows) {
        st.scanned++;
        st.last = row.sha256;
        if (sha256hex(row.content) !== row.sha256) { st.mismatched++; log(`mismatch: D1 body of ${row.sha256} does not hash to it; left alone`); continue; }
        const key = blobKey(row.sha256);
        const have = await r2.get(key);
        const ok = have !== null && sha256hex(have) === row.sha256;
        if (ok) st.present++;
        else if (apply) { await r2.put(key, row.content, row.sha256); st.copied++; st.bytes += Buffer.byteLength(row.content); }
        else { st.copied++; st.bytes += Buffer.byteLength(row.content); }   // (dry run: would copy)
        if (clear && row.sha256 !== EMPTY_SHA256) {
          // only once R2 holds it, verified (read back after a write)
          const back = ok ? have : await r2.get(key);
          if (back !== null && sha256hex(back) === row.sha256) {
            await db.query("UPDATE sub_blobs SET content = '' WHERE sha256 = ?", [row.sha256]);
            st.cleared++;
          }
        }
      }
    }
    log(`${apply ? "" : "(dry run) "}scanned ${st.scanned}, ${apply ? "copied" : "to copy"} ${st.copied} (${st.bytes} bytes), already in R2 ${st.present}, cleared ${st.cleared}, mismatched ${st.mismatched}; last ${st.last}`);
    if (page.length < n) break;
  }
  return st;
}

// --- the command line: Cloudflare's REST API ---------------------------------------------------------------------------
async function main(argv) {
  const arg = (k) => { const i = argv.indexOf(k); return i >= 0 ? argv[i + 1] : undefined; };
  const num = (k) => (arg(k) === undefined ? undefined : Number(arg(k)));
  const account = process.env.CLOUDFLARE_ACCOUNT_ID, token = process.env.CLOUDFLARE_API_TOKEN;
  if (!account || !token) { console.error("CLOUDFLARE_ACCOUNT_ID and CLOUDFLARE_API_TOKEN are needed"); process.exit(2); }
  const dbId = process.env.SUBMISSIONS_DB_ID ?? "6492f234-f041-4a5a-8e0b-9182b8819410";
  const bucket = process.env.SUBMISSION_BLOBS_BUCKET ?? "oma-submission-blobs";
  const api = `https://api.cloudflare.com/client/v4/accounts/${account}`;
  const auth = { Authorization: `Bearer ${token}` };
  const db = {
    async query(sql, params) {
      const r = await fetch(`${api}/d1/database/${dbId}/query`, { method: "POST", headers: { ...auth, "Content-Type": "application/json" }, body: JSON.stringify({ sql, params }) });
      const j = await r.json();
      if (!r.ok || !j.success) throw new Error(`D1 ${r.status}: ${JSON.stringify(j.errors ?? j).slice(0, 500)}`);
      return j.result?.[0]?.results ?? [];
    },
  };
  const obj = (key) => `${api}/r2/buckets/${bucket}/objects/${key.split("/").map(encodeURIComponent).join("/")}`;
  const r2 = {
    async get(key) {
      const r = await fetch(obj(key), { headers: auth });
      if (r.status === 404) return null;
      if (!r.ok) throw new Error(`R2 GET ${key}: ${r.status}`);
      return await r.text();
    },
    async put(key, body) {
      const r = await fetch(obj(key), { method: "PUT", headers: { ...auth, "Content-Type": "text/plain; charset=utf-8" }, body: Buffer.from(body, "utf8") });
      if (!r.ok) throw new Error(`R2 PUT ${key}: ${r.status} ${(await r.text()).slice(0, 300)}`);
    },
  };
  const apply = argv.includes("--apply");
  const st = await backfill(db, r2, {
    apply, clear: argv.includes("--clear-d1"), batch: num("--batch"), batchBytes: num("--batch-bytes"), after: arg("--after"), limit: num("--limit"),
    log: (m) => console.log(m),
  });
  console.log(JSON.stringify({ apply, ...st }));
  if (!apply) console.log("dry run: nothing written (--apply to copy)");
}
if (import.meta.url === pathToFileURL(process.argv[1] ?? "").href) {
  main(process.argv.slice(2)).catch((e) => { console.error(String(e?.stack ?? e)); process.exit(1); });
}
