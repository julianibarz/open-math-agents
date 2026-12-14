/**
 * Where the bodies of files received through the site live (lib/submitstore.ts sub_blobs): in D1, as before, or in R2
 * (binding SUBMISSION_BLOBS), addressed by their SHA-256, so the D1 database holds metadata only (its 10 GB, the door's
 * 7 GB cap and the 2 GB/day budget were sized for bodies). No Workers imports, so tests run it with a stub bucket.
 *
 * The switch, SUBMIT_BLOB_MODE (default "d1"; anything else, or no R2 binding, is "d1"):
 *   d1    as before: bodies written to D1 only, read from D1 (a row whose body is in R2, written while the switch was on,
 *         is still read from R2 when the binding is there: a rollback to d1 loses nothing);
 *   dual  bodies written to R2 and to D1, read from D1 then R2 (the backfill copies the older rows meanwhile);
 *   r2    bodies written to R2 only (the D1 row keeps sha256, git_blob and size, its content ''), read from R2 then D1
 *         (rows from before the switch, until the backfill has copied them).
 * A body read from R2 is checked against its SHA-256: a mismatch is never served (the D1 copy if there is one, else the
 * file is unavailable). A claim reads bodies before it claims a submission, in r2 mode every submission and in d1 and
 * dual modes (bound) only one with a row whose body is in R2 only (written in r2 mode, before a switch back): one it
 * cannot read is left queued, in its place, with no claim history, no lapse and no attempt, set aside until a recheck
 * reads it (lib/submitstore.ts claim). A submission whose bodies are all in D1 is not read before; should a body still
 * be unreadable when the claim answers, the submission is given back and set aside. The credit's read throws
 * BlobUnavailableError (a 503; retried).
 */

export type BlobMode = "d1" | "dual" | "r2";
/** The part of the R2 API used here (R2Bucket in a Worker). */
export interface R2Like {
  get(key: string): Promise<{ text(): Promise<string> } | null>;
  put(key: string, value: string, opts?: { httpMetadata?: { contentType?: string }; customMetadata?: Record<string, string>; sha256?: string }): Promise<unknown>;
}
/** The SHA-256 of the empty file: the only body whose D1 content is legitimately '' (an empty file, kept in D1). */
export const EMPTY_SHA256 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
/** The object key of a body in R2: content-addressed, spread over 256 prefixes. */
export const blobKey = (sha256: string) => `sub/blobs/${sha256.slice(0, 2)}/${sha256}`;
/** SUBMIT_BLOB_MODE as the store reads it: "dual" or "r2" exactly (case and spaces ignored), else "d1". */
export function parseBlobMode(v: unknown): BlobMode {
  const s = String(v ?? "").trim().toLowerCase();
  return s === "dual" || s === "r2" ? s : "d1";
}
/** Whether a D1 row holds the body itself (content '' with any other hash: the body is in R2). */
export const inD1 = (row: { sha256: string; content: string | null | undefined }) =>
  typeof row.content === "string" && (row.content !== "" || row.sha256 === EMPTY_SHA256);

const enc = new TextEncoder();
async function sha256hex(s: string) {
  const d = new Uint8Array(await crypto.subtle.digest("SHA-256", enc.encode(s)));
  return Array.from(d, (b) => b.toString(16).padStart(2, "0")).join("");
}

export class BlobUnavailableError extends Error {
  sha256: string;
  why: "missing" | "mismatch" | "error";
  constructor(sha256: string, why: "missing" | "mismatch" | "error") {
    super(`blob_unavailable ${sha256} (${why})`);
    this.sha256 = sha256;
    this.why = why;
  }
}

/** What lib/submitstore.ts needs of the bodies' store (its default, D1_BODIES, is D1 only). */
export interface Bodies {
  readonly mode: BlobMode;
  readonly bodiesInD1: boolean;
  /** Whether a read may go to R2 at all (a binding): false, and readers need not check bodies before using a row. Not
   * whether they read R2 first: that is the mode (r2), and in d1 and dual only rows whose body is not in D1 are. */
  readonly readsR2: boolean;
  d1Content(b: { content: string }): string;
  put(blobs: { sha256: string; content: string }[]): Promise<void>;
  resolve<T extends { sha256: string; content: string | null }>(rows: T[], onMissing?: "throw" | "skip", count?: { r2: number }): Promise<T[]>;
}
/** The most R2 writes one request makes (one per distinct body; LIMITS.files in lib/submitcore.ts is 200): well under
 * the Workers subrequest limit (1000), with room for the request's D1 and KV calls. More is refused, never sent. */
export const R2_PUTS_MAX = 200;
/** The bodies' store: one place that writes and reads them, whatever the mode. */
export class BlobBodies implements Bodies {
  readonly mode: BlobMode;
  readonly r2: R2Like | null;
  private log: (m: string) => void;
  constructor(r2: R2Like | null = null, mode: BlobMode = "d1", log: (m: string) => void = (m) => console.error(m)) {
    this.r2 = r2;
    this.log = log;
    this.mode = r2 ? mode : "d1";   // (no binding: today's behaviour, whatever the switch says)
  }
  /** Bodies counted in D1's size (the door's cap): false in r2 mode only. */
  get bodiesInD1() { return this.mode !== "r2"; }
  get readsR2() { return this.r2 !== null; }
  /** The content column a new D1 row gets: the body, or '' when it is in R2 only. */
  d1Content(b: { content: string }) { return this.mode === "r2" ? "" : b.content; }
  /**
   * Writes the bodies to R2 (dual, r2), before the D1 transaction that names them: a committed receipt always has its
   * body. An R2 object never changes (its key is its hash), so a write repeated or left behind by a refused commit is
   * harmless. r2: a failed write throws (the submission is refused, nothing received); dual: logged (D1 has it).
   */
  async put(blobs: { sha256: string; content: string }[]) {
    if (this.mode === "d1" || !this.r2 || !blobs.length) return;
    const seen = new Set<string>();
    const todo = blobs.filter((b) => !seen.has(b.sha256) && (seen.add(b.sha256), true));
    try {
      // (a cap on this request's subrequests: never more than R2_PUTS_MAX writes, the door never sends more files)
      if (todo.length > R2_PUTS_MAX) throw new Error(`submitblobs: ${todo.length} bodies in one request, over R2_PUTS_MAX (${R2_PUTS_MAX})`);
      await pool(todo, 8, async (b) => {
        await this.r2!.put(blobKey(b.sha256), b.content, { httpMetadata: { contentType: "text/plain; charset=utf-8" }, sha256: b.sha256 });
      });
    } catch (e) {
      if (this.mode === "r2") throw e;
      this.log(`submitblobs: dual write to R2 failed (D1 keeps the bodies): ${String(e)}`);
    }
  }
  /** A body from R2, checked against its hash: null when missing or not matching (logged). */
  private async fromR2(sha256: string): Promise<{ body: string } | { why: "missing" | "mismatch" | "error" }> {
    if (!this.r2) return { why: "missing" };
    let text: string;
    try {
      const o = await this.r2.get(blobKey(sha256));
      if (!o) return { why: "missing" };
      text = await o.text();
    } catch (e) {
      this.log(`submitblobs: R2 read of ${sha256} failed: ${String(e)}`);
      return { why: "error" };
    }
    if ((await sha256hex(text)) !== sha256) {
      this.log(`submitblobs: R2 object ${blobKey(sha256)} does not match its hash: not served`);
      return { why: "mismatch" };
    }
    return { body: text };
  }
  /**
   * The bodies of rows read from D1 (each its sha256 and its content column), in place: every reader of sub_blobs'
   * bodies goes through here. d1, dual: the D1 copy, else R2; r2: R2, else the D1 copy. A body found nowhere (or only a
   * mismatching R2 object): `onMissing` "throw" (BlobUnavailableError; the default) or "skip" (content left null).
   */
  async resolve<T extends { sha256: string; content: string | null }>(rows: T[], onMissing: "throw" | "skip" = "throw", count?: { r2: number }): Promise<T[]> {
    const cache = new Map<string, Promise<string | null>>();
    const one = (sha256: string, d1: string | null) => {
      let p = cache.get(sha256);
      if (!p) {
        p = (async () => {
          if (this.mode !== "r2" && d1 !== null) return d1;
          if (count && this.r2) count.r2++;   // (the caller's subrequest count)
          const r = await this.fromR2(sha256);
          if ("body" in r) return r.body;
          if (d1 !== null) return d1;
          if (onMissing === "throw") throw new BlobUnavailableError(sha256, r.why);
          return null;
        })();
        cache.set(sha256, p);
      }
      return p;
    };
    // (rows of one hash share a read; at most 16 R2 reads at once)
    await pool(rows, 16, async (row) => {
      const d1 = inD1(row) ? (row.content as string) : null;
      if (this.mode !== "r2" && d1 !== null) return;   // (the common case before the switch: no R2 read at all)
      (row as { content: string | null }).content = await one(row.sha256, d1);
    });
    return rows;
  }
}

/** `f` over `items`, at most `n` at once. The first failure stops the other workers too (none starts another item:
 * no more R2 calls once one has failed) and is what pool throws, once every worker has stopped. */
export async function pool<T>(items: T[], n: number, f: (x: T) => Promise<void>) {
  let i = 0, failed = false, first: unknown;
  const run = async () => {
    while (!failed && i < items.length) {
      try { await f(items[i++]); } catch (e) { if (!failed) { failed = true; first = e; } }
    }
  };
  await Promise.all(Array.from({ length: Math.min(n, items.length) }, run));
  if (failed) throw first;
}
