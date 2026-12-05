/**
 * The site's index of main (submit-time dedupe): every statements/, reductions/ and proofs/ *.lean file on main, with its
 * git blob id, its length for the shortest-proof rule (normLen, below) and when it reached main. The batch job keeps it
 * (tools/main_sync.sh, run by tools/site_batch.sh after each fetch of main) through POST /api/queue {action:
 * "main_sync"} (mainSyncAction); the store keeps it in D1 (lib/submitstore.ts main_files, main_sync).
 *
 * FAIL OPEN: the index only ever lets the site refuse, hold or purge a file it is SURE about. Absent, half-written (a
 * sync in progress), stale (older than MAIN_INDEX_MAX_AGE_MS: the job stopped syncing) or unreadable, there is no index
 * (freshMainIndex is null) and the site behaves as it did without one; a path the index does not hold is not on main as
 * far as the site knows, and the batch job, which keeps all its own checks, decides. A missing normLen (the job could not
 * read the file's bytes) decides nothing either.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** An index older than this is not used (the Worker's MAIN_INDEX_MAX_AGE_MS overrides it). */
export const MAIN_INDEX_MAX_AGE_MS = 30 * 60_000;
/** Entries (added and removed together) in one main_sync call: a full load (~106,000 files) is sent in chunks. */
export const MAIN_SYNC_MAX = 2000;
/** A sync left half-written (a job that died between chunks) for this long may be replaced by a full load. */
export const MAIN_SYNC_STALE_MS = 15 * 60_000;
/** The paths the index holds: lib/submitcore.ts PATH_SHAPE_RE (not imported: this module stays importable alone). */
export const MAIN_PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]+\.lean$/;
const SHA1_RE = /^[0-9a-f]{40}$/;

/** A file on main: its blob id, its normLen (null: not known) and when it first reached main (ISO). */
export type MainFile = { blob: string; normLen: number | null; addedAt: string };
export type MainEntry = { path: string } & MainFile;
/** The index as recorded: the commit of main it describes, and when that was last confirmed (any sync, even empty). */
export type MainIndex = { commit: string; syncedAt: string };
/** The recorded state, for the job: a complete index (commit, '' while none) and a sync in progress (pending). */
export type MainSyncState = { commit: string | null; syncedAt: string | null; pending: string | null; pendingAt: string | null };
export type MainSyncOpts = { reset?: boolean; more?: boolean };

/** What reads the index (the door, the claim). Optional on lib/submitcore.ts SubmitStore: a store without it has none. */
export interface MainIndexReader {
  /** The complete index (null: none yet, or a full load in progress); also while a delta is in progress, see pending. */
  mainIndex(): Promise<(MainIndex & { pending?: string }) | null>;
  /** The files of these paths that the index holds (any path it does not hold is left out). */
  mainFiles(paths: string[]): Promise<Map<string, MainFile>>;
}
export interface MainIndexStore extends MainIndexReader {
  /**
   * One chunk of a sync from `base` (the commit the site has recorded; null with reset, a full load) to `commit`:
   * `removed` deleted, then `added` written (a path already held keeps its earlier addedAt: a replaced proof keeps the
   * time its path first reached main). reset: the index is emptied first. more: more chunks of this sync follow (the
   * index is not used until the last one, which records `commit` and the time). "base_mismatch" (nothing written) when
   * the site's record is not `base` (or a sync to another commit is in progress): the job reads the state again.
   */
  mainSync(commit: string, base: string | null, added: MainEntry[], removed: string[], now: Date, opts?: MainSyncOpts): Promise<"ok" | "base_mismatch">;
  mainSyncState(): Promise<MainSyncState>;
}

/**
 * The index if it can be used now: complete, no sync in progress, confirmed within maxAgeMs. Null otherwise, or when the
 * store has no index or cannot be read: the caller then does exactly what it did without an index.
 */
export async function freshMainIndex(store: Partial<MainIndexReader> | null | undefined, now: Date, maxAgeMs = MAIN_INDEX_MAX_AGE_MS): Promise<MainIndex | null> {
  if (!store || typeof store.mainIndex !== "function") return null;
  let ix: (MainIndex & { pending?: string }) | null;
  try { ix = await store.mainIndex(); } catch { return null; }
  if (!ix || ix.pending || !ix.commit) return null;
  const at = Date.parse(ix.syncedAt);
  if (!Number.isFinite(at) || !(maxAgeMs > 0)) return null;
  // (a time ahead of now by more than a minute is not believed either: a clock that went back)
  if (now.getTime() - at > maxAgeMs || at - now.getTime() > 60_000) return null;
  return { commit: ix.commit, syncedAt: ix.syncedAt };
}

// --- the shortest-proof length ---------------------------------------------------------------------------------------
// tools/prooflen.py, character for character: the batch job's "already proved: ... A new proof replaces it only if it is
// at least 5% and 20 characters shorter, comments and spaces not counted" (tools/batch_check.sh). Comments (-- to the end
// of the line, /- -/ nested) and all whitespace removed, string literals kept (a comment marker inside one is not a
// comment); the length is in characters (code points, as Python counts them, not UTF-16 units). Python reads the file
// with universal newlines (\r\n and \r are \n: a -- comment ends there) and its \s is Unicode whitespace
// (str.isspace), which is not JavaScript's \s (that has U+FEFF, and lacks U+001C-U+001F and U+0085): the class below
// is Python's, checked over every code point by tests/mainindex.test.mjs.
const PY_SPACE = /[\t\n\v\f\r \x1c-\x1f\x85\xa0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]+/g;
export const MIN_RATIO = 0.95, MIN_CHARS = 20;

/** prooflen.py strip(): the code without comments, and (unless keepWhitespace) without whitespace. */
export function stripLean(src: string, keepWhitespace = false): string {
  src = src.replace(/\r\n?/g, "\n");
  const out: string[] = [];
  const n = src.length;
  let i = 0, depth = 0;
  while (i < n) {
    if (src.startsWith("/-", i)) { depth++; i += 2; continue; }
    if (depth) {
      if (src.startsWith("-/", i)) { depth--; i += 2; } else i++;
      continue;
    }
    if (src.startsWith("--", i)) { const j = src.indexOf("\n", i); i = j < 0 ? n : j; continue; }
    if (src[i] === '"') {
      // (UTF-16 units here, code points in Python: the markers are ASCII, so the same text is kept)
      let j = i + 1;
      while (j < n && src[j] !== '"') j += src[j] === "\\" ? 2 : 1;
      out.push(src.slice(i, j + 1)); i = j + 1; continue;
    }
    out.push(src[i]); i++;
  }
  const code = out.join("");
  return keepWhitespace ? code : code.replace(PY_SPACE, "");
}
/** The length the shortest-proof rule compares (prooflen.py length): code points of stripLean(src). */
export function normLen(src: string): number {
  let k = 0;
  for (const _ of stripLean(src)) k++;
  return k;
}
/** prooflen.py shorter(): a proof of length `next` replaces one of length `cur` only if 5% and 20 characters shorter. */
export function isShorter(cur: number, next: number): boolean {
  return next <= cur * MIN_RATIO && cur - next >= MIN_CHARS;
}

// --- POST /api/queue {action: "main_sync"} ---------------------------------------------------------------------------
export type MainSyncRequest = { commit: string; base: string | null; added: MainEntry[]; removed: string[]; reset: boolean; more: boolean };

/** Validates a main_sync body: {commit, base, added: [{path, blob, normLen, addedAt}], removed: [path], reset?, more?}. */
export function parseMainSync(b: Record<string, unknown>): MainSyncRequest | { error: string; hint: string } {
  const bad = (hint: string) => ({ error: "bad_request", hint });
  if (typeof b.commit !== "string" || !SHA1_RE.test(b.commit)) return bad("commit: 40 hex");
  if (!(b.base === null || b.base === undefined || (typeof b.base === "string" && SHA1_RE.test(b.base)))) return bad("base: 40 hex or null");
  const base = (b.base as string | null | undefined) ?? null;
  const reset = b.reset === true, more = b.more === true;
  if (reset && base !== null) return bad("reset: base must be null");
  const addedIn = b.added ?? [], removedIn = b.removed ?? [];
  if (!Array.isArray(addedIn) || !Array.isArray(removedIn)) return bad("added, removed: arrays");
  if (addedIn.length + removedIn.length > MAIN_SYNC_MAX) return bad(`at most ${MAIN_SYNC_MAX} entries a call`);
  const added: MainEntry[] = [];
  for (const x of addedIn) {
    const o = x as Record<string, unknown>;
    if (!o || typeof o !== "object" || typeof o.path !== "string" || !MAIN_PATH_RE.test(o.path)) return bad("added[].path: proofs|reductions|statements/<id>.lean");
    if (typeof o.blob !== "string" || !SHA1_RE.test(o.blob)) return bad("added[].blob: 40 hex");
    const nl = o.normLen ?? null;
    if (!(nl === null || (Number.isSafeInteger(nl) && (nl as number) >= 0))) return bad("added[].normLen: a whole number or null");
    const t = typeof o.addedAt === "string" ? Date.parse(o.addedAt) : NaN;
    if (!Number.isFinite(t)) return bad("added[].addedAt: an ISO time");
    added.push({ path: o.path, blob: o.blob, normLen: nl as number | null, addedAt: new Date(t).toISOString() });
  }
  if (!removedIn.every((p) => typeof p === "string" && MAIN_PATH_RE.test(p))) return bad("removed[]: proofs|reductions|statements/<id>.lean");
  return { commit: b.commit, base, added, removed: removedIn as string[], reset, more };
}

/** The answer to a main_sync call: {ok, result: ok|base_mismatch, state} (state: mainSyncState after it). */
export async function mainSyncAction(store: MainIndexStore, b: Record<string, unknown>, now: Date) {
  const r = parseMainSync(b);
  if ("error" in r) return { status: 400, body: r };
  const result = await store.mainSync(r.commit, r.base, r.added, r.removed, now, { reset: r.reset, more: r.more });
  return { status: 200, body: { ok: result === "ok", result, state: await store.mainSyncState() } };
}
