/**
 * The queue's purge after a main sync (POST /api/queue {action: "main_sync"}, app/api/queue/route.ts): once the store
 * has taken the last chunk of a sync (mainSync "ok", no more chunks to come: lib/mainindex.ts mainSyncAction's `after`),
 * queued receipts that can no longer land are rejected before any claim (lib/submitstore.ts purgeDead: their path on
 * main, or a proof not shorter than main's). A bounded number a sync; the rest at the next. FAIL OPEN: a purge that
 * fails (D1 busy, main_files unreadable) leaves the queue as it was and never fails the sync; the batch job checks
 * everything it claims anyway.
 *
 * Only while the site is live and its receipt log whole (`gate`: the live switch, the restore guard open, D1's last
 * receipt at or past the high-water mark, each read afresh by a strict reader that tells "read, absent" from "could not
 * be read": submitLiveStrict, submitRestoreGuardStrict, submitSeqMark.strictFloor): after a restore of D1, receipts that
 * landed after the snapshot read as queued again, and must be left to the batch job's "landed earlier". A gate that is
 * closed, or that cannot be read: no purge (null).
 *
 * Only on a recent index, and only receipts received by the time main was observed: the snapshot must be at most
 * PURGE_MAX_AGE_MS old (or the operator's MAIN_INDEX_MAX_AGE_MS if shorter), and a receipt received after its
 * observedAt is never judged on it (main may have moved since: a path removed or a proof lengthened would make that
 * receipt valid). What remains, a path on main when observed and reverted later, for a receipt received before the
 * observation, is the judgement the batch job itself makes on the main it fetched.
 *
 * The rule is injected (lib/mainindex.ts normLen and isShorter, the length and the comparison tools/prooflen.py makes,
 * and MAIN_GEN_GUARD, the condition every write carries) so this file depends on nothing but the store's types. The
 * route's main_sync case:
 *   mainSyncAction(store, b, now, (r) => purgeAfterSync(store, { commit: r.commit, paths: r.base === null ? [] : r.added.map((a) => a.path) },
 *     now, { normLen, isShorter, guard: MAIN_GEN_GUARD, maxAgeMs: mainIndexMaxAgeMs() }, gate))
 * which answers `purged` with the rest. (A full load, base null, names no paths: the window sweep alone, bounded.)
 */
import type { PurgeResult, QueueStore, RestoreGuard, SeqMark, SubmitStore } from "@/lib/submitcore";

/** At most this many rejections, this many candidates read (paths and window together), this many bytes of proof
 * bodies a call and this many a read (D1: one transaction for the writes; the Worker's memory for the reads). */
export const PURGE_LIMIT = 200, PURGE_SCAN = 2000, PURGE_MAX_BYTES = 8_000_000, PURGE_BATCH_BYTES = 2_000_000;
/** The oldest index (from main's observation) the purge acts on. */
export const PURGE_MAX_AGE_MS = 5 * 60_000;
/** The purge's freshness: PURGE_MAX_AGE_MS, or the operator's MAIN_INDEX_MAX_AGE_MS (lib/submitenv.ts) when shorter. */
export function purgeMaxAgeMs(override?: number): number {
  return typeof override === "number" && Number.isFinite(override) && override > 0 ? Math.min(override, PURGE_MAX_AGE_MS) : PURGE_MAX_AGE_MS;
}

export async function purgeAfterSync(
  store: QueueStore, sync: { commit: string; paths: string[] }, now: Date,
  rule: { normLen: (src: string) => number; isShorter: (cur: number, next: number) => boolean; guard: string; maxAgeMs?: number },
  gate: () => Promise<boolean> = async () => false,
): Promise<PurgeResult | { error: string } | null> {
  if (!store.purgeDead) return null;
  try { if (!(await gate())) return null; } catch { return null; }   // (fail safe: no purge)
  try {
    return await store.purgeDead(now, {
      normLen: rule.normLen, shorter: rule.isShorter, guard: rule.guard, commit: sync.commit, paths: sync.paths,
      limit: PURGE_LIMIT, scan: PURGE_SCAN, maxBytes: PURGE_MAX_BYTES, batchBytes: PURGE_BATCH_BYTES, maxAgeMs: purgeMaxAgeMs(rule.maxAgeMs),
    });
  } catch (e) {
    return { error: String(e instanceof Error ? e.message : e).slice(0, 200) };
  }
}

/**
 * The purge's gate (the route's, injected for the same reason as the rule): true only when the live switch reads true,
 * the restore guard reads open (lib/submitcore.ts restoreGate answers null; an unreadable guard is closed) and D1's last
 * receipt is at or past the receipt log's high-water mark. Strict readers only (lib/submitenv.ts submitLiveStrict,
 * submitRestoreGuardStrict, submitSeqMark.strictFloor): each answers what KV holds now, null when it cannot be read; a
 * reader that answers null, anything but a whole number for the mark, a mark without strictFloor, or a read that throws:
 * false.
 */
export function purgeGate(d: {
  store: Pick<SubmitStore, "head" | "receiptHash">; live: () => Promise<boolean | null>; guard: () => Promise<RestoreGuard>; seqMark: SeqMark;
  restoreGate: (store: Pick<SubmitStore, "head" | "receiptHash">, guard?: RestoreGuard) => Promise<unknown>;
}): () => Promise<boolean> {
  return async () => {
    try {
      if ((await d.live()) !== true) return false;
      const guard = await d.guard();
      if (!guard || guard.unreadable) return false;
      if (await d.restoreGate(d.store, guard)) return false;
      if (typeof d.seqMark.strictFloor !== "function") return false;
      const floor = await d.seqMark.strictFloor();
      if (typeof floor !== "number" || !Number.isSafeInteger(floor) || floor < 0) return false;
      return !(floor && (await d.store.head()).seq < floor);
    } catch {
      return false;
    }
  };
}
