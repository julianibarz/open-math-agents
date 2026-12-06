/**
 * The queue's purge after a main sync (POST /api/queue {action: "main_sync"}, app/api/queue/route.ts): once the store
 * has taken the last chunk of a sync (mainSync "ok", no more chunks to come: lib/mainindex.ts mainSyncAction's `after`),
 * queued receipts that can no longer land are rejected before any claim (lib/submitstore.ts purgeDead: their path on
 * main, or a proof not shorter than main's). A bounded number a sync; the rest at the next. FAIL OPEN: a purge that
 * fails (D1 busy, main_files unreadable) leaves the queue as it was and never fails the sync; the batch job checks
 * everything it claims anyway.
 *
 * Only while the site is live and its receipt log whole (`gate`: submitLive, the restore guard open, D1's last receipt
 * at or past the high-water mark): after a restore of D1, receipts that landed after the snapshot read as queued again,
 * and must be left to the batch job's "landed earlier". A gate that is closed, or that cannot be read: no purge (null).
 *
 * The rule is injected (lib/mainindex.ts normLen and isShorter, the length and the comparison tools/prooflen.py makes,
 * and MAIN_GEN_GUARD, the condition every write carries) so this file depends on nothing but the store's types. The
 * route's main_sync case:
 *   mainSyncAction(store, b, now, (r) => purgeAfterSync(store, { commit: r.commit, paths: r.base === null ? [] : r.added.map((a) => a.path) },
 *     now, { normLen, isShorter, guard: MAIN_GEN_GUARD }, gate))
 * which answers `purged` with the rest. (A full load, base null, names no paths: the window sweep alone, bounded.)
 */
import type { PurgeResult, QueueStore, RestoreGuard, SeqMark, SubmitStore } from "@/lib/submitcore";

/** At most this many rejections, this many candidates read (paths and window together), this many bytes of proof
 * bodies a call and this many a read (D1: one transaction for the writes; the Worker's memory for the reads). */
export const PURGE_LIMIT = 200, PURGE_SCAN = 2000, PURGE_MAX_BYTES = 8_000_000, PURGE_BATCH_BYTES = 2_000_000;

export async function purgeAfterSync(
  store: QueueStore, sync: { commit: string; paths: string[] }, now: Date,
  rule: { normLen: (src: string) => number; isShorter: (cur: number, next: number) => boolean; guard: string },
  gate: () => Promise<boolean> = async () => false,
): Promise<PurgeResult | { error: string } | null> {
  if (!store.purgeDead) return null;
  try { if (!(await gate())) return null; } catch { return null; }   // (fail safe: no purge)
  try {
    return await store.purgeDead(now, {
      normLen: rule.normLen, shorter: rule.isShorter, guard: rule.guard, commit: sync.commit, paths: sync.paths,
      limit: PURGE_LIMIT, scan: PURGE_SCAN, maxBytes: PURGE_MAX_BYTES, batchBytes: PURGE_BATCH_BYTES,
    });
  } catch (e) {
    return { error: String(e instanceof Error ? e.message : e).slice(0, 200) };
  }
}

/**
 * The purge's gate (the route's, injected for the same reason as the rule): true only when the site is live, the
 * restore guard is open (lib/submitcore.ts restoreGate answers null) and D1's last receipt is at or past the receipt
 * log's high-water mark (submitSeqMark). Any read that throws: false.
 */
export function purgeGate(d: {
  store: Pick<SubmitStore, "head" | "receiptHash">; live: () => Promise<boolean>; guard: () => Promise<RestoreGuard>; seqMark: SeqMark;
  restoreGate: (store: Pick<SubmitStore, "head" | "receiptHash">, guard?: RestoreGuard) => Promise<unknown>;
}): () => Promise<boolean> {
  return async () => {
    try {
      if (!(await d.live())) return false;
      if (await d.restoreGate(d.store, await d.guard())) return false;
      const floor = Number(await d.seqMark.floor()) || 0;
      return !(floor && (await d.store.head()).seq < floor);
    } catch {
      return false;
    }
  };
}
