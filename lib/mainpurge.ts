/**
 * The queue's purge after a main sync (POST /api/queue {action: "main_sync"}, app/api/queue/route.ts): once the store
 * has taken the last chunk of a sync (mainSync "ok", no more chunks to come: lib/mainindex.ts mainSyncAction's `after`),
 * queued receipts that can no longer land are rejected before any claim (lib/submitstore.ts purgeDead: their path on
 * main, or a proof not shorter than main's). A bounded number a sync; the rest at the next. FAIL OPEN: a purge that
 * fails (D1 busy, main_files unreadable) leaves the queue as it was and never fails the sync; the batch job checks
 * everything it claims anyway.
 *
 * The rule is injected (lib/mainindex.ts normLen and isShorter, the length and the comparison tools/prooflen.py makes) so
 * this file depends on nothing but the store's types. The route's main_sync case:
 *   mainSyncAction(store, b, now, (r) => purgeAfterSync(store, { commit: r.commit, paths: r.added.map((a) => a.path) }, now, { normLen, isShorter }))
 * which answers `purged` with the rest.
 */
import type { PurgeResult, QueueStore } from "@/lib/submitcore";

/** At most this many rejections, and a window of this many queued receipts read, per sync (D1: one transaction). */
export const PURGE_LIMIT = 200, PURGE_SCAN = 2000;

export async function purgeAfterSync(
  store: QueueStore, sync: { commit: string; paths: string[] }, now: Date,
  rule: { normLen: (src: string) => number; isShorter: (cur: number, next: number) => boolean },
): Promise<PurgeResult | { error: string } | null> {
  if (!store.purgeDead) return null;
  try {
    return await store.purgeDead(now, { normLen: rule.normLen, shorter: rule.isShorter, commit: sync.commit, paths: sync.paths, limit: PURGE_LIMIT, scan: PURGE_SCAN });
  } catch (e) {
    return { error: String(e instanceof Error ? e.message : e).slice(0, 200) };
  }
}
