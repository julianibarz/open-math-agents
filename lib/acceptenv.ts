import "server-only";
import { env } from "cloudflare:workers";
import { MAIN_INDEX_MAX_AGE_MS } from "@/lib/mainindex";
import { acceptCreditOn, acceptShadowOn } from "@/lib/acceptshadow";
import { parseReceiptKeys, verifyReceipt, type ReceiptCheck, type ReceiptExpect } from "@/lib/hzreceipt";
import { lanePolicy, parseLaneKeys, type LanePolicy } from "@/lib/acceptlane";
import type { D1Like } from "@/lib/submitstore";

/**
 * The Worker settings of "credit at hz1 acceptance" (lib/acceptshadow.ts). A module of its own, imported by the routes
 * only where an accept setting is needed (app/api/queue, app/api/verdict: lib/acceptshadow.ts acceptEnv), so nothing
 * else changes while every switch is off:
 *   OMA_ACCEPT_SHADOW "1"     the 'accept' action records sub_accept (shadow; declared "0" in cloudflare.config.ts)
 *   OMA_ACCEPT_CREDIT "1"     LIVE: also credited at acceptance (declared "0"; the owner's and Julian's go)
 *   OMA_MIRROR_FINAL_CREDIT "1" Build C: those new live accepts carry provisional credit until mirrored (default "0")
 *   OMA_ACCEPT_KILL "1"       the kill switch: no accept write at all, the mirror's actions refused (declared "0"); the
 *                             same as the D1 row sub_meta 'accept_kill' (written by a runner re-check mismatch)
 *   OMA_HZ1_RECEIPT_KEYS      JSON key_id -> base64 raw Ed25519 public key (declared "{}"; a production key's id must be
 *                             the first 16 hex digits of its sha256: lib/hzreceipt.ts parseReceiptKeys)
 *   OMA_HZ1_RECEIPT_TEST "1"  the test keys (hz1-test*) are verified too: shadow only, never credited (not declared: off)
 * The PR intake ledger (merger_handoff.pr_ingest_pending, the writer Postgres) is not reachable from the Worker (no
 * binding, no Postgres driver in the lockfile): the accept reads its D1 copy instead (pr_ledger_c9_rows,
 * pr_ledger_c9_head, filled by the queue's 'pr_ledger_put', contract 12: lib/acceptshadow.ts), in its own transaction:
 * unknown ('pr_ledger_unknown') unless seeded, no generation in flight, fresh (60 min), through the receipt's time, the
 * receipt received at or after the last seed's coverage start (from_at, set) and the site's main usable (30 min).
 */
export function acceptCreditLive(): boolean {
  const e = env as unknown as { OMA_ACCEPT_CREDIT?: unknown; OMA_MIRROR_FINAL_CREDIT?: unknown };
  return acceptCreditOn(e.OMA_ACCEPT_CREDIT) &&
    (!acceptCreditOn(e.OMA_MIRROR_FINAL_CREDIT) || mirrorFinalCreditOn());
}
let mirrorRefusalLogged = false;
/** Deployment assertion: F sets MAIN_WRITER only after fencing every other main writer.
 * A Worker cannot inspect repository write permissions. Missing/ambiguous configuration
 * refuses C and live acceptance credit, preserving legacy landing credit. Check at startup and again on each use. */
export function mirrorFinalCreditOn(): boolean {
  const e = env as unknown as { OMA_MIRROR_FINAL_CREDIT?: unknown; OMA_PUBLISHER_MIRROR?: unknown; OMA_MAIN_WRITER?: unknown };
  if (!acceptCreditOn(e.OMA_MIRROR_FINAL_CREDIT)) return false;
  if (acceptCreditOn(e.OMA_PUBLISHER_MIRROR) && String(e.OMA_MAIN_WRITER ?? "").trim() === "sole-publisher") return true;
  if (!mirrorRefusalLogged) {
    console.error("OMA_MIRROR_FINAL_CREDIT refused: requires OMA_PUBLISHER_MIRROR=1 and OMA_MAIN_WRITER=sole-publisher; live acceptance credit disabled");
    mirrorRefusalLogged = true;
  }
  return false;
}
mirrorFinalCreditOn();
export function acceptKillEnv(): boolean {
  return acceptShadowOn((env as unknown as { OMA_ACCEPT_KILL?: unknown }).OMA_ACCEPT_KILL);
}
// (lib/submitenv.ts mainIndexMaxAgeMs: the door's freshness window, CLAMPED to lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS, 30
// min: r3 review P2, the Worker's setting accepted up to 24 h, so a credit at acceptance could be judged against an index of
// main a day old; the door may keep a longer window, the accept never uses one)
function maxAgeMs(): number {
  const v = Number(String((env as unknown as { MAIN_INDEX_MAX_AGE_MS?: unknown }).MAIN_INDEX_MAX_AGE_MS ?? "").trim() || NaN);
  return Number.isSafeInteger(v) && v > 0 ? Math.min(v, MAIN_INDEX_MAX_AGE_MS) : MAIN_INDEX_MAX_AGE_MS;
}
let receiptKeys: { src: string; keys: Promise<Map<string, Uint8Array>> } | null = null;
export type AcceptEnv = {
  db: D1Like; maxAgeMs: number; credit: boolean; kill: boolean; mirrorFinal?: boolean;
  verify: (rc: unknown, expect: ReceiptExpect, now: Date) => Promise<ReceiptCheck>;
};
/**
 * The holds of receipts credited at acceptance (lib/acceptholds.ts): the D1 binding and the two switches, whatever
 * OMA_ACCEPT_SHADOW says (review P1-3: the documented rollback, CREDIT 0, KILL 1, SHADOW 0, made acceptShadowEnv null
 * and dropped every hold of an accepted file not mirrored yet). Null only without the binding.
 */
export function acceptHoldsEnv(): { db: D1Like; credit: boolean; kill: boolean } | null {
  const e = env as unknown as { SUBMISSIONS?: D1Like };
  return e.SUBMISSIONS ? { db: e.SUBMISSIONS, credit: acceptCreditLive(), kill: acceptKillEnv() } : null;
}
/** Build C can drain existing receipts with intake/shadow off; kill still blocks finalization. */
export function acceptMirrorEnv(): Omit<AcceptEnv, "verify"> | null {
  const holds = acceptHoldsEnv(), mirrorFinal = mirrorFinalCreditOn();
  return mirrorFinal ? (holds ? { ...holds, mirrorFinal, maxAgeMs: maxAgeMs() } : null) : acceptShadowEnv();
}
/** On with explicit shadow or permitted live acceptance credit and a D1 binding; else null (the action: 404). */
export function acceptShadowEnv(): AcceptEnv | null {
  const e = env as unknown as { OMA_ACCEPT_SHADOW?: unknown; OMA_ACCEPT_CREDIT?: unknown; OMA_HZ1_RECEIPT_KEYS?: unknown; OMA_HZ1_RECEIPT_TEST?: unknown; SUBMISSIONS?: D1Like };
  const credit = acceptCreditLive();
  if (!(acceptShadowOn(e.OMA_ACCEPT_SHADOW) || credit) || !e.SUBMISSIONS) return null;
  const allowTest = String(e.OMA_HZ1_RECEIPT_TEST ?? "").trim() === "1";
  const src = `${allowTest ? 1 : 0}|${typeof e.OMA_HZ1_RECEIPT_KEYS === "string" ? e.OMA_HZ1_RECEIPT_KEYS : ""}`;
  if (!receiptKeys || receiptKeys.src !== src) receiptKeys = { src, keys: parseReceiptKeys(e.OMA_HZ1_RECEIPT_KEYS ?? "{}", { allowTest }) };
  const keys = receiptKeys.keys;
  return { db: e.SUBMISSIONS, maxAgeMs: maxAgeMs(), credit, kill: acceptKillEnv(), mirrorFinal: mirrorFinalCreditOn(),
    verify: async (rc, expect, now) => verifyReceipt(rc, await keys, expect, now) };
}

let laneKeys: { src: string; keys: Map<string, Uint8Array> } | null = null;
/**
 * The accept lane's credential (lib/acceptlane.ts; DRAFT, off by default): the Worker SECRET OMA_ACCEPT_LANE_KEYS (JSON
 * key name -> sha256 hex of the bearer token; set with `wrangler secret put`, never declared in cloudflare.config.ts, so a
 * deploy keeps it) and the variables OMA_ACCEPT_LANE_MAX_FILES (live claim cap, default 200),
 * OMA_ACCEPT_LANE_SHADOW_FILES (shadow claim cap, default 20, at most 50), OMA_ACCEPT_LANE_REJECT ("0": the lane may not
 * report rejections even in live; otherwise it may, in live only) and OMA_ACCEPT_LANE_RPM (requests a minute per key,
 * default 30).
 * null while no key is configured: every bearer token is then refused with today's 401.
 */
export function acceptLaneEnv(): { keys: Map<string, Uint8Array>; policy: LanePolicy; db: D1Like | null } | null {
  const e = env as unknown as { SUBMISSIONS?: D1Like; OMA_ACCEPT_LANE_KEYS?: unknown; OMA_ACCEPT_LANE_MAX_FILES?: unknown; OMA_ACCEPT_LANE_REJECT?: unknown; OMA_ACCEPT_LANE_RPM?: unknown; OMA_ACCEPT_LANE_SHADOW_FILES?: unknown };
  const src = typeof e.OMA_ACCEPT_LANE_KEYS === "string" ? e.OMA_ACCEPT_LANE_KEYS : "";
  if (!laneKeys || laneKeys.src !== src) laneKeys = { src, keys: parseLaneKeys(src || "{}") };
  if (!laneKeys.keys.size) return null;
  return { keys: laneKeys.keys, policy: lanePolicy(e.OMA_ACCEPT_LANE_MAX_FILES, e.OMA_ACCEPT_LANE_REJECT, e.OMA_ACCEPT_LANE_RPM, e.OMA_ACCEPT_LANE_SHADOW_FILES),
    db: e.SUBMISSIONS ?? null };
}
