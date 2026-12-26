import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import { escrowStoreFrom } from "@/lib/ledgercore";
import { statementHoldFrom, statementHoldMap, type HoldMap, type StatementHolds } from "@/lib/statementholdcore";

/** The Worker's two hold switches, apart from lib/ledger.ts so that the readers of the stored tables (lib/profileslicekv.ts,
 * lib/tablesmake.ts) need not load the ledger and the catalogue. */
type KV = { get(k: string, o?: { type: "json" | "text"; cacheTtl?: number }): Promise<unknown>; put(k: string, v: string): Promise<void> };
function kv(): KV | null {
  try { return ((cfEnv as unknown as { DESK_KV?: KV }).DESK_KV) ?? null; } catch { return null; }
}

/** OMA_STATEMENT_HOLD_FROM (lib/statementholdcore.ts): statement -> hold start; empty (off) unless the Worker sets an ISO date. */
// (the build's list, data/gen/statement_holds.json, is loaded only while the switch is on: off, nothing is read. A
// "r"/"e" state starts when a deploy that carries it is first served: the time an isolate first meets its key, plus
// STATE_MARGIN_MS for the deploy before to stop serving, rounded up to STATE_ROUND_MS so isolates meeting it about
// together write the same start. Kept in KV, one key per state, written once: a later deploy never moves it. A failed
// KV read writes nothing and keeps nothing in the isolate (the next request asks again). A missing list fails closed.)
let STATEMENT_HOLDS: { from: number; map: HoldMap } | null = null;
const STATEMENT_SEEN = "ledger:v1:stmtseen:", STATE_MARGIN_MS = 10 * 60_000, STATE_ROUND_MS = 15 * 60_000;
export const statementHoldsFromEnv = async (): Promise<HoldMap> => {
  let from = NaN;
  try { from = statementHoldFrom((cfEnv as unknown as { OMA_STATEMENT_HOLD_FROM?: unknown } | undefined)?.OMA_STATEMENT_HOLD_FROM); } catch { /* off */ }
  if (STATEMENT_HOLDS && Object.is(STATEMENT_HOLDS.from, from)) return STATEMENT_HOLDS.map;
  let data: StatementHolds | null = null, failed = false;
  const seen = new Map<string, number>();
  if (Number.isFinite(from)) {
    try { data = ((await import("@/data/gen/statement_holds.json")) as { default: StatementHolds }).default; } catch (e) { console.error("statement holds", e); }
    const keys = [...new Set(Object.values(data?.s ?? {}).filter(([, k, key]) => (k === "r" || k === "e") && key).map(([, , key]) => key!))];
    const store = kv(), now = Math.ceil((Date.now() + STATE_MARGIN_MS) / STATE_ROUND_MS) * STATE_ROUND_MS;
    await Promise.all(keys.map(async (key) => {
      let got: string | null;
      try { got = store ? await store.get(STATEMENT_SEEN + key, { type: "text" }) : null; } catch { failed = true; seen.set(key, now); return; }
      const at = Number(got);
      if (got !== null && Number.isFinite(at) && at > 0) { seen.set(key, at); return; }
      seen.set(key, now);
      if (store) await store.put(STATEMENT_SEEN + key, String(now)).catch(() => { failed = true; });
    }));
  }
  const map = statementHoldMap(data, from, (key, built) => seen.get(key) ?? built);
  if (!failed) STATEMENT_HOLDS = { from, map };
  return map;
};
/** OMA_ESCROW_STORE_FROM (lib/ledgercore.ts escrowStoreFrom): NaN, off, unless the Worker sets an ISO date. */
export const escrowStoreFromEnv = () => {
  try { return escrowStoreFrom((cfEnv as unknown as { OMA_ESCROW_STORE_FROM?: unknown } | undefined)?.OMA_ESCROW_STORE_FROM); } catch { return NaN; }
};

