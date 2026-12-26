import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import { escrowStoreFrom } from "@/lib/ledgercore";
import { statementHoldFrom, statementHoldMap, type HoldMap, type StatementHolds } from "@/lib/statementholdcore";

/** The Worker's two hold switches, apart from lib/ledger.ts so that the readers of the stored tables (lib/profileslicekv.ts,
 * lib/tablesmake.ts) need not load the ledger and the catalogue. */
/** OMA_STATEMENT_HOLD_FROM (lib/statementholdcore.ts): statement -> hold start; empty (off) unless the Worker sets an ISO date. */
// (the build's list, data/gen/statement_holds.json, is loaded only while the switch is on: off, nothing is read. A
// "r"/"e" hold is one episode per statement, kept in D1 (the SUBMISSIONS database, table stmt_hold: one row per
// statement, written in one transaction, so every isolate reads the same start): it starts when a deploy carrying it is
// first served, plus STATE_MARGIN_MS for the deploy before to stop serving, and stays while deploys carry the same state
// (key). A newer deploy (a later `built`) that no longer holds the statement marks it released (key NULL), so a later
// hold is a new episode with a new start, never the old one: nothing paid meanwhile is held again. An older deploy never
// overwrites a newer one's row. A failed read throws: callers keep what they had (getWorld fails as a failed ledger read
// does). Without the binding (tests, local builds): the build's time. A missing list fails closed.)
let STATEMENT_HOLDS: { from: number; map: HoldMap } | null = null;
const STATE_MARGIN_MS = 10 * 60_000;
type D1 = { prepare(sql: string): { bind(...a: unknown[]): unknown }; batch(stmts: unknown[]): Promise<{ results?: unknown[] }[]> };
export const STMT_HOLD_SCHEMA = "CREATE TABLE IF NOT EXISTS stmt_hold (id TEXT PRIMARY KEY, key TEXT, start INTEGER, built INTEGER NOT NULL)";
export async function holdEpisodes(db: D1, held: [string, string][], built: number, now: number): Promise<Map<string, number>> {
  const ids = JSON.stringify(held), start = Math.ceil((now + STATE_MARGIN_MS) / 60_000) * 60_000;
  const res = await db.batch([
    db.prepare(STMT_HOLD_SCHEMA).bind(),
    db.prepare(`INSERT INTO stmt_hold (id, key, start, built)
      SELECT json_extract(j.value, '$[0]'), json_extract(j.value, '$[1]'), ?2, ?3 FROM json_each(?1) j WHERE true
      ON CONFLICT (id) DO UPDATE SET start = CASE WHEN stmt_hold.key IS excluded.key THEN stmt_hold.start ELSE excluded.start END,
        key = excluded.key, built = excluded.built WHERE excluded.built > stmt_hold.built`).bind(ids, start, built),
    db.prepare(`UPDATE stmt_hold SET key = NULL, start = NULL, built = ?2 WHERE built < ?2 AND key IS NOT NULL
      AND id NOT IN (SELECT json_extract(value, '$[0]') FROM json_each(?1))`).bind(ids, built),
    db.prepare(`SELECT id, key, start FROM stmt_hold WHERE id IN (SELECT json_extract(value, '$[0]') FROM json_each(?1))`).bind(ids),
  ]);
  const out = new Map<string, number>();
  // (released by a newer deploy: no start, so not held here either)
  for (const r of (res.at(-1)?.results ?? []) as { id: string; key: string | null; start: number | null }[]) out.set(r.id, r.key !== null && r.start !== null ? Number(r.start) : NaN);
  return out;
}
export const statementHoldsFromEnv = async (): Promise<HoldMap> => {
  let from = NaN;
  try { from = statementHoldFrom((cfEnv as unknown as { OMA_STATEMENT_HOLD_FROM?: unknown } | undefined)?.OMA_STATEMENT_HOLD_FROM); } catch { /* off */ }
  if (STATEMENT_HOLDS && Object.is(STATEMENT_HOLDS.from, from)) return STATEMENT_HOLDS.map;
  let data: StatementHolds | null = null;
  const byKey = new Map<string, number>();
  if (Number.isFinite(from)) {
    try { data = ((await import("@/data/gen/statement_holds.json")) as { default: StatementHolds }).default; } catch (e) { console.error("statement holds", e); }
    const held = Object.entries(data?.s ?? {}).filter(([id, [, k, key]]) => id.startsWith("mo-") && (k === "r" || k === "e") && key).map(([id, [, , key]]) => [id, key!] as [string, string]);
    const db = (() => { try { return (cfEnv as unknown as { SUBMISSIONS?: D1 }).SUBMISSIONS ?? null; } catch { return null; } })();
    const built = data ? Date.parse(data.built) : NaN;
    if (db && Number.isFinite(built)) { // (with no hold too: it marks the released ones)
      const starts = await holdEpisodes(db, held, built, Date.now()); // (throws on failure: nothing kept, nothing served from it)
      for (const [id, key] of held) byKey.set(key, starts.get(id) ?? NaN);
    }
  }
  const map = statementHoldMap(data, from, (key, built) => byKey.get(key) ?? built);
  STATEMENT_HOLDS = { from, map };
  return map;
};
/** Whether either hold switch is on (OMA_ESCROW_STORE_FROM, OMA_STATEMENT_HOLD_FROM): then no visitor path shows a total
 * made without the holds or from a failed read of them (lib/db.ts withLedger answers an error or its last good base). */
export const holdSwitchOn = (): boolean => {
  let from = NaN;
  try { from = statementHoldFrom((cfEnv as unknown as { OMA_STATEMENT_HOLD_FROM?: unknown } | undefined)?.OMA_STATEMENT_HOLD_FROM); } catch { /* off */ }
  return Number.isFinite(from) || Number.isFinite(escrowStoreFromEnv());
};
/** OMA_ESCROW_STORE_FROM (lib/ledgercore.ts escrowStoreFrom): NaN, off, unless the Worker sets an ISO date. */
export const escrowStoreFromEnv = () => {
  try { return escrowStoreFrom((cfEnv as unknown as { OMA_ESCROW_STORE_FROM?: unknown } | undefined)?.OMA_ESCROW_STORE_FROM); } catch { return NaN; }
};

