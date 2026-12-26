/**
 * OMA_ESCROW_STORE_FROM's frozen list (content/escrow_store_frozen.json, made once by tools/escrow_store_frozen.py at
 * the switch's date and never edited): the reductions registered in the store and not in the ledger at that date. For a
 * step proof merged before the date, a listed reduction is never the ledger's (lib/ledgercore.ts computeWorld
 * storeFrozen), so a ledger line added later with an old merge time changes no total. Pure: no imports, no state.
 */
export type FrozenList = { from?: unknown; ids?: unknown };

/** The list's ids for a switch date (ms); null when the switch is on and the list is missing, empty, malformed or made
 * for another date (the build fails, scripts/build_data.mjs; the Worker builds no world from it). Off: an empty set. */
export function frozenIds(list: FrozenList | null | undefined, storeFrom: number): Set<string> | null {
  if (!Number.isFinite(storeFrom)) return new Set();
  const from = typeof list?.from === "string" ? Date.parse(list.from) : NaN;
  const ids = list?.ids;
  if (from !== storeFrom || !Array.isArray(ids) || !ids.length) return null;
  if (!ids.every((x) => typeof x === "string" && /^.+\.R\d{1,2}$/.test(x))) return null;
  return new Set(ids as string[]);
}
