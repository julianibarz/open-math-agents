/**
 * OMA_STATEMENT_HOLD_FROM (an ISO date; unset or invalid: off, every answer as before). For a MathOverflow statement
 * (mo-*) first on main on or after that day, the points of proofs and disproofs of it and of the steps under it are held
 * until the statement counts as read against its source (lib/reading.ts enough), on top of the step escrow.
 * The build (scripts/statement_holds.mjs) writes data/gen/statement_holds.json: per such statement still to be read,
 * [first day on main or null, kind, the hold's start or null]. Kinds: "u" not read, "f" flagged (kept held: a person
 * decides), "e" read, then edited: held again only for proofs merged after the edit. No imports: also for the tests.
 */
export type StatementHolds = { v: 1; upTo: string; s: Record<string, [string | null, "u" | "f" | "e", string | null]> };

const DAY = 86_400_000;
export function statementHoldFrom(v: unknown): number {
  if (typeof v !== "string" || !/^\d{4}-\d{2}-\d{2}(T[0-9:.]+Z)?$/.test(v.trim())) return NaN;
  return Date.parse(v.trim());
}

/** Statement -> the merge time from which its proofs are held, for a switch date `from` (NaN: off, an empty map). A
 * statement with no first day in the history (it came after upTo) is taken as first on main the day after upTo. */
export function statementHoldMap(data: StatementHolds | null | undefined, from: number): Map<string, number> {
  const out = new Map<string, number>();
  if (!Number.isFinite(from) || !data || data.v !== 1 || !data.s) return out;
  const next = Date.parse(`${data.upTo}T00:00:00Z`) + DAY;
  for (const [id, [first, kind, start]] of Object.entries(data.s)) {
    if (!id.startsWith("mo-")) continue;
    const day = first ? Date.parse(`${first}T00:00:00Z`) : next;
    if (!Number.isFinite(day) || day < from) continue;
    const at = kind === "e" ? Date.parse(String(start)) : from;
    if (Number.isFinite(at)) out.set(id, Math.max(from, at));
  }
  return out;
}

/** The statement a problem or step id belongs to (a step's reduction target, up through nested steps). */
export function statementOf(id: string): string {
  for (let m; (m = /^(.+)\.R(\d{1,2})\.H([1-4])$/.exec(id)); ) id = m[1];
  return id;
}
