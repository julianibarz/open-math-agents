/**
 * OMA_STATEMENT_HOLD_FROM (an ISO date; unset or invalid: off, every answer as before). For a MathOverflow statement
 * (mo-*) first on main on or after that day, the points of proofs and disproofs of it and of the steps under it are held
 * until the statement counts as read against its source (lib/reading.ts enough), on top of the step escrow. The date
 * must be later than the deploy that sets it, and is never moved earlier.
 * The build (scripts/statement_holds.mjs) writes data/gen/statement_holds.json: `built` (the build's time), `known` (every
 * mo-* statement it had, space-separated) and per statement still to be read [first day on main or null, kind, key].
 * Kinds: "u" never read and "f" flagged before any reading: held from the switch's date; "r" read once, then no longer
 * counted (a second reader asked, a prize set, a flag) and "e" read, then edited: held only for proofs merged from when
 * the first deploy that carried that state served it (lib/ledger.ts, kept in KV under the key, which stays the same while
 * the statement stays held), never earlier: a proof paid before is never held again. A statement the history does not
 * list yet came after it: held whatever the date. A mo-* statement the build did not know (merged after the commit it
 * read, `treeAt`) is held from max(date, treeAt). Missing or broken data: every mo-* statement is held from the date
 * (fails closed). No imports: also for the tests.
 */
export type StatementHolds = { v: 2; ok?: boolean; upTo: string; built: string; treeAt?: string; known: string; s: Record<string, [string | null, "u" | "f" | "r" | "e", string | null]> };
/** Statement -> hold start (ms); "*": the start for a mo-* statement not in `known`. */
export type HoldMap = ReadonlyMap<string, number> & { known?: ReadonlySet<string> };

export function statementHoldFrom(v: unknown): number {
  if (typeof v !== "string" || !/^\d{4}-\d{2}-\d{2}(T[0-9:.]+Z)?$/.test(v.trim())) return NaN;
  return Date.parse(v.trim());
}

/** The build's data, for a switch date `from` (NaN: off, an empty map). seen(key, built): when a "r"/"e" state was first
 * served (ms; lib/ledger.ts keeps it in KV); without it, `built`. Missing or broken data: everything held from `from`. */
export function statementHoldMap(data: StatementHolds | null | undefined, from: number, seen: (key: string, built: number) => number = (_k, b) => b): HoldMap {
  const out = new Map<string, number>() as Map<string, number> & { known?: Set<string> };
  if (!Number.isFinite(from)) return out;
  const built = data ? Date.parse(data.built) : NaN;
  if (!data || data.v !== 2 || data.ok === false || !data.s || typeof data.known !== "string" || !Number.isFinite(built)) {
    out.set("*", from);
    out.known = new Set();
    return out;
  }
  out.known = new Set(data.known.split(" ").filter(Boolean));
  const tree = data.treeAt ? Date.parse(data.treeAt) : built;
  out.set("*", Math.max(from, Number.isFinite(tree) ? Math.min(tree, built) : built));
  for (const [id, [first, kind, key]] of Object.entries(data.s)) {
    if (!id.startsWith("mo-")) continue;
    const day = first ? Date.parse(`${first}T00:00:00Z`) : Infinity;
    if (Number.isNaN(day) || day < from) continue;
    const at = kind === "r" || kind === "e" ? (key ? seen(key, built) : built) : from;
    if (Number.isFinite(at)) out.set(id, Math.max(from, at));
  }
  return out;
}

/** When the statement hold starts for a problem or step id (ms), or undefined: not held by it. */
export function holdStart(map: HoldMap, id: string): number | undefined {
  if (!map.size) return undefined;
  const st = statementOf(id);
  const at = map.get(st);
  if (at !== undefined || st === "*") return at;
  return st.startsWith("mo-") && map.known && !map.known.has(st) ? map.get("*") : undefined;
}

/** The statement hold alone, as a held predicate (null: nothing held). `why` as World["held"]'s. */
export function statementHeld(map: HoldMap) {
  if (!map.size) return null;
  const held = (s: { problem_id: string; created_at: string }) => { const from = holdStart(map, s.problem_id); return from !== undefined && Date.parse(s.created_at) >= from; };
  return Object.assign(held, { why: (s: { problem_id: string; created_at: string }) => (held(s) ? "statement" as const : null) });
}

/** The escrow table's rows of a hold map (lib/ledgercore.ts EscrowRow): ["@<id>", ms], and ["@*", ms, known]. */
export function holdRows(map: HoldMap): ([string, number] | [string, number, string])[] {
  const rows: ([string, number] | [string, number, string])[] = [];
  for (const [id, at] of map) if (id !== "*") rows.push([`@${id}`, at]);
  if (map.has("*")) rows.push(["@*", map.get("*")!, [...(map.known ?? [])].join(" ")]);
  return rows;
}
/** The hold map of such rows (null: none among them). */
export function holdMapOf(rows: readonly unknown[][]): HoldMap | null {
  const out = new Map<string, number>() as Map<string, number> & { known?: Set<string> };
  for (const r of rows) {
    if (typeof r[0] !== "string" || !r[0].startsWith("@") || typeof r[1] !== "number") continue;
    if (r[0] === "@*") { out.set("*", r[1]); out.known = new Set(String(r[2] ?? "").split(" ").filter(Boolean)); }
    else out.set(r[0].slice(1), r[1]);
  }
  return out.size ? out : null;
}

/** The statement a problem or step id belongs to (a step's reduction target, up through nested steps). */
export function statementOf(id: string): string {
  for (let m; (m = /^(.+)\.R(\d{1,2})\.H([1-4])$/.exec(id)); ) id = m[1];
  return id;
}
