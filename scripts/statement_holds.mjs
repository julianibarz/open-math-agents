// data/gen/statement_holds.json (lib/statementholdcore.ts): the MathOverflow statements still to be read against their
// source, for OMA_STATEMENT_HOLD_FROM. Called by scripts/build_data.mjs. Pure: everything comes in as arguments.
import { enough } from "../lib/reading.ts";

const DAY = 86_400_000;
const dayAfter = (d) => new Date(Date.parse(`${d}T00:00:00Z`) + DAY).toISOString();

/**
 * ids: the mo-* problems with a Lean statement here. blob(id): the statement's Git blob, or null when unknown.
 * history: data/history.json (lean: the first day each statement was on main; changed.lean: [day, what] edits).
 * community, open: content/community_review.json and content/open_review.json. prize(id): two readers needed.
 * now: the build's time (ISO), the start of a hold after an edit the history does not date yet.
 */
export function statementHolds({ ids, blob, history, community, open, prize = () => false, now }) {
  const first = new Map();
  for (const [day, list] of Object.entries(history?.lean ?? {})) for (const id of String(list).split(" ")) if (id && !first.has(id)) first.set(id, day);
  const flagged = (id) => Object.hasOwn(open?.flagged ?? {}, id) || Object.hasOwn(community?.flagged ?? {}, id);
  const s = {};
  for (const id of ids) {
    if (!id.startsWith("mo-")) continue;
    const f = first.get(id) ?? null;
    if (flagged(id)) { s[id] = [f, "f", null]; continue; }
    const r = community?.read?.[id], b = blob(id), two = !!prize(id);
    if (b && enough(r, two, b)) continue; // read: no hold
    // read for an earlier version: held again from the end of the day of the last change of its Lean code (a day after
    // the reading: the history counts a change on the day it was on main at its end), else from the build
    const earlier = r && Array.isArray(r.by) ? [...new Set(r.by.map((x) => x?.blob).filter((x) => typeof x === "string" && x !== b))] : [];
    if (b && earlier.some((old) => enough(r, two, old))) {
      const edits = (history?.changed?.lean?.[id] ?? []).filter(([, what]) => what === "L").map(([day]) => day).sort();
      s[id] = [f, "e", edits.length ? dayAfter(edits[edits.length - 1]) : now];
      continue;
    }
    s[id] = [f, "u", null];
  }
  return { v: 1, upTo: history?.upTo ?? "1970-01-01", s };
}
