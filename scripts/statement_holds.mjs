// data/gen/statement_holds.json (lib/statementholdcore.ts): the MathOverflow statements still to be read against their
// source, for OMA_STATEMENT_HOLD_FROM. Called by scripts/build_data.mjs. Pure: everything comes in as arguments, and the
// output depends on the data only (never on the time of the build), so two builds of the same data agree.
import { enough } from "../lib/reading.ts";

const DAY = 86_400_000;
const dayStart = (d) => Date.parse(`${d}T00:00:00Z`);
/** When a reading was recorded (ms), or NaN: its "at" (seconds or milliseconds), else its "date". */
const readAt = (x) => {
  if (Number.isFinite(x?.at) && x.at > 0) return x.at > 1e12 ? x.at : x.at * 1000;
  return typeof x?.date === "string" ? Date.parse(x.date) : NaN;
};

/**
 * ids: the mo-* problems with a Lean statement here. blob(id): the statement's Git blob, or null when unknown.
 * history: data/history.json (lean: the first day each statement was on main; changed.lean: [day, what] edits).
 * community, open: content/community_review.json and content/open_review.json. prize(id): two readers needed.
 */
export function statementHolds({ ids, blob, history, community, open, prize = () => false }) {
  const first = new Map();
  for (const [day, list] of Object.entries(history?.lean ?? {})) for (const id of String(list).split(" ")) if (id && !first.has(id)) first.set(id, day);
  const confirmed = (id) => Object.hasOwn(open?.confirmed ?? {}, id) || Object.hasOwn(community?.checked ?? {}, id);
  // (a maintainer's confirmation overrules a flag, as lib/outcome.ts reads them)
  const flagged = (id) => !Object.hasOwn(open?.confirmed ?? {}, id) && (Object.hasOwn(open?.flagged ?? {}, id) || Object.hasOwn(community?.flagged ?? {}, id));
  const s = {};
  for (const id of ids) {
    if (!id.startsWith("mo-")) continue;
    const f = first.get(id) ?? null;
    if (flagged(id)) { s[id] = [f, "f", null]; continue; }
    if (confirmed(id)) continue; // compared by a maintainer: no hold
    const r = community?.read?.[id], b = blob(id), two = !!prize(id);
    if (b && enough(r, two, b)) continue; // read: no hold
    // Read for an earlier version, then its Lean code changed: held again for proofs merged from the end of the day of
    // the first change the history dates after that reading. A change the history does not date yet (after its upTo),
    // or a reading with no time: no hold until it does (a hold never starts before the edit it is for).
    const by = r && Array.isArray(r.by) ? r.by : [];
    const earlier = [...new Set(by.map((x) => x?.blob).filter((x) => typeof x === "string" && x !== b))].filter((old) => enough(r, two, old));
    if (b && earlier.length) {
      const read = Math.max(...by.filter((x) => earlier.includes(x?.blob)).map(readAt).filter(Number.isFinite), -Infinity);
      const edit = Number.isFinite(read)
        ? (history?.changed?.lean?.[id] ?? []).filter(([day, what]) => what === "L" && dayStart(day) + DAY > read).map(([day]) => day).sort()[0]
        : undefined;
      s[id] = [f, "e", edit ? new Date(dayStart(edit) + DAY).toISOString() : null];
      continue;
    }
    s[id] = [f, "u", null];
  }
  return { v: 1, upTo: history?.upTo ?? "1970-01-01", s };
}
