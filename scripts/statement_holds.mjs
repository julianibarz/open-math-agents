// data/gen/statement_holds.json (lib/statementholdcore.ts): the MathOverflow statements still to be read against their
// source, for OMA_STATEMENT_HOLD_FROM. Called by scripts/build_data.mjs. Pure: everything comes in as arguments.
import { createHash } from "node:crypto";
import { enough } from "../lib/reading.ts";

/**
 * ids: the mo-* problems with a Lean statement here. blob(id): the statement's Git blob, or null when unknown.
 * history: data/history.json (lean: the first day each statement was on main). community, open:
 * content/community_review.json and content/open_review.json. prize(id): two readers needed. built: the build's time.
 * A statement still to be read is "u" (never read) or "f" (flagged, never read): held from the switch's date; or "r"
 * (it counted as read once, under some rule, and no longer does) or "e" (read for an earlier version): held from the
 * first deploy that carries that state, whose key (the statement, its blob, its readings and flags) is given.
 */
export function statementHolds({ ids, blob, history, community, open, prize = () => false, built }) {
  const first = new Map();
  for (const [day, list] of Object.entries(history?.lean ?? {})) for (const id of String(list).split(" ")) if (id && !first.has(id)) first.set(id, day);
  const confirmed = (id) => Object.hasOwn(open?.confirmed ?? {}, id) || Object.hasOwn(community?.checked ?? {}, id);
  // (a maintainer's confirmation overrules a flag, as lib/outcome.ts reads them)
  const flagged = (id) => !Object.hasOwn(open?.confirmed ?? {}, id) && (Object.hasOwn(open?.flagged ?? {}, id) || Object.hasOwn(community?.flagged ?? {}, id));
  const s = {}, known = [];
  for (const id of ids) {
    if (!id.startsWith("mo-")) continue;
    known.push(id);
    const f = first.get(id) ?? null, r = community?.read?.[id], b = blob(id), two = !!prize(id);
    const by = r && Array.isArray(r.by) ? r.by : [];
    const blobs = [...new Set(by.map((x) => x?.blob).filter((x) => typeof x === "string"))];
    const key = () => createHash("sha256").update(JSON.stringify([id, b, r ?? null, flagged(id), two])).digest("hex").slice(0, 20);
    // (counted as read once: under the weakest rule, for this version or an earlier one)
    const weak = r && { ...r, needs_second: null };
    const once = blobs.some((x) => enough(weak, false, x));
    if (flagged(id)) { s[id] = once ? [f, "r", key()] : [f, "f", null]; continue; }
    if (confirmed(id)) continue; // compared by a maintainer: no hold
    if (b && enough(r, two, b)) continue; // read: no hold
    if (b && blobs.some((x) => x !== b && enough(weak, false, x))) { s[id] = [f, "e", key()]; continue; }
    s[id] = once ? [f, "r", key()] : [f, "u", null];
  }
  return { v: 2, upTo: history?.upTo ?? "1970-01-01", built, known: known.sort().join(" "), s };
}
