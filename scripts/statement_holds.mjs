// data/gen/statement_holds.json (lib/statementholdcore.ts): the MathOverflow statements still to be read against their
// source, for OMA_STATEMENT_HOLD_FROM. Called by scripts/build_data.mjs. Pure: everything comes in as arguments.
import { createHash } from "node:crypto";
import { enough } from "../lib/reading.ts";

/**
 * ids: the mo-* problems with a Lean statement here. blob(id): the statement's Git blob, or null when unknown.
 * history: data/history.json (lean: the first day each statement was on main). readings: content/statement_readings.json
 * (its "read" records, tools/review_vote.py; a "read" in community_review.json is not read). community, open:
 * content/community_review.json and content/open_review.json (flags and confirmations). prize(id): two readers needed.
 * built: the build's time. A record's first_read_at ({blob: ISO time}, kept even when its readings are cleared) marks a
 * version that counted as read once: a statement marked once is never "u" or "f" again, so a proof paid after it is held
 * again only by a new episode ("r"), which holds proofs merged after its own start.
 * treeAt: the time of the commit whose statements it read (no statement merged before it is missing from `known`).
 * A statement still to be read is "u" (never read) or "f" (flagged, never read): held from the switch's date; or "r"
 * (it counted as read once, by a reading or a confirmation, and no longer does) or "e" (read for an earlier version):
 * held from the first deploy that serves that state. Its key names what made it count (the sure readings that count,
 * by reader and blob, and a confirmation): the same while the statement stays held, whatever else is added (an unsure
 * reading, an edit, a flag, a prize), so its start does not move; a new one only once something new could count.
 */
export function statementHolds({ ids, blob, history, readings, community, open, prize = () => false, built, treeAt = built }) {
  const first = new Map();
  for (const [day, list] of Object.entries(history?.lean ?? {})) for (const id of String(list).split(" ")) if (id && !first.has(id)) first.set(id, day);
  const confirmed = (id) => Object.hasOwn(open?.confirmed ?? {}, id) || Object.hasOwn(community?.checked ?? {}, id);
  // (a maintainer's confirmation overrules a flag, as lib/outcome.ts reads them)
  const flagged = (id) => !Object.hasOwn(open?.confirmed ?? {}, id) && (Object.hasOwn(open?.flagged ?? {}, id) || Object.hasOwn(community?.flagged ?? {}, id));
  const s = {}, known = [];
  for (const id of ids) {
    if (!id.startsWith("mo-")) continue;
    known.push(id);
    const f = first.get(id) ?? null, r = readings?.read?.[id], b = blob(id), two = !!prize(id);
    const by = r && Array.isArray(r.by) ? r.by : [];
    const blobs = [...new Set(by.map((x) => x?.blob).filter((x) => typeof x === "string"))];
    // (counted as read once: under the weakest rule, for this version or an earlier one, or confirmed)
    const weak = r && { ...r, needs_second: null };
    const counted = blobs.filter((x) => enough(weak, false, x));
    // (first_read_at: the versions that counted as read once, whatever the readings say now)
    const fr = r?.first_read_at && typeof r.first_read_at === "object" && !Array.isArray(r.first_read_at) ? r.first_read_at : {};
    const marked = Object.keys(fr).filter((x) => /^[0-9a-f]{40}$/.test(x) && typeof fr[x] === "string" && Number.isFinite(Date.parse(fr[x]))).sort();
    const once = confirmed(id) || counted.length > 0 || marked.length > 0;
    const key = () => {
      const sure = by.filter((x) => x?.sure === true && counted.includes(x.blob) && enough({ ...weak, by: [x] }, false, x.blob)).map((x) => `${x.id}:${x.blob}`);
      // (with marks, they alone name what made it count (they are never erased): clearing or changing the readings
      // keeps the key, so a statement held all along keeps its start; without marks, the sure readings, as before)
      const k = marked.length ? [id, confirmed(id), marked] : [id, [...new Set(sure)].sort(), confirmed(id)];
      return createHash("sha256").update(JSON.stringify(k)).digest("hex").slice(0, 20);
    };
    if (flagged(id)) { s[id] = once ? [f, "r", key()] : [f, "f", null]; continue; }
    if (confirmed(id)) continue; // compared by a maintainer: no hold
    if (b && enough(r, two, b)) continue; // read: no hold
    if (b && (blobs.some((x) => x !== b && enough(weak, false, x)) || marked.some((x) => x !== b))) { s[id] = [f, "e", key()]; continue; }
    s[id] = once ? [f, "r", key()] : [f, "u", null];
  }
  return { v: 2, upTo: history?.upTo ?? "1970-01-01", built, treeAt, known: known.sort().join(" "), s };
}
