/**
 * Whether a Lean statement counts as read against its source: the one rule, for the build (scripts/statement_holds.mjs)
 * and for anything else that needs it. r: the record of content/community_review.json "read" for the problem (authors,
 * their GitHub account numbers, the readings: who, sure, the statement's Git blob read, the reader's account number,
 * needs_second). prize: two different readers are needed. blob: the statement's current Git blob; given, only readings
 * of that blob by readers other than the authors (by account number too) count. No imports, no state: a pure function.
 */
export type Reading = { who?: unknown; sure?: unknown; blob?: unknown; id?: unknown };
export type ReadRecord = { authors?: unknown; author_ids?: unknown; by?: unknown; needs_second?: unknown };

export function enough(r: ReadRecord | null | undefined, prize = false, blob: string | null = null): boolean {
  const name = (x: unknown) => (typeof x === "string" ? x.trim().replace(/^@/, "").toLowerCase() : "");
  const account = (x: unknown): x is number => Number.isSafeInteger(x) && (x as number) > 0;
  if (!r || !Array.isArray(r.authors) || !r.authors.length || !r.authors.every(name) || !Array.isArray(r.by)) return false;
  const authors = new Set(r.authors.map(name));
  const ids = r.author_ids;
  if (blob && (!Array.isArray(ids) || !ids.length || !ids.every(account))) return false;
  const readers = (r.by as Reading[]).filter((x) => name(x?.who) && !authors.has(name(x.who)) && typeof x.sure === "boolean" &&
    (!blob || (x.blob === blob && account(x.id) && !(ids as number[]).includes(x.id))));
  if (!readers.some((x) => x.sure)) return false;
  if (!prize && !(blob && r.needs_second === blob)) return true;
  return new Set(readers.map((x) => name(x.who))).size >= 2 && (!blob || new Set(readers.map((x) => x.id)).size >= 2);
}
