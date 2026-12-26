import "server-only";
import FIRST from "@/content/first_authors.json";
import { creditForPr } from "@/lib/ledger";
import { firstAuthorMention, parseFirstAuthors, type FirstAuthorMention } from "@/lib/firstauthors-core";

/** content/first_authors.json, read at build time (bundled), checked once. */
const LIST = parseFirstAuthors(FIRST);

/** The problem page's mention of a first author refused by our mistake (lib/firstauthors-core.ts), or null. Reads the ledger only
 *  for a problem that has an entry: two shards of one pull request (creditForPr). */
export function firstAuthorOf(id: string): Promise<FirstAuthorMention | null> {
  if (!LIST.some((e) => e.problem === id)) return Promise.resolve(null);
  return firstAuthorMention(LIST, id, creditForPr);
}
