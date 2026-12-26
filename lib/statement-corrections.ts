import { PROBLEMS } from "@/lib/catalog";
import { correctionChains } from "@/lib/corrections";
import { tr } from "@/lib/i18n";

// Only entries created from correction files participate, even if another source uses a similar ID.
export const statementCorrections = correctionChains(PROBLEMS.filter(p => p.corrects).flatMap(p => [p.id, p.corrects!]));

/** Empty for an ordinary statement, so its page keeps exactly the same render tree. */
export function correctionNotices(id: string) {
  const parent = statementCorrections.parent(id), next = statementCorrections.next(id);
  return [
    ...(parent ? [tr("Corrects <a>{id}</a>", { a: `/p/${encodeURIComponent(parent)}` }, { id: parent })] : []),
    ...(next ? [tr("Corrected by <a>{id}</a>", { a: `/p/${encodeURIComponent(next)}` }, { id: next })] : []),
  ];
}
