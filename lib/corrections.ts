/** Statement editions. Keep the naming rules in tools/lint.py in sync. */
export function correctionId(id: string): { base: string; k: number; parent: string } | null {
  const m = /^(.+)-c([2-9]|[1-9][0-9])$/.exec(id);
  if (!m) return null;
  // (one suffix: the base is everything before it, even a problem id that itself ends in -c<k>)
  const base = m[1], k = Number(m[2]);
  return { base, k, parent: k === 2 ? base : `${base}-c${k - 1}` };
}


/** Only chains present in the supplied statement IDs are indexed; ordinary IDs are inert. */
export function correctionChains(ids: Iterable<string>) {
  const present = new Set(ids), parents = new Map<string, string>(), children = new Map<string, string>();
  for (const id of present) {
    const c = correctionId(id);
    if (!c || !present.has(c.parent)) continue;
    parents.set(id, c.parent);
    children.set(c.parent, id);
  }
  // (the chain followed from the id: never a lookup by a stripped name, which an id ending in -c<k> would confuse)
  const newest = (id: string) => { let at = id; for (let n = 0; children.has(at) && n < 100; n++) at = children.get(at)!; return at; };
  return {
    parent: (id: string) => parents.get(id),
    next: (id: string) => children.get(id),
    newest,
    // Steps of an earlier edition are not new work either. Existing work keeps its target.
    superseded: (id: string) => {
      const root = id.replace(/(?:\.R\d{1,2}\.H[1-4])+$/, "");
      return newest(root) !== root;
    },
  };
}

/** A correction may supply only its relationship and Lean target, never catalogue metadata. */
export function correctionHeaderErrors(id: string, source: string, ids: ReadonlySet<string>): string[] {
  const c = correctionId(id), lines = source.split(/\r?\n/), errors: string[] = [];
  if (!c) {
    if (lines.some(line => /^[ \t]*--[ \t]*corrects[ \t]*:/.test(line))) errors.push("-- corrects: is only allowed on a correction ID (-c2 through -c99)");
    return errors;
  }
  if (lines[0] !== `-- corrects: ${c.parent}`) errors.push(`first line must be exactly -- corrects: ${c.parent}`);
  if (!ids.has(c.parent)) errors.push(`parent statements/${c.parent}.lean must exist on main`);
  for (const [i, line] of lines.entries()) {
    if (i === 0 && line === `-- corrects: ${c.parent}`) continue;
    if (/^[ \t]*--[ \t]*[^:\r\n]+:/.test(line)) errors.push(`line ${i + 1}: only the first -- corrects: header is allowed; no other header keys`);
  }
  return errors;
}
