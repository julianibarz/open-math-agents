import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const resolved = new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href;
    const result = next(resolved, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const { computeWorld, normalizeEntry, heldFromTable, escrowStoreFrom } = await import("../lib/ledgercore.ts");
const { joinEscrow } = await import("../lib/profileslice.ts");

// OMA_ESCROW_STORE_FROM (lib/ledgercore.ts escrowStoreFrom): from that date (a step proof's merge time), the escrow also
// knows the reductions registered in the store (dbSteps), not only the credit ledger's.
const FROM = Date.parse("2026-11-28T00:00:00Z");
const at = (n) => new Date(FROM + n * 60_000).toISOString();
const STORE = at(100);
const entry = (pr, path, handle, when, polarity = "proof", hyps = null) => normalizeEntry({ pr, path, polarity, hyps, handle, merged_at: when });
const red = (pr, id, handle, when) => entry(pr, `reductions/${id}.lean`, handle, when, "proof", 2);
const proof = (pr, id, handle, when, polarity = "proof") => entry(pr, `proofs/${id}.lean`, handle, when, polarity);
// Demo: an open problem of difficulty 40 (two steps of 19). Demo.R1 is in the ledger; Demo.R2 and Demo.R1.H2.R1 are
// registered in the store only (their reduction files have no ledger entry).
const lookup = (id) => (id === "Demo" ? { kind: "open", difficulty: 40 } : undefined);
const dbSteps = new Map([
  ["Demo.R1.H1", { points: 19, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 19, reduction: "Demo.R1" }],
  ["Demo.R2.H1", { points: 19, reduction: "Demo.R2" }], ["Demo.R2.H2", { points: 19, reduction: "Demo.R2" }],
  ["Demo.R1.H2.R1.H1", { points: 9, reduction: "Demo.R1.H2.R1" }], ["Demo.R1.H2.R1.H2", { points: 9, reduction: "Demo.R1.H2.R1" }],
]);
const world = (entries, storeFrom) => computeWorld(entries, lookup, dbSteps, "example/demo", FROM, [], [], undefined, storeFrom);
const on = (entries) => world(entries, escrowStoreFrom(STORE));
const off = (entries) => world(entries);
const of = (w, id) => { const c = w.firsts.get(id); return c && [c.points, c.held ?? 0]; };
const totals = (w) => { const t = {}; for (const c of w.credits) t[c.handle.toLowerCase()] = (t[c.handle.toLowerCase()] ?? 0) + c.points; return t; };
const pay = (w, ...ids) => ids.map((id) => [id, ...of(w, id)]);
const tableAgrees = (w) => {
  const held = heldFromTable(JSON.parse(JSON.stringify(w.escrowTable())), FROM);
  for (const c of w.credits) assert.equal(held(c), w.held(c), `${c.problem_id} ${c.handle} ${c.created_at}`);
  // (and through a joined copy, as profile pages read it)
  const joined = heldFromTable(joinEscrow(JSON.parse(JSON.stringify(w.escrowTable())), []), FROM);
  for (const c of w.credits) assert.equal(joined(c), w.held(c));
};
const base = [red(1, "Demo.R1", "rex", at(1)), proof(2, "Demo.R1.H1", "ann", at(2))];

test("the switch reads an ISO date; anything else is off", () => {
  assert.equal(escrowStoreFrom("2026-12-27T00:00:00Z"), Date.parse("2026-12-27T00:00:00Z"));
  assert.equal(escrowStoreFrom("2026-12-27"), Date.parse("2026-12-27"));
  for (const v of [undefined, "", "0", "1", "yes", "27/12/2026", 1766793600000]) assert.ok(Number.isNaN(escrowStoreFrom(v)));
});

test("(a) off: every credit and the escrow table are the same as without the switch", () => {
  const entries = [...base, proof(3, "Demo.R2.H1", "bob", at(150)), proof(4, "Demo.R1.H2.R1.H1", "cy", at(40)), proof(5, "Demo.R1.H2.R1.H2", "dee", at(160))];
  const plain = computeWorld(entries, lookup, dbSteps, "example/demo", FROM);
  for (const w of [off(entries), world(entries, escrowStoreFrom("")), world(entries, NaN)]) {
    assert.equal(JSON.stringify(w.credits), JSON.stringify(plain.credits));
    assert.equal(JSON.stringify(w.escrowTable()), JSON.stringify(plain.escrowTable()));
  }
});

test("(b) a store-only reduction: a step proof merged from the date is held until its siblings are proved, then released", () => {
  const first = [...base, proof(3, "Demo.R2.H1", "bob", at(150))];
  assert.deepEqual(of(off(first), "Demo.R2.H1"), [19, 0], "without the switch: paid at once");
  assert.deepEqual(of(on(first), "Demo.R2.H1"), [0, 19], "held: Demo.R2.H2 is open");
  const both = [...first, proof(4, "Demo.R2.H2", "cy", at(160))];
  assert.deepEqual(pay(on(both), "Demo.R2.H1", "Demo.R2.H2"), [["Demo.R2.H1", 19, 0], ["Demo.R2.H2", 19, 0]]);
  for (const w of [on(first), on(both)]) tableAgrees(w);
});

test("(b) nested: a store reduction of a ledger step is released once its tree is proved up to the catalogue problem", () => {
  const open = [red(1, "Demo.R1", "rex", at(1)), proof(3, "Demo.R1.H2.R1.H1", "bob", at(150)), proof(4, "Demo.R1.H2.R1.H2", "cy", at(160))];
  // its own steps are proved, so Demo.R1.H2 counts as closed; Demo.R1.H1 is still open: held
  assert.deepEqual(pay(on(open), "Demo.R1.H2.R1.H1", "Demo.R1.H2.R1.H2"), [["Demo.R1.H2.R1.H1", 0, 9], ["Demo.R1.H2.R1.H2", 0, 9]]);
  const done = [...open, proof(5, "Demo.R1.H1", "ann", at(170))];
  assert.deepEqual(pay(on(done), "Demo.R1.H2.R1.H1", "Demo.R1.H2.R1.H2"), [["Demo.R1.H2.R1.H1", 9, 0], ["Demo.R1.H2.R1.H2", 9, 0]]);
  for (const w of [on(open), on(done)]) tableAgrees(w);
});

test("(c) the same reductions, step proofs merged before the date: unchanged", () => {
  const entries = [...base, proof(3, "Demo.R2.H1", "bob", at(50)), proof(4, "Demo.R1.H2.R1.H1", "cy", at(60))];
  const [a, b] = [off(entries), on(entries)];
  assert.equal(JSON.stringify(b.credits), JSON.stringify(a.credits));
  assert.deepEqual(of(b, "Demo.R2.H1"), [19, 0]);
  tableAgrees(b);
});

test("the date is the merge time: filed before it (a lower pull request number) but merged after it, the new hold applies", () => {
  const entries = [...base, proof(9, "Demo.R2.H1", "bob", at(150)), proof(10, "Demo.R2.H1", "eve", at(90))];
  // #10's copy merged first (before the date) and is the first solve; with #9 alone, merged after, it is held
  assert.deepEqual(of(on(entries), "Demo.R2.H1"), [19, 0]);
  assert.deepEqual(of(on([...base, proof(9, "Demo.R2.H1", "bob", at(150))]), "Demo.R2.H1"), [0, 19]);
});

test("(d) no total goes down when the store reduction later gains a ledger entry", () => {
  const entries = [...base, proof(3, "Demo.R2.H1", "bob", at(50)), proof(4, "Demo.R2.H1", "zed", at(51)), proof(5, "Demo.R1.H2.R1.H1", "cy", at(150))];
  const was = totals(on(entries));
  // the reduction files enter the ledger later (merged from the date: a new registration)
  for (const gained of [[red(20, "Demo.R2", "rex", at(200))], [red(21, "Demo.R1.H2.R1", "rex", at(210))],
    [red(20, "Demo.R2", "rex", at(200)), red(21, "Demo.R1.H2.R1", "rex", at(210))]]) {
    const now = totals(on([...entries, ...gained]));
    for (const [h, t] of Object.entries(was)) assert.ok((now[h] ?? 0) >= t, `${h}: ${now[h]} < ${t}`);
    tableAgrees(on([...entries, ...gained]));
  }
});

test("(e) the world and heldFromTable agree, disproofs included", () => {
  const entries = [...base, proof(3, "Demo.R2.H1", "bob", at(150)), proof(4, "Demo.R2.H2", "rex", at(155), "disproof"),
    proof(5, "Demo.R1.H2", "rex", at(160), "disproof"), proof(6, "Demo.R1.H2.R1.H1", "cy", at(40)), proof(7, "Demo.R1.H2.R1.H2", "dee", at(165))];
  tableAgrees(on(entries));
  tableAgrees(off(entries));
  // the author's own refutation from the date is held for good (a ledger reduction); a store-only one has no known author
  const w = on(entries);
  assert.equal(w.held({ problem_id: "Demo.R1.H2", handle: "rex", polarity: "disproof", created_at: at(160) }), true);
  assert.equal(w.held({ problem_id: "Demo.R2.H2", handle: "rex", polarity: "disproof", created_at: at(155) }), false);
});

test("three levels, ledger and store mixed: closed trees are released, open ones held", () => {
  const steps3 = new Map([...dbSteps, ["Demo.R1.H2.R1.H2.R1.H1", { points: 4, reduction: "Demo.R1.H2.R1.H2.R1" }], ["Demo.R1.H2.R1.H2.R1.H2", { points: 4, reduction: "Demo.R1.H2.R1.H2.R1" }]]);
  const w3 = (entries) => computeWorld(entries, lookup, steps3, "example/demo", FROM, [], [], undefined, escrowStoreFrom(STORE));
  // ledger Demo.R1 -> ledger Demo.R1.H2.R1 -> store Demo.R1.H2.R1.H2.R1
  const leaves = [red(1, "Demo.R1", "rex", at(1)), red(2, "Demo.R1.H2.R1", "rex", at(2)), proof(3, "Demo.R1.H1", "ann", at(150)),
    proof(4, "Demo.R1.H2.R1.H1", "bob", at(151)), proof(5, "Demo.R1.H2.R1.H2.R1.H1", "cy", at(152))];
  const open = w3(leaves);
  assert.deepEqual(of(open, "Demo.R1.H1"), [0, 19]);
  assert.deepEqual(of(open, "Demo.R1.H2.R1.H2.R1.H1"), [0, 4]);
  tableAgrees(open);
  const done = w3([...leaves, proof(6, "Demo.R1.H2.R1.H2.R1.H2", "dee", at(153))]);
  for (const id of ["Demo.R1.H1", "Demo.R1.H2.R1.H1", "Demo.R1.H2.R1.H2.R1.H1", "Demo.R1.H2.R1.H2.R1.H2"]) assert.equal(of(done, id)[1], 0, id);
  tableAgrees(done);
});

test("a store reduction whose step H1 has no store row: H1 counts as open, and the answers agree", () => {
  const gap = new Map([...dbSteps].filter(([id]) => id !== "Demo.R2.H1"));
  const w = computeWorld([...base, proof(3, "Demo.R2.H2", "bob", at(150))], lookup, gap, "example/demo", FROM, [], [], undefined, escrowStoreFrom(STORE));
  assert.deepEqual(of(w, "Demo.R2.H2"), [0, 19]);
  tableAgrees(w);
  const held = heldFromTable(w.escrowTable(), FROM);
  assert.equal(held({ problem_id: "Demo.R2.H1", handle: "", polarity: "disproof", created_at: at(150) }), w.held({ problem_id: "Demo.R2.H1", handle: "", polarity: "disproof", created_at: at(150) }));
});

test("joined tables: the same date joins releases; another setting or date is not mixed in", () => {
  const entries = [...base, proof(3, "Demo.R2.H1", "bob", at(150))];
  const seven = () => JSON.parse(JSON.stringify(on(entries).escrowTable())), four = () => JSON.parse(JSON.stringify(off(entries).escrowTable()));
  // switched off after it was on: the store's own rows are left out, the ledger's read as rows of four
  const j = joinEscrow(four(), seven());
  assert.ok(j.every((r) => r.length === 4));
  assert.ok(!j.some((r) => r[0] === "Demo.R2"));
  const fh = heldFromTable(j, FROM);
  for (const c of off(entries).credits) assert.equal(fh(c), off(entries).held(c));
  // the same date: a release in the older copy is kept
  const older = seven(); for (const r of older) if (r[0] === "Demo.R2") r[4] = 1;
  assert.equal(joinEscrow(seven(), older).find((r) => r[0] === "Demo.R2")[4], 1);
  // another date: not joined
  const other = seven(); for (const r of other) { r[6] = r[6] + 1; if (r[0] === "Demo.R2") r[4] = 1; }
  assert.equal(joinEscrow(seven(), other).find((r) => r[0] === "Demo.R2")[4], 0);
  // a row the newer copy lacks is not taken from a copy of the other setting, whichever way the switch was turned
  const released = (t) => t.map((r) => (r[0] === "Demo.R1" ? r : [...r.slice(0, 2), 1, ...r.slice(3)]));
  assert.ok(!joinEscrow(seven().filter((r) => r[0] !== "Demo.R2"), released(four())).some((r) => r[0] === "Demo.R2"));
  assert.ok(joinEscrow(seven().filter((r) => r[0] !== "Demo.R2"), released(four())).every((r) => r.length === 7));
  assert.ok(joinEscrow(four().filter((r) => r[0] !== "Demo.R2"), seven()).every((r) => r.length === 4));
  assert.ok(!joinEscrow(four().filter((r) => r[0] === "Demo.R1"), released(seven())).some((r) => r[0] !== "Demo.R1"));
});

test("a step proof from the date whose reduction neither the ledger nor the store knows yet: held in both paths", () => {
  // (Demo.R3: registered nowhere yet, its steps read minutes old; the database already has a proof of Demo.R3.H1)
  const entries = [...base, proof(9, "Demo.R3.H1", "zed", at(150)), proof(10, "Demo.R3.H2", "zed", at(50))];
  const w = on(entries);
  const s = (id, when, polarity = "proof") => ({ problem_id: id, handle: "zed", polarity, created_at: when });
  const table = heldFromTable(JSON.parse(JSON.stringify(w.escrowTable())), FROM);
  for (const [x, want] of [[s("Demo.R3.H1", at(150)), true], [s("Demo.R3.H2", at(50)), false], [s("Demo.R3.H1", at(150), "disproof"), false], [s("Nope", at(150)), false]]) {
    assert.equal(w.held(x), want, `${x.problem_id} ${x.created_at} ${x.polarity}`);
    assert.equal(table(x), want, `table ${x.problem_id}`);
  }
  // off: as before (not held)
  assert.equal(off(entries).held(s("Demo.R3.H1", at(150))), false);
});

test("the frozen list: a listed reduction later added to the ledger with an old merge time changes no total; the table agrees", async () => {
  const { frozenIds } = await import("../lib/escrowfrozen.ts");
  const entries = [...base, proof(3, "Demo.R2.H1", "bob", at(50)), proof(4, "Demo.R1.H2.R1.H1", "cy", at(60)), proof(5, "Demo.R1.H2.R1.H1", "cy", at(150))];
  const frozen = frozenIds({ from: STORE, ids: ["Demo.R2", "Demo.R1.H2.R1"] }, escrowStoreFrom(STORE));
  const with_ = (list, f) => computeWorld(list, lookup, dbSteps, "example/demo", FROM, [], [], undefined, escrowStoreFrom(STORE), new Map(), f);
  const was = with_(entries, frozen);
  // the reduction files enter the ledger with merge times before the date (a late ledger line)
  const late = [red(20, "Demo.R2", "rex", at(20)), red(21, "Demo.R1.H2.R1", "rex", at(30))];
  const now = with_([...entries, ...late], frozen);
  for (const id of ["Demo.R2.H1", "Demo.R1.H2.R1.H1"]) assert.deepEqual(of(now, id), of(was, id), id);
  const [t0, t1] = [totals(was), totals(now)];
  for (const h of ["ann", "bob", "cy"]) assert.equal(t1[h], t0[h], h);
  tableAgrees(now);
  // without the list, the same late lines hold the proofs paid before the date (what the list prevents)
  assert.deepEqual(of(with_([...entries, ...late]), "Demo.R2.H1"), [0, 19]);
});

test("the frozen list: off, an empty set; on, missing, empty, malformed or made for another date: none (no world, the build fails)", async () => {
  const { frozenIds } = await import("../lib/escrowfrozen.ts");
  assert.deepEqual([...frozenIds(null, NaN)], []);
  const d = escrowStoreFrom(STORE);
  for (const l of [null, {}, { from: STORE, ids: [] }, { from: null, ids: ["Demo.R2"] }, { from: at(101), ids: ["Demo.R2"] }, { from: STORE, ids: ["Demo"] }, { from: STORE, ids: "Demo.R2" }])
    assert.equal(frozenIds(l, d), null, JSON.stringify(l));
  assert.deepEqual([...frozenIds({ from: STORE, ids: ["Demo.R2"] }, d)], ["Demo.R2"]);
});
