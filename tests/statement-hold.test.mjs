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

const { computeWorld, normalizeEntry, heldFromTable, mergeBoard, mergeSolved, mergeProfile, extraCredits } = await import("../lib/ledgercore.ts");
const { statementHoldMap, statementHoldFrom, statementOf } = await import("../lib/statementholdcore.ts");
const { enough } = await import("../lib/reading.ts");
const { statementHolds } = await import("../scripts/statement_holds.mjs");
const { joinEscrow } = await import("../lib/profileslice.ts");

// OMA_STATEMENT_HOLD_FROM (lib/statementholdcore.ts): points under a MathOverflow statement first on main from that day
// are held until it counts as read against its source.
const FROM = Date.parse("2026-11-28T00:00:00Z");
const at = (n) => new Date(FROM + n * 3_600_000).toISOString(); // n hours after FROM
const DATE = "2026-12-20";
const ON = statementHoldFrom(DATE);
const entry = (pr, path, handle, when, polarity = "proof", hyps = null) => normalizeEntry({ pr, path, polarity, hyps, handle, merged_at: when });
const red = (pr, id, handle, when) => entry(pr, `reductions/${id}.lean`, handle, when, "proof", 2);
const proof = (pr, id, handle, when, polarity = "proof") => entry(pr, `proofs/${id}.lean`, handle, when, polarity);
const lookup = (id) => (id.startsWith("mo-") || id === "Old" ? { kind: "open", difficulty: 40 } : undefined);
const world = (entries, holds) => computeWorld(entries, lookup, new Map(), "example/demo", FROM, [], [], undefined, NaN, holds);
const H = (d) => `${d}T00:00:00Z`;
const days = (d) => (Date.parse(H(d)) - FROM) / 3_600_000; // hours from FROM to the start of day d
const totals = (w) => { const t = {}; for (const c of w.credits) t[c.handle] = (t[c.handle] ?? 0) + c.points; return t; };
const of = (w, id) => { const c = w.firsts.get(id); return c && [c.points, c.held ?? 0]; };
const agree = (w) => {
  const table = JSON.parse(JSON.stringify(w.escrowTable()));
  for (const held of [heldFromTable(table, FROM), heldFromTable(joinEscrow(JSON.parse(JSON.stringify(table)), []), FROM)])
    for (const c of w.credits) {
      assert.equal(held(c), w.held(c), `${c.problem_id} ${c.created_at}`);
      assert.equal(held.why?.(c) ?? null, w.held.why?.(c) ?? null);
    }
};

// a reading record of content/community_review.json "read"
const reading = (blob, who = [["ann", 11, true]], date = "2026-12-21") => ({ authors: ["writer"], author_ids: [7], by: who.map(([w, id, sure, b = blob]) => ({ who: w, id, sure, blob: b, date })) });
// mo-4: read on 12-21, Lean changed on 12-22. mo-7: Lean changed on 12-20, read on 12-21 (that version), then changed
// again after the history (not dated yet). mo-8: read with no time, then changed.
const history = { upTo: "2026-12-24", lean: { "2026-12-01": "mo-1", "2026-12-21": "mo-2 mo-3 mo-4 mo-5 mo-7 mo-8 mo-9 mo-10 Old" },
  changed: { lean: { "mo-4": [["2026-12-20", "L"], ["2026-12-22", "L"]], "mo-7": [["2026-12-20", "L"]], "mo-8": [["2026-12-22", "L"]] } } };

test("the build's list: not read, read (no hold), flagged, read then edited (from the end of the day of the edit)", () => {
  const blobs = { "mo-1": "b1", "mo-2": "b2", "mo-3": "b3", "mo-4": "b4new", "mo-5": "b5", "mo-6": "b6", "mo-7": "b7new", "mo-8": "b8new", "mo-9": "b9", "mo-10": "b10" };
  const noTime = reading("b8old"); for (const x of noTime.by) delete x.date;
  const args = {
    ids: ["mo-1", "mo-2", "mo-3", "mo-4", "mo-5", "mo-6", "mo-7", "mo-8", "mo-9", "mo-10", "Old"], blob: (id) => blobs[id] ?? null, history,
    community: { read: { "mo-3": reading("b3"), "mo-4": reading("b4old"), "mo-5": reading("b5", [["ann", 11, false]]), "mo-7": reading("b7old"), "mo-8": noTime },
      flagged: { "mo-10": {} } },
    open: { flagged: { "mo-2": {} }, confirmed: { "mo-9": {}, "mo-10": {} } },
  };
  const out = statementHolds(args);
  assert.deepEqual(out, { v: 1, upTo: "2026-12-24", s: {
    "mo-1": ["2026-12-01", "u", null], "mo-2": ["2026-12-21", "f", null],
    "mo-4": ["2026-12-21", "e", "2026-12-23T00:00:00.000Z"], // (the change after the reading, not the one before it)
    "mo-5": ["2026-12-21", "u", null], "mo-6": [null, "u", null],
    "mo-7": ["2026-12-21", "e", null], "mo-8": ["2026-12-21", "e", null] } }); // (not dated after the reading: no hold yet)
  // the same data, the same list, whenever it is built (mo-9 confirmed; mo-10's flag overruled by a confirmation)
  assert.deepEqual(statementHolds(args), out);
  // the rule is enough(): a reading by an author, or of another version, does not count
  assert.equal(enough(reading("b3", [["writer", 7, true]]), false, "b3"), false);
  assert.equal(enough(reading("b3"), false, "other"), false);
  assert.equal(enough(reading("b3"), true, "b3"), false, "a prize needs two readers");
});

test("the switch: statements first on main from the date; unknown first day = the day after the history", () => {
  const data = { v: 1, upTo: "2026-12-24", s: { "mo-1": ["2026-12-01", "u", null], "mo-2": ["2026-12-21", "f", null], "mo-4": ["2026-12-21", "e", "2026-12-23T00:00:00.000Z"], "mo-6": [null, "u", null], "mo-7": ["2026-12-21", "e", null] } };
  assert.deepEqual([...statementHoldMap(data, ON)], [["mo-2", ON], ["mo-4", Date.parse("2026-12-23T00:00:00Z")], ["mo-6", ON]]);
  assert.equal(statementHoldMap(data, NaN).size, 0);
  const later = statementHoldFrom("2026-12-26");
  assert.deepEqual([...statementHoldMap(data, later)], [["mo-6", later]], "a statement after the history is held whatever the date");
  for (const v of [undefined, "", "1", "yes"]) assert.ok(Number.isNaN(statementHoldFrom(v)));
  assert.equal(statementOf("mo-2.R1.H2.R3.H1"), "mo-2");
});

const holds = new Map([["mo-2", ON], ["mo-4", Date.parse("2026-12-23T00:00:00Z")]]);
const entries = [
  proof(1, "Old", "old", at(days("2026-12-01"))),
  proof(2, "mo-2", "ann", at(days("2026-12-21") + 5)),
  red(3, "mo-4.R1", "rex", at(days("2026-12-21") + 1)),
  proof(4, "mo-4.R1.H1", "bob", at(days("2026-12-22") + 3)),   // before the edit: paid as before
  proof(5, "mo-4.R1.H2", "cy", at(days("2026-12-23") + 2)),    // after the edit: held
];

test("switch off: credits and escrow table identical to without it", () => {
  const plain = computeWorld(entries, lookup, new Map(), "example/demo", FROM);
  const off = world(entries, new Map());
  assert.equal(JSON.stringify(off.credits), JSON.stringify(plain.credits));
  assert.equal(JSON.stringify(off.escrowTable()), JSON.stringify(plain.escrowTable()));
  assert.equal(off.held.why, undefined);
});

test("held until read; the edit case holds only proofs merged after the edit; release when the list drops it", () => {
  const w = world(entries, holds), off = world(entries, new Map());
  const [p2, s1, s2] = [of(off, "mo-2")[0], of(off, "mo-4.R1.H1")[0], of(off, "mo-4.R1.H2")[0]];
  assert.ok(p2 > 0 && s1 > 0 && s2 > 0);
  assert.deepEqual(of(w, "mo-2"), [0, p2]);
  assert.equal(w.held.why(w.firsts.get("mo-2")), "statement");
  assert.deepEqual(of(w, "mo-4.R1.H1"), [s1, 0], "merged before the edit");
  assert.deepEqual(of(w, "mo-4.R1.H2"), [0, s2], "merged after the edit");
  assert.equal(w.firsts.get("mo-4").held > 0, true, "the closure under it too");
  agree(w);
  // read: the build leaves mo-2 out, its points are paid (the escrow still applies to steps)
  const read = world(entries, new Map([["mo-4", holds.get("mo-4")]]));
  assert.deepEqual(of(read, "mo-2"), [p2, 0]);
  agree(read);
});

test("no existing total goes down: proofs merged before the date keep their points", () => {
  const before = [proof(1, "Old", "old", at(days("2026-12-01"))), proof(6, "mo-9", "dee", at(days("2026-12-10")))];
  const map = new Map([["mo-9", ON]]); // (even if a statement were listed, a proof before its start keeps its points)
  const [a, b] = [totals(world(before, new Map())), totals(world(before, map))];
  assert.deepEqual(b, a);
  // and with the switch, every handle's total is at least what it was without it, less only what is held after the date
  const off = totals(world(entries, new Map())), on = world(entries, holds);
  for (const [h, t] of Object.entries(off)) {
    const heldAfter = on.credits.filter((c) => c.handle === h && c.held && Date.parse(c.created_at) >= ON).reduce((x, c) => x + c.held, 0);
    assert.equal((totals(on)[h] ?? 0) + heldAfter, t, h);
  }
});

test("board, profiles and /api/solved agree", () => {
  const w = world(entries, holds);
  const solvedRow = (id, handle, points, n, when) => ({ problem_id: id, handle, agent: null, model: null, polarity: "proof", pr_url: `https://github.com/example/demo/pull/${n}`, points, contributors: null, created_at: when });
  const dbSolved = [solvedRow("mo-2", "ann", 38, 2, at(days("2026-12-21") + 5)), solvedRow("Old", "old", 38, 1, at(days("2026-12-01")))];
  const extra = extraCredits(w, dbSolved);
  const board = mergeBoard([{ handle: "ann", solved: 1, disproofs: 0, points: 38, agent: null, model: null, claims: 0, handed_back: 0, last_seen: null },
    { handle: "old", solved: 1, disproofs: 0, points: 38, agent: null, model: null, claims: 0, handed_back: 0, last_seen: null }], undefined, dbSolved, undefined, extra, w);
  const solved = mergeSolved(dbSolved, extra, w);
  const profile = mergeProfile({ handle: "ann", solutions: [{ ...dbSolved[0], handle: undefined }], points: 38, live: [], events: [], claims: 0 }, "ann", w, dbSolved, extra);
  assert.equal(board.find((r) => r.handle === "ann").points, 0);
  assert.equal(solved.find((s) => s.problem_id === "mo-2").points, 0);
  assert.equal(profile.points, 0);
  assert.deepEqual([profile.solutions[0].held, profile.solutions[0].reading], [38, 1]);
  // the same from the escrow table, as profile pages read it
  const fromTable = mergeProfile({ handle: "ann", solutions: [{ ...dbSolved[0], handle: undefined }], points: 38, live: [], events: [], claims: 0 }, "ann",
    { ...w, held: heldFromTable(w.escrowTable(), FROM) }, dbSolved, extra);
  assert.deepEqual([fromTable.points, fromTable.solutions[0].reading], [0, 1]);
  const ledgerOnly = mergeProfile(null, "cy", w, [], extraCredits(w, []));
  assert.equal(ledgerOnly.solutions.find((s) => s.problem_id === "mo-4.R1.H2").reading, 1);
  assert.equal(board.find((r) => r.handle === "old").points, 38);
});

test("a disproof: held by the statement hold says so; one the escrow holds for good keeps that reason", async () => {
  const { creditOf } = await import("../lib/profileHistory.ts");
  const list = [proof(2, "mo-2", "ann", at(days("2026-12-21") + 5), "disproof"), red(3, "mo-4.R1", "rex", at(days("2026-12-23") + 1)),
    proof(4, "mo-4.R1.H1", "rex", at(days("2026-12-23") + 3), "disproof")];
  const w = world(list, holds);
  assert.equal(w.held.why(w.credits.find((c) => c.problem_id === "mo-2")), "statement");
  const own = w.credits.find((c) => c.problem_id === "mo-4.R1.H1");
  if (w.held(own)) assert.equal(w.held.why(own), null);
  agree(w);
  assert.equal(creditOf({ polarity: "disproof", points: 0, held: 38, reading: 1 }), "held");
  assert.equal(creditOf({ polarity: "disproof", points: 0, held: 38 }), "ineligible");
});

test("joined tables: a statement row of the older copy is never carried into the newer one", () => {
  const newer = world(entries, new Map()).escrowTable(), older = world(entries, holds).escrowTable();
  const j = joinEscrow(JSON.parse(JSON.stringify(newer)), JSON.parse(JSON.stringify(older)));
  assert.ok(!j.some((r) => String(r[0]).startsWith("@")));
});
