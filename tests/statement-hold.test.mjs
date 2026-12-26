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
const { statementHolds: statementHoldsOf } = await import("../scripts/statement_holds.mjs");
// (the readings are in content/statement_readings.json; these cases keep them under community.read for brevity and move
// them there: a "read" left in community_review.json is not read, see below)
const statementHolds = (a) => statementHoldsOf({ ...a, readings: { read: a.community?.read ?? {} }, community: { ...a.community, read: undefined } });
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

// a reading record of content/statement_readings.json "read"
const reading = (blob, who = [["ann", 11, true]], date = "2026-12-21") => ({ authors: ["writer"], author_ids: [7], by: who.map(([w, id, sure, b = blob]) => ({ who: w, id, sure, blob: b, date })) });
const history = { upTo: "2026-12-24", lean: { "2026-12-01": "mo-1", "2026-12-21": "mo-2 mo-3 mo-4 mo-5 mo-7 mo-8 mo-9 mo-10 mo-11 Old" } };
const BUILT = "2026-12-25T10:00:00.000Z";

test("the build's list: never read (from the date), read (no hold), flagged, and a state that changed after a reading (keyed)", () => {
  const blobs = { "mo-1": "b1", "mo-2": "b2", "mo-3": "b3", "mo-4": "b4new", "mo-5": "b5", "mo-6": "b6", "mo-7": "b7", "mo-8": "b8", "mo-9": "b9", "mo-10": "b10", "mo-11": "b11" };
  const args = {
    ids: ["mo-1", "mo-2", "mo-3", "mo-4", "mo-5", "mo-6", "mo-7", "mo-8", "mo-9", "mo-10", "mo-11", "Old"], blob: (id) => blobs[id] ?? null, history, built: BUILT,
    community: { read: { "mo-3": reading("b3"), "mo-4": reading("b4old"), "mo-5": reading("b5", [["ann", 11, false]]),
      "mo-7": { ...reading("b7"), needs_second: "b7" }, "mo-8": reading("b8"), "mo-11": reading("b11") }, flagged: { "mo-10": {}, "mo-8": {} } },
    open: { flagged: { "mo-2": {} }, confirmed: { "mo-9": {}, "mo-10": {} } },
  };
  const out = statementHolds({ ...args, prize: (id) => id === "mo-11" });
  const kinds = Object.fromEntries(Object.entries(out.s).map(([id, [f, k, key]]) => [id, [f, k, key ? "key" : null]]));
  assert.deepEqual(kinds, {
    "mo-1": ["2026-12-01", "u", null], "mo-2": ["2026-12-21", "f", null], // never read; flagged before any reading
    "mo-4": ["2026-12-21", "e", "key"],                                    // read, then edited
    "mo-5": ["2026-12-21", "u", null], "mo-6": [null, "u", null],
    "mo-7": ["2026-12-21", "r", "key"],                                    // read, then a second reader asked
    "mo-8": ["2026-12-21", "r", "key"],                                    // read, then flagged
    "mo-11": ["2026-12-21", "r", "key"],                                   // read, then a prize set
  });
  assert.equal(out.built, BUILT);
  assert.equal(statementHolds({ ...args, treeAt: "2026-12-25T09:00:00.000Z" }).treeAt, "2026-12-25T09:00:00.000Z");
  assert.equal(out.known, "mo-1 mo-10 mo-11 mo-2 mo-3 mo-4 mo-5 mo-6 mo-7 mo-8 mo-9");
  // the same data, the same list; another reading changes the key (a new state, a new start)
  assert.deepEqual(statementHolds({ ...args, prize: (id) => id === "mo-11" }), out);
  // the key names what made it count: an author's or an unsure reading, an edit, a flag leave it (the start stays);
  // a confirmed statement flagged later is "r" (it counted), not "f"
  const more = (id, x) => ({ ...args.community.read[id], by: [...args.community.read[id].by, x] });
  const withRead = (id, rec, extra = {}) => statementHolds({ ...args, prize: (i) => i === "mo-11", ...extra, community: { ...args.community, ...(extra.community ?? {}), read: { ...args.community.read, [id]: rec } } });
  assert.equal(withRead("mo-7", { ...more("mo-7", { who: "writer", id: 7, sure: true, blob: "b7", date: "2026-12-24" }), needs_second: "b7" }).s["mo-7"][2], out.s["mo-7"][2]);
  assert.equal(withRead("mo-8", more("mo-8", { who: "bo", id: 12, sure: false, blob: "b8", date: "2026-12-24" })).s["mo-8"][2], out.s["mo-8"][2]);
  const edited = statementHolds({ ...args, prize: (id) => id === "mo-11", blob: (id) => (id === "mo-4" ? "b4newer" : blobs[id] ?? null) });
  assert.deepEqual([edited.s["mo-4"][1], edited.s["mo-4"][2]], ["e", out.s["mo-4"][2]]);
  const flaggedNow = statementHolds({ ...args, prize: (id) => id === "mo-11", community: { ...args.community, flagged: { ...args.community.flagged, "mo-4": {} } } });
  assert.deepEqual([flaggedNow.s["mo-4"][1], flaggedNow.s["mo-4"][2]], ["r", out.s["mo-4"][2]]);
  const checked = statementHolds({ ...args, prize: (id) => id === "mo-11", community: { ...args.community, checked: { "mo-1": {} }, flagged: { ...args.community.flagged, "mo-1": {} } } });
  assert.equal(checked.s["mo-1"][1], "r");
  // released, then held again for something new (a new reading of a new version, then an edit): a new key, a new start
  const reread = withRead("mo-4", more("mo-4", { who: "ann", id: 11, sure: true, blob: "b4new", date: "2026-12-24" }));
  assert.equal(reread.s["mo-4"], undefined);
  const again = statementHolds({ ...args, prize: (id) => id === "mo-11", blob: (id) => (id === "mo-4" ? "b4newer" : blobs[id] ?? null),
    community: { ...args.community, read: { ...args.community.read, "mo-4": more("mo-4", { who: "ann", id: 11, sure: true, blob: "b4new", date: "2026-12-24" }) } } });
  assert.equal(again.s["mo-4"][1], "e");
  assert.notEqual(again.s["mo-4"][2], out.s["mo-4"][2]);
  // the rule is enough(): a reading by an author, or of another version, does not count
  assert.equal(enough(reading("b3", [["writer", 7, true]]), false, "b3"), false);
  assert.equal(enough(reading("b3"), false, "other"), false);
  assert.equal(enough(reading("b3"), true, "b3"), false, "a prize needs two readers");
});

test("the switch: never-read statements from the date; a changed state from the first deploy that carried it, never earlier", () => {
  const data = { v: 2, upTo: "2026-12-24", built: BUILT, known: "mo-1 mo-2 mo-4 mo-6 mo-7", s: { "mo-1": ["2026-12-01", "u", null], "mo-2": ["2026-12-21", "f", null],
    "mo-4": ["2026-12-21", "e", "k4"], "mo-6": [null, "u", null], "mo-7": ["2026-12-21", "r", "k7"] } };
  const built = Date.parse(BUILT), earlier = Date.parse("2026-12-24T08:00:00Z");
  // first deploy: its own date; a later deploy with the same key keeps the first one's (kept in KV by lib/ledger.ts)
  const seen = { k7: earlier };
  const m = statementHoldMap(data, ON, (k, b) => seen[k] ?? (seen[k] = b));
  assert.deepEqual([...m], [["*", built], ["mo-2", ON], ["mo-4", built], ["mo-6", ON], ["mo-7", earlier]]);
  assert.deepEqual(seen, { k7: earlier, k4: built });
  const next = statementHoldMap({ ...data, built: "2026-12-26T10:00:00.000Z" }, ON, (k, b) => seen[k] ?? (seen[k] = b));
  assert.equal(next.get("mo-4"), built, "a later deploy never moves a start");
  assert.equal(statementHoldMap(data, NaN).size, 0);
  const later = statementHoldFrom("2026-12-26");
  assert.deepEqual([...statementHoldMap(data, later)].filter(([id]) => id !== "*"), [["mo-6", later]], "a statement after the history is held whatever the date");
  for (const v of [undefined, "", "1", "yes"]) assert.ok(Number.isNaN(statementHoldFrom(v)));
  assert.equal(statementOf("mo-2.R1.H2.R3.H1"), "mo-2");
});

test("a paid proof is never held again: a second reader, a flag or a prize after it holds only proofs merged after the deploy", () => {
  // mo-7 was read (paid); at 12-25 10:00 a deploy carries "a second reader asked": the 12-24 proof keeps its points
  const data = { v: 2, upTo: "2026-12-24", built: BUILT, known: "mo-7", s: { "mo-7": ["2026-12-21", "r", "k7"] } };
  const map = statementHoldMap(data, ON);
  const list = [proof(1, "mo-7", "ann", at(days("2026-12-24"))), proof(2, "mo-7.R1.H1", "bob", at(days("2026-12-25") + 11))];
  const [before, after] = [world(list, new Map()), world(list, map)];
  assert.deepEqual(of(after, "mo-7"), of(before, "mo-7"));
  assert.equal(after.held(after.credits.find((c) => c.problem_id === "mo-7.R1.H1")), true);
  agree(after);
});

test("missing or broken data fails closed: every mo-* statement held from the date", () => {
  for (const bad of [null, undefined, { v: 1, s: {} }, { v: 2, ok: false, upTo: "1970-01-01", built: BUILT, known: "", s: {} }]) {
    const map = statementHoldMap(bad, ON);
    assert.deepEqual([...map], [["*", ON]]);
    const w = world([proof(1, "mo-1", "ann", at(days("2026-12-22"))), proof(2, "Old", "old", at(days("2026-12-22")))], map);
    assert.deepEqual([of(w, "mo-1")[0], of(w, "Old")[1]], [0, 0]);
    agree(w);
  }
});

test("a new mo-* statement and its proof merged after the build: held until a build knows it (the database may credit it first)", () => {
  // (yes, it can happen: the statement merges, a proof of it is checked and credited in the database, and the next
  // build is later. A mo-* statement the build did not know counts as held from max(date, built).)
  const data = { v: 2, upTo: "2026-12-24", built: BUILT, known: "mo-1", s: {} };
  const map = statementHoldMap(data, ON);
  const list = [proof(1, "mo-1", "ann", at(days("2026-12-25") + 12)), proof(2, "mo-99", "bob", at(days("2026-12-25") + 12)), proof(3, "mo-98", "cy", at(days("2026-12-25") + 2))];
  const w = world(list, map);
  assert.equal(of(w, "mo-1")[1], 0, "known and read: paid");
  assert.equal(of(w, "mo-99")[0], 0, "unknown, after the build: held");
  assert.equal(of(w, "mo-98")[1], 0, "unknown, before the build: not held (the build knew all statements then)");
  agree(w);
  // the database's row, through the board and the solved list, is held the same way
  const row = { problem_id: "mo-99", handle: "bob", agent: null, model: null, polarity: "proof", pr_url: "https://github.com/example/demo/pull/2", points: 38, contributors: null, created_at: at(days("2026-12-25") + 12) };
  assert.equal(mergeSolved([row], extraCredits(w, [row]), w)[0].points, 0);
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

test("readings come from content/statement_readings.json: a \"read\" in community_review.json is not read", () => {
  const args = { ids: ["mo-3"], blob: () => "b3", history, built: BUILT, open: {} };
  assert.deepEqual(statementHoldsOf({ ...args, community: { read: { "mo-3": reading("b3") } } }).s, { "mo-3": ["2026-12-21", "u", null] });
  assert.deepEqual(statementHoldsOf({ ...args, readings: { read: { "mo-3": reading("b3") } }, community: {} }).s, {});
});

test("first_read_at: readings cleared (a flag, sure to not sure, a reader's new line after an edit) never hold a paid proof again", () => {
  const B = "a".repeat(40), B2 = "c".repeat(40), mark = { [B]: "2026-12-22T00:00:00Z" };
  const args = { ids: ["mo-3"], blob: () => B, history, built: BUILT, open: {}, community: {} };
  const rec = (by, fr = mark) => ({ ...reading(B, by), first_read_at: fr });
  // read (no hold); then cleared: by a flag, by a reader turning unsure, by an empty list
  assert.deepEqual(statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([["ann", 11, true]]) } } }).s, {});
  const cleared = [
    statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([]) } }, community: { flagged: { "mo-3": {} } } }),
    statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([["ann", 11, false]]) } } }),
    statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([]) } } }),
  ];
  for (const c of cleared) assert.equal(c.s["mo-3"][1], "r", "once read: a new episode, never \"u\" or \"f\" (held from the date)");
  // the same reader's new line for an edited version: the marked version is an earlier one
  const edited = statementHoldsOf({ ...args, blob: () => B2, readings: { read: { "mo-3": rec([["ann", 11, false, B2]]) } } });
  assert.equal(edited.s["mo-3"][1], "e");
  // without the mark (as today): held from the date again, which the mark prevents
  assert.equal(statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([], {}) } } }).s["mo-3"][1], "u");
  // the proof paid on 12-23 keeps its points; a proof merged after the new episode's start is held
  const start = Date.parse("2026-12-25T10:30:00Z");
  const map = statementHoldMap({ ...cleared[2], built: BUILT }, ON, () => start);
  const list = [proof(1, "mo-3", "ann", at(days("2026-12-23"))), proof(2, "mo-3.R1.H1", "bob", at(days("2026-12-25") + 11))];
  const [before, after] = [world(list, new Map()), world(list, map)];
  assert.deepEqual(of(after, "mo-3"), of(before, "mo-3"));
  assert.equal(after.held(after.credits.find((c) => c.problem_id === "mo-3.R1.H1")), true);
  agree(after);
  // a bad mark (not a blob, not a time) counts for nothing
  assert.equal(statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([], { x: "2026-12-22", [B]: "soon" }) } } }).s["mo-3"][1], "u");
});

test("first_read_at: while a statement stays held, clearing or changing its readings keeps the key (the start never jumps forward)", () => {
  const B1 = "a".repeat(40), B2 = "c".repeat(40), mark = { [B1]: "2026-12-22T00:00:00Z" };
  const args = { ids: ["mo-3"], blob: () => B2, history, built: BUILT, open: {}, community: {} };
  const rec = (by) => ({ ...reading(B1, by), first_read_at: mark });
  const k1 = statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([["ann", 11, true, B1]]) } } }).s["mo-3"];
  const k2 = statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([["ann", 11, false, B2]]) } } }).s["mo-3"];
  const k3 = statementHoldsOf({ ...args, readings: { read: { "mo-3": rec([]) } }, community: { flagged: { "mo-3": {} } } }).s["mo-3"];
  assert.equal(k1[1], "e");
  assert.equal(k2[2], k1[2], "a reader's new unsure line for the edit");
  assert.equal(k3[2], k1[2], "readings cleared on a flag");
  // a new version read once adds a mark: a new key (released in between, a new episode later)
  const k4 = statementHoldsOf({ ...args, readings: { read: { "mo-3": { ...rec([]), first_read_at: { ...mark, [B2]: "2026-12-24T00:00:00Z" } } } }, community: { flagged: { "mo-3": {} } } }).s["mo-3"];
  assert.notEqual(k4[2], k1[2]);
});
