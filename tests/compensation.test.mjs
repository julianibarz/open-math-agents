// Compensation credits in the credit ledger (lib/ledgercore.ts compensationRecords): the owner's decision of 12 Dec 2026,
// pull requests wrongly closed as "filed early" that were filed before the proof finally merged get 75% of its points.
// Additive only, never a solve. No network; the records built here are clearly marked EXAMPLE, and the real data file
// (content/compensation/filed-early-2026-12-12.json) is only checked for shape.
// Run: node --experimental-strip-types --no-warnings --test tests/compensation.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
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

const core = await import("../lib/ledgercore.ts");
const { computeWorld, compensationRecords, extraCredits, mergeBoard, mergeSolved, mergeStats, mergeProfile, COMPENSATION_PREFIX } = core;
const REPO = "example/demo";
const rec = (pr, handle, extra = {}) => ({
  handle, problem: "Demo", pr, points: 8, landed_pr: 50, landed_at: "2026-12-10T00:00:00Z", at: "2026-12-12T12:00:00Z",
  reason: "compensation: filed-early bug 12 Dec (EXAMPLE)", ...extra,
});
const lookup = (id) => (id === "Demo" ? { kind: "open", difficulty: 20 } : undefined);
const entries = [core.normalizeEntry({ pr: 50, path: "proofs/Demo.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-10T00:00:00Z", polarity: "proof" })];

test("records: valid ones become credits of their own namespace; invalid ones are skipped, never fixed", () => {
  const out = compensationRecords([rec(40, "alice")], REPO);
  assert.equal(out.length, 1);
  const c = out[0].credit;
  assert.equal(c.problem_id, COMPENSATION_PREFIX + "Demo");
  assert.equal(c.handle, "alice");
  assert.equal(c.points, 8);
  assert.equal(c.agent, "compensation");
  assert.equal(c.pr_url, "https://github.com/example/demo/pull/40", "the person's own closed pull request");
  const bad = [
    rec(60, "alice"), // filed after the merged proof
    rec(50, "alice"), // the merged proof itself
    rec(41, "<script>"),
    rec(42, "alice", { problem: "Bad Id" }),
    rec(43, "alice", { points: 0 }),
    rec(44, "alice", { points: -5 }),
    rec(45, "alice", { points: 2.5 }),
    rec(46, "alice", { points: 501 }),
    rec(47, "alice", { at: "yesterday" }),
    rec(48, "alice", { landed_at: undefined }),
    rec(-1, "alice"),
    "not a record", null,
  ];
  assert.deepEqual(compensationRecords(bad, REPO), []);
  assert.deepEqual(compensationRecords(undefined, REPO), []);
});

test("idempotent: once per (person, problem) and once per pull request, whatever the files repeat", () => {
  const out = compensationRecords([rec(40, "alice"), rec(40, "alice"), rec(41, "ALICE"), rec(40, "bob"), rec(39, "bob")], REPO);
  assert.deepEqual(out.map((r) => [r.credit.handle, r.credit.pr_url.split("/").pop()]), [["alice", "40"], ["bob", "39"]]);
});

test("additive: every other credit is unchanged; the board gains the points; nothing counts as a solve", () => {
  const plain = computeWorld(entries, lookup, new Map(), REPO);
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice"), rec(41, "bob", { points: 3 })]);
  assert.deepEqual(world.firsts.get("Demo"), plain.firsts.get("Demo"), "the merged proof stays the solve, same points");
  assert.equal(world.credits.length, plain.credits.length + 2);
  assert.deepEqual([...world.ids].sort(), [...plain.ids].sort(), "no id is touched (leases, desk)");
  const extra = extraCredits(world, []);
  const board = mergeBoard([], undefined, [], undefined, extra, world);
  const zoe = board.find((r) => r.handle === "zoe");
  const alice = board.find((r) => r.handle === "alice");
  assert.equal(zoe.points, plain.firsts.get("Demo").points);
  assert.equal(zoe.solved, 1);
  assert.equal(alice.points, 8);
  assert.equal(alice.solved, 0, "a compensation is not a solve");
  assert.equal(alice.disproofs, 0);
  assert.equal(alice.agent, null);
  assert.equal(alice.last_seen, null, "no activity time");
  // a database that already lists the solve, and existing board rows, are never lowered
  const db = [{ problem_id: "Demo", handle: "zoe", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/50", points: 20, contributors: null, created_at: "2026-12-10T00:00:00Z" }];
  const dbBoard = [{ handle: "alice", solved: 3, disproofs: 0, points: 100, agent: "x", model: "y", claims: 0, handed_back: 0, last_seen: "2026-12-11T00:00:00Z" }];
  const extra2 = extraCredits(world, db);
  assert.deepEqual(extra2.map((c) => c.problem_id).sort(), [COMPENSATION_PREFIX + "Demo", COMPENSATION_PREFIX + "Demo"]);
  const board2 = mergeBoard(dbBoard, undefined, db, undefined, extra2, world);
  const a2 = board2.find((r) => r.handle === "alice");
  assert.ok(a2.points >= 100 + 8, "credits never read lower");
  assert.equal(a2.solved, 3);
  assert.deepEqual(mergeSolved(db, extra2, world).map((s) => s.problem_id), ["Demo"], "the solved list is unchanged");
  const stats = mergeStats({ liveAgents: 0, liveProblems: 0, top: [], solved: [{ problem_id: "Demo", polarity: "proof" }], solvedToday: 0, claimsToday: 0, contributors: 3 }, extra2, world);
  assert.deepEqual(stats.solved.map((s) => s.problem_id), ["Demo"]);
});

test("profile: listed apart under compensation, added to the points, never among the solutions", () => {
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  const extra = extraCredits(world, []);
  const p = mergeProfile(null, "alice", world, [], extra);
  assert.equal(p.points, 8);
  assert.deepEqual(p.solutions, []);
  assert.deepEqual(p.compensation, [{ problem_id: "Demo", pr_url: "https://github.com/example/demo/pull/40", points: 8, created_at: "2026-12-12T12:00:00.000Z" }]);
  // a person the database knows keeps every point and solution and gains the compensation
  const p0 = { handle: "alice", solutions: [{ problem_id: "Other", handle: "alice", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/7", points: 30, contributors: null, created_at: "2026-12-01T00:00:00Z" }], points: 30, live: [], events: [], claims: 0, firstSeen: null, contributed: [] };
  const p1 = mergeProfile(p0, "alice", world, p0.solutions, extra);
  assert.equal(p1.points, 38);
  assert.deepEqual(p1.solutions.map((s) => s.problem_id), ["Other"]);
  assert.equal(p1.compensation.length, 1);
  // zoe, the solver of record, is unchanged
  const z = mergeProfile(null, "zoe", world, [], extra);
  assert.equal(z.compensation, undefined);
  assert.deepEqual(z.solutions.map((s) => s.problem_id), ["Demo"]);
});

test("escrow: held exactly while the merged proof's points are held", () => {
  // a step of an unreleased reduction, merged after ESCROW_FROM: its proof is held, and so is the compensation
  const ents = [
    core.normalizeEntry({ pr: 60, path: "reductions/Demo.R1.lean", handle: "rex", agent: "a", model: "m", merged_at: "2026-12-05T00:00:00Z", polarity: "proof", hyps: 2 }),
    core.normalizeEntry({ pr: 70, path: "proofs/Demo.R1.H1.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-06T00:00:00Z", polarity: "proof" }),
  ];
  const steps = new Map([["Demo.R1.H1", { points: 12, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 12, reduction: "Demo.R1" }]]);
  const r = rec(65, "alice", { problem: "Demo.R1.H1", points: 9, landed_pr: 70, landed_at: "2026-12-06T00:00:00Z" });
  const world = computeWorld(ents, lookup, steps, REPO, core.ESCROW_FROM, [], [r]);
  const step = world.firsts.get("Demo.R1.H1");
  const comp = world.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1");
  assert.ok(comp, "the compensation credit exists");
  assert.equal(step.points, 0, "the step proof is held (its sibling hypothesis is unproved)");
  assert.ok(step.held > 0);
  assert.equal(comp.points, 0, "held together with the merged step proof");
  assert.equal(comp.held, 9);
  // once the tree is released (every hypothesis proved), both are paid
  const all = [...ents, core.normalizeEntry({ pr: 71, path: "proofs/Demo.R1.H2.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-07T00:00:00Z", polarity: "proof" })];
  const done = computeWorld(all, lookup, steps, REPO, core.ESCROW_FROM, [], [r]);
  assert.ok(done.firsts.get("Demo.R1.H1").points > 0);
  assert.equal(done.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1").points, 9);
  // before ESCROW_FROM nothing is held
  const early = computeWorld(ents.map((e) => ({ ...e, merged_at: "2026-11-01T00:00:00Z" })), lookup, steps, REPO, core.ESCROW_FROM, [], [{ ...r, landed_at: "2026-11-01T00:00:00Z" }]);
  assert.equal(early.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1").points, 9);
});

test("the data file: every record valid, one per (person, problem) and per pull request, tagged, 75% rounded up", () => {
  const file = JSON.parse(readFileSync(new URL("../content/compensation/filed-early-2026-12-12.json", import.meta.url), "utf8"));
  const recs = file.records;
  assert.ok(Array.isArray(recs) && recs.length > 0);
  assert.equal(compensationRecords(recs, REPO).length, recs.length, "no record is invalid or repeated");
  for (const r of recs) {
    assert.equal(r.reason, "compensation: filed-early bug 12 Dec");
    assert.equal(r.points, Math.ceil(0.75 * r.landed_points), `#${r.pr}: 75% of ${r.landed_points}, rounded up`);
    assert.ok(r.pr < r.landed_pr, `#${r.pr} filed before #${r.landed_pr}`);
  }
  // dated in the past (never ahead of the deploy: window boards, the board's gap rule), and the file ends with a newline
  const text = readFileSync(new URL("../content/compensation/filed-early-2026-12-12.json", import.meta.url), "utf8");
  assert.ok(text.endsWith("\n"));
  for (const r of recs) assert.ok(Date.parse(r.at) <= Date.parse("2026-12-12T12:00:00Z"), `#${r.pr}: at ${r.at} is not in the past`);
});

test("the site passes the compensation records to the ledger and lists them apart on profiles", () => {
  const ledger = readFileSync(new URL("../lib/ledger.ts", import.meta.url), "utf8");
  assert.match(ledger, /computeWorld\(led\.list, getProblem, steps, REPO, ESCROW_FROM, physics\(\), COMPENSATION\)/);
  assert.match(ledger, /import \{ COMPENSATION_FILES \} from "@\/lib\/compensation"/);
  const files = readFileSync(new URL("../lib/compensation.ts", import.meta.url), "utf8");
  assert.match(files, /content\/compensation\/filed-early-2026-12-12\.json/);
  // the profile slice path lists compensations from the bundled records, with the escrow table, never from the slice
  const db = readFileSync(new URL("../lib/db.ts", import.meta.url), "utf8");
  assert.match(db, /needsEscrow\(p\?\.solutions\) \|\| hasCompensation\(handle\) \? await K\.readEscrowHeld\(\) : noneHeld/);
  assert.match(db, /applyProfileSlice\(p, handle, s\.slice, held, compensationList\(\)\)/);
  const view = readFileSync(new URL("../components/ProfileView.tsx", import.meta.url), "utf8");
  assert.match(view, /<Compensations rows=\{p\.compensation\} \/>/);
  // a person whose only activity is a compensation still sees the panel
  assert.match(view, /p\.events\.length > 0 \|\| !!p\.compensation\?\.length/);
});

test("board: a compensation is never left out by the gap rule (board read newer than the solved list)", () => {
  // review B1: the database board never counts a compensation, so the rule that skips extra credits merged between the
  // two reads must not skip one. Before the fix alice read 108 with reads in order, then 100 with these reads.
  const look = (id) => (id === "Demo" || id === "Other" ? { kind: "open", difficulty: 20 } : undefined);
  const world = computeWorld(entries, look, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  const db = [{ problem_id: "Demo", handle: "zoe", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/50", points: 20, contributors: null, created_at: "2026-12-10T00:00:00Z" }];
  const dbBoard = [{ handle: "alice", solved: 3, disproofs: 0, points: 100, agent: "x", model: "y", claims: 0, handed_back: 0, last_seen: "2026-12-11T00:00:00Z" }];
  const extra = extraCredits(world, db);
  const T = (s) => Date.parse(s);
  const pts = (b) => b.find((r) => r.handle === "alice").points;
  // the records' time (12:00) inside (solvedAt - 60 s, boardAt]
  assert.equal(pts(mergeBoard(dbBoard, T("2026-12-12T12:02:00Z"), db, T("2026-12-12T12:03:00Z"), extra, world, undefined, T("2026-12-12T12:04:00Z"))), 108);
  assert.equal(pts(mergeBoard(dbBoard, T("2026-12-12T12:03:00Z"), db, T("2026-12-12T11:58:00Z"), extra, world, undefined, T("2026-12-12T12:04:00Z"))), 108, "was 100");
  // a first solve in the gap is still left out (the rule itself is unchanged), the compensation is not
  const w2 = computeWorld([...entries, core.normalizeEntry({ pr: 80, path: "proofs/Other.lean", handle: "alice", agent: "a", model: "m", merged_at: "2026-12-12T12:01:00Z", polarity: "proof" })],
    look, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  assert.ok(w2.firsts.get("Other").points > 0);
  const b2 = mergeBoard(dbBoard, T("2026-12-12T12:03:00Z"), db, T("2026-12-12T11:58:00Z"), extraCredits(w2, db), w2, undefined, T("2026-12-12T12:04:00Z"));
  assert.equal(pts(b2), 108);
});

test("board and profile: a database row naming the compensated pull request never drops the compensation", () => {
  // review N4 (a closed pull request reopened and merged later): the compensation is matched by its own id only
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  const db = [{ problem_id: "Other", handle: "alice", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/40", points: 30, contributors: null, created_at: "2026-12-01T00:00:00Z" }];
  const extra = extraCredits(world, db);
  assert.ok(extra.some((c) => c.problem_id === COMPENSATION_PREFIX + "Demo"));
  const p0 = { handle: "alice", solutions: db, points: 30, live: [], events: [], claims: 0, firstSeen: null, contributed: [] };
  const p = mergeProfile(p0, "alice", world, db, extra);
  assert.equal(p.points, 38, "was 30 (compensation gone)");
  assert.equal(p.compensation.length, 1);
});

test("profile slices: compensations come from the records, so a slice written without them (older code) still shows them", () => {
  // review B2: the same rows and points whether the profile is built from the whole ledger or from any slice
  const { applyProfileSlice, profileSliceOf, sliceContext, closuresFor, heldFromTable, compensationRows } = core;
  const ents = [
    core.normalizeEntry({ pr: 60, path: "reductions/Demo.R1.lean", handle: "rex", agent: "a", model: "m", merged_at: "2026-12-05T00:00:00Z", polarity: "proof", hyps: 2 }),
    core.normalizeEntry({ pr: 70, path: "proofs/Demo.R1.H1.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-06T00:00:00Z", polarity: "proof" }),
    core.normalizeEntry({ pr: 80, path: "proofs/Mine.lean", handle: "alice", agent: "a", model: "m", merged_at: "2026-12-04T00:00:00Z", polarity: "proof" }),
  ];
  const look = (id) => (id === "Demo" || id === "Mine" ? { kind: "open", difficulty: 20 } : undefined);
  const steps = new Map([["Demo.R1.H1", { points: 12, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 12, reduction: "Demo.R1" }]]);
  const recs = [rec(65, "alice", { problem: "Demo.R1.H1", points: 9, landed_pr: 70, landed_at: "2026-12-06T00:00:00Z" }), rec(40, "Alice")];
  const world = computeWorld(ents, look, steps, REPO, core.ESCROW_FROM, [], recs);
  const old = computeWorld(ents, look, steps, REPO, core.ESCROW_FROM, [], []); // the world older code built
  const comp = compensationRecords(recs, REPO);
  const full = mergeProfile(null, "alice", world, [], extraCredits(world, []));
  const ctxOld = sliceContext(old, [], extraCredits(old, []));
  const oldSlice = profileSliceOf(ctxOld, "alice", closuresFor(ctxOld, "alice"));
  const fromOld = applyProfileSlice(null, "alice", oldSlice, heldFromTable(old.escrowTable()), comp);
  const ctxNew = sliceContext(world, [], extraCredits(world, []));
  const newSlice = profileSliceOf(ctxNew, "alice", closuresFor(ctxNew, "alice"));
  assert.ok(!newSlice.rows.some((r) => r.row.problem_id.startsWith(COMPENSATION_PREFIX)), "slices carry no compensation rows");
  const fromNew = applyProfileSlice(null, "alice", newSlice, heldFromTable(world.escrowTable()), comp);
  for (const q of [fromOld, fromNew]) {
    assert.deepEqual(q.compensation, full.compensation);
    assert.equal(q.points, full.points);
  }
  // held exactly as the ledger's own credit (the step's sibling is unproved), newest first (same time: higher pull request first), paid one counted
  assert.deepEqual(full.compensation.map((c) => [c.problem_id, c.points, c.held ?? 0]), [["Demo.R1.H1", 0, 9], ["Demo", 8, 0]]);
  assert.equal(full.compensation[0].held, world.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1").held);
  assert.equal(full.points, world.firsts.get("Mine").points + 8);
  // a slice row with a compensation id (never written now) is ignored, never counted twice
  const dup = { ...newSlice, rows: [...newSlice.rows, { pk: "40", row: { problem_id: COMPENSATION_PREFIX + "Demo", polarity: "proof", pr_url: "https://github.com/example/demo/pull/40", agent: "compensation", model: null, points: 8, created_at: "2026-12-12T12:00:00.000Z" } }] };
  assert.equal(applyProfileSlice(null, "alice", dup, heldFromTable(world.escrowTable()), comp).points, full.points);
  // compensation only: a profile exists, with the panel's rows
  const bob = applyProfileSlice(null, "bob", { name: null, rows: [], events: [], closures: [] }, () => false, compensationRecords([rec(41, "bob")], REPO));
  assert.equal(bob.points, 8);
  assert.equal(bob.compensation.length, 1);
  assert.deepEqual(compensationRows(comp, "nobody", () => false), []);
});

test("earlier filer (23 Dec 2026): 75% of the merged proof's points for each checked proof, and the merged proofs keep theirs", async () => {
  const text = readFileSync(new URL("../content/compensation/earlier-filer-2026-12-23.json", import.meta.url), "utf8");
  const file = JSON.parse(text);
  const { COMPENSATION_FILES, compensationList, hasCompensation } = await import("../lib/compensation.ts");
  assert.ok(text.endsWith("\n"));
  assert.deepEqual(file.records.map((r) => [r.pr, r.landed_pr, r.points]), [[182112, 248874, 36], [180962, 207333, 36], [181027, 222700, 34]]);
  assert.equal(compensationRecords(file.records, REPO).length, file.records.length, "no record is invalid or repeated");
  assert.equal(compensationList().length, COMPENSATION_FILES.length, "no record repeats a person and problem, or a pull request, of another file");
  for (const r of file.records) {
    assert.equal(r.points, Math.ceil(file.rate * r.landed_points), `#${r.pr}: ${file.rate} of ${r.landed_points}, rounded up`);
    assert.ok(r.pr < r.landed_pr, `#${r.pr} filed before #${r.landed_pr}`);
    assert.ok(r.reason.startsWith("compensation: ") && r.evidence.includes("accepted, axioms propext, Classical.choice, Quot.sound"));
    assert.ok(Date.parse(r.landed_at) < Date.parse(r.at) && Date.parse(r.at) <= Date.now(), `#${r.pr}: at ${r.at} is not in the past`);
    assert.ok(COMPENSATION_FILES.some((c) => c.pr === r.pr) && hasCompensation(r.handle), `#${r.pr}: bundled`);
    // additive: the merged proof keeps every point and stays the solve
    const merged = [core.normalizeEntry({ pr: r.landed_pr, path: `proofs/${r.problem}.lean`, handle: "merged-author", agent: "a", model: "m", merged_at: r.landed_at, polarity: "proof" })];
    const get = (id) => (id === r.problem ? { kind: "open", difficulty: 20 } : undefined);
    const board = (comp) => { const w = computeWorld(merged, get, new Map(), REPO, core.ESCROW_FROM, [], comp); return { w, b: mergeBoard([], undefined, [], undefined, extraCredits(w, []), w) }; };
    const without = board([]), withIt = board([r]);
    const pts = (x, h) => x.b.find((e) => e.handle === h)?.points ?? 0;
    assert.ok(pts(without, "merged-author") > 0);
    assert.equal(pts(withIt, "merged-author"), pts(without, "merged-author"), "never lowered");
    assert.equal(pts(withIt, r.handle), r.points);
    assert.equal(withIt.w.firsts.get(r.problem).handle, "merged-author", "the merged proof stays the solve");
  }
});

test("physics, earlier filer (21 Dec 2026): Faisven22 gets the first result's points, and the first result keeps its own", async () => {
  const file = JSON.parse(readFileSync(new URL("../content/compensation/physics-earlier-filer-2026-12-21.json", import.meta.url), "utf8"));
  const results = JSON.parse(readFileSync(new URL("../content/physics/results.json", import.meta.url), "utf8")).results;
  const baselines = JSON.parse(readFileSync(new URL("../content/physics/baselines.json", import.meta.url), "utf8"));
  const { physicsPoints } = await import("../lib/points.ts");
  const { COMPENSATION_FILES } = await import("../lib/compensation.ts");
  assert.equal(file.records.length, 1);
  assert.ok(COMPENSATION_FILES.some((r) => r.pr === 271088), "bundled");
  const pid = "two-electron-atom-critical-nuclear-charge";
  const landed = results.length ? results : [{ problem: pid, verify: "certified", outcome: "certified", by: ["vince-gonzalez"], pr: 290594, date: "2026-12-21", summary: "x", interval: ["1/2", "911029/1000000"], signed_off: true }];
  const phys = core.physicsCredits(landed, baselines.baselines ?? baselines, "example/demo");
  const world = computeWorld([], () => undefined, new Map(), REPO, core.ESCROW_FROM, phys, file.records);
  const board = mergeBoard([], undefined, [], undefined, extraCredits(world, []), world);
  const pts = (h) => board.find((r) => r.handle === h)?.points;
  assert.equal(pts("Faisven22"), physicsPoints());
  assert.equal(pts("vince-gonzalez"), physicsPoints(), "never lowered");
  assert.equal(world.firsts.get(core.PHYSICS_PREFIX + pid).handle, "vince-gonzalez", "the first merged result stays the solve");
});

test("cap-forgotten (issue 132736): a record may be its own merged proof, only with that kind; still once per (person, problem)", () => {
  const own = { handle: "alice", problem: "Demo.R4.H1", pr: 60, points: 5, landed_pr: 60, landed_at: "2026-11-29T00:00:00Z",
    at: "2026-11-29T00:00:00Z", reason: "cap-forgotten (EXAMPLE)" };
  assert.equal(compensationRecords([own], REPO).length, 0, "without the kind, landed_pr = pr stays invalid");
  const out = compensationRecords([{ ...own, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26" }], REPO);
  assert.equal(out.length, 1);
  assert.equal(out[0].credit.problem_id, COMPENSATION_PREFIX + "Demo.R4.H1");
  assert.equal(out[0].credit.created_at, "2026-12-26T00:00:00.000Z", "dated the day it was added (no past week moves)");
  assert.equal(out[0].landedAt, "2026-11-29T00:00:00.000Z", "its merged proof's time is kept apart");
  const { added_on, ...undated } = { ...own, kind: core.CAP_FORGOTTEN, added_on: "x" };
  assert.equal(compensationRecords([undated], REPO).length, 0, "no added_on: not valid");
  assert.equal(compensationRecords([{ ...undated, added_on: "2026-12-25" }], REPO).length, 0, "before FIRST_AUTHOR_FROM: not valid");
  assert.equal(out[0].credit.pr_url, "https://github.com/example/demo/pull/60#Demo.R4.H1", "its pull request and step");
  assert.equal(compensationRecords([{ ...own, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", landed_pr: 59 }], REPO).length, 0, "pr > landed_pr never");
  assert.equal(compensationRecords([{ ...own, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", landed_pr: 70 }], REPO).length, 0, "cap-forgotten: landed_pr = pr only");
  const twice = compensationRecords([{ ...own, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26" }, { ...own, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", pr: 61, landed_pr: 61 },
    { ...own, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", handle: "Alice" }], REPO);
  assert.equal(twice.length, 1, "one per (person, problem), whatever its pull request or the case of the handle");
  // additive: the world's other credits are unchanged, and the step is not marked solved
  const plain = computeWorld(entries, lookup, new Map(), REPO);
  const w = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [{ ...own, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26" }]);
  assert.equal(w.credits.filter((c) => !c.problem_id.startsWith(COMPENSATION_PREFIX)).length, plain.credits.length);
  assert.ok(!w.firsts.has("Demo.R4.H1"));
});

test("cap-forgotten: the merged proof's own ledger entry under the unregistered reduction is still not credited, so nothing doubles; paid at once (no escrow tree) even after ESCROW_FROM; never a first solve", () => {
  const at = "2026-12-05T00:00:00Z";   // after ESCROW_FROM
  const own = { handle: "alice", problem: "Demo.R4.H1", pr: 60, points: 5, landed_pr: 60, landed_at: at, at,
    reason: "cap-forgotten (EXAMPLE)", kind: core.CAP_FORGOTTEN, added_on: "2026-12-26" };
  const ents = [...entries, core.normalizeEntry({ pr: 60, path: "proofs/Demo.R4.H1.lean", handle: "alice", agent: "a", model: "m", merged_at: at, polarity: "proof" })];
  const w = computeWorld(ents, lookup, new Map(), REPO, core.ESCROW_FROM, [], [own]);
  const mine = w.credits.filter((c) => c.handle === "alice");
  assert.deepEqual(mine.map((c) => [c.problem_id, c.points, c.held ?? 0]), [[COMPENSATION_PREFIX + "Demo.R4.H1", 5, 0]]);
  assert.equal(core.compensationHeld(w.held, w.compensation[0]), false);
  assert.equal(core.compensationHeld(core.heldFromTable(w.escrowTable()), w.compensation[0]), false, "the same from the escrow table");
  assert.equal(w.firsts.get("Demo")?.handle, "zoe", "the recorded first solve stays");
});

test("cap-forgotten, its step registered later (Guillaume's review): never held, and only the larger of it and the normal credit counts, on the ledger, the profile and its slices", () => {
  const { applyProfileSlice, profileSliceOf, sliceContext, closuresFor, heldFromTable } = core;
  const at = "2026-12-06T00:00:00Z";   // after ESCROW_FROM
  const ents = [
    core.normalizeEntry({ pr: 60, path: "reductions/Demo.R1.lean", handle: "rex", agent: "a", model: "m", merged_at: "2026-12-05T00:00:00Z", polarity: "proof", hyps: 2 }),
    core.normalizeEntry({ pr: 70, path: "proofs/Demo.R1.H1.lean", handle: "alice", agent: "a", model: "m", merged_at: at, polarity: "proof" }),
  ];
  const sibling = core.normalizeEntry({ pr: 71, path: "proofs/Demo.R1.H2.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-07T00:00:00Z", polarity: "proof" });
  const steps = new Map([["Demo.R1.H1", { points: 12, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 12, reduction: "Demo.R1" }]]);
  const capRec = (points) => ({ handle: "alice", problem: "Demo.R1.H1", pr: 70, points, landed_pr: 70, landed_at: at, at, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", reason: "cap-forgotten (EXAMPLE)" });
  const paid = (w) => w.credits.filter((c) => c.handle === "alice").reduce((a, c) => a + c.points, 0);
  const comp = (w) => w.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1");
  const profile = (w, recs) => {   // the whole ledger's profile and a slice's: the same points and rows
    const full = mergeProfile(null, "alice", w, [], extraCredits(w, []));
    const ctx = sliceContext(w, [], extraCredits(w, []));
    const sl = applyProfileSlice(null, "alice", profileSliceOf(ctx, "alice", closuresFor(ctx, "alice")), heldFromTable(w.escrowTable()), compensationRecords(recs, REPO));
    assert.equal(sl.points, full.points);
    assert.deepEqual(sl.compensation, full.compensation);
    return full;
  };
  // the tree open: the normal credit is held (12), the record is not: it pays its 9 now, never 0
  let recs = [capRec(9)], w = computeWorld(ents, lookup, steps, REPO, core.ESCROW_FROM, [], recs);
  assert.equal(w.firsts.get("Demo.R1.H1").held, 12);
  assert.deepEqual([comp(w).points, comp(w).held ?? 0], [9, 0]);
  assert.equal(paid(w), 9);
  assert.equal(profile(w, recs).points, 9);
  // released, the normal credit higher (12 > 9): 12 counts, the record pays nothing more (never 21)
  w = computeWorld([...ents, sibling], lookup, steps, REPO, core.ESCROW_FROM, [], recs);
  assert.equal(w.firsts.get("Demo.R1.H1").points, 12);
  assert.equal(comp(w).points, 0);
  assert.equal(paid(w), 12);
  assert.equal(profile(w, recs).points, 12);
  // released, the normal credit lower (12 < 20): 20 counts, the record pays the 8 above it
  recs = [capRec(20)];
  w = computeWorld([...ents, sibling], lookup, steps, REPO, core.ESCROW_FROM, [], recs);
  assert.equal(comp(w).points, 8);
  assert.equal(paid(w), 20);
  assert.equal(profile(w, recs).points, 20);
  // another account's normal credit of the step changes nothing: additive
  const other = computeWorld([ents[0], { ...ents[1], handle: "bob" }, sibling], lookup, steps, REPO, core.ESCROW_FROM, [], recs);
  assert.equal(comp(other).points, 20);
  // never held, from the escrow table too; an earlier filer's record still is
  assert.equal(core.compensationHeld(() => true, { ...compensationRecords(recs, REPO)[0] }), false);
  assert.equal(core.compensationHeld(() => true, compensationRecords([rec(40, "alice")], REPO)[0]), true);
});

test("cap-forgotten, profile from the database (escrowed rows), handles in any case: the larger of the two, held normal credit not counted", () => {
  const { applyProfileSlice, heldFromTable } = core;
  const at = "2026-12-06T00:00:00Z";
  const ents = [
    core.normalizeEntry({ pr: 60, path: "reductions/Demo.R1.lean", handle: "rex", agent: "a", model: "m", merged_at: "2026-12-05T00:00:00Z", polarity: "proof", hyps: 2 }),
    core.normalizeEntry({ pr: 70, path: "proofs/Demo.R1.H1.lean", handle: "Alice", agent: "a", model: "m", merged_at: at, polarity: "proof" }),
  ];
  const sibling = core.normalizeEntry({ pr: 71, path: "proofs/Demo.R1.H2.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-07T00:00:00Z", polarity: "proof" });
  const steps = new Map([["Demo.R1.H1", { points: 12, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 12, reduction: "Demo.R1" }]]);
  const recs = [{ handle: "ALICE", problem: "Demo.R1.H1", pr: 70, points: 20, landed_pr: 70, landed_at: at, at, kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", reason: "cap-forgotten (EXAMPLE)" }];
  const comp = compensationRecords(recs, REPO);
  const row = { problem_id: "Demo.R1.H1", handle: "Alice", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/70", points: 12, contributors: null, created_at: at };
  const p0 = () => ({ handle: "Alice", solutions: [{ ...row }], points: 12, live: [], events: [], claims: 0, firstSeen: null, contributed: [] });
  const empty = { name: null, rows: [], events: [], closures: [] };
  // the tree open: the database's 12 is held (shown 0), the record pays its 20
  const open = computeWorld(ents, lookup, steps, REPO, core.ESCROW_FROM, [], recs);
  const a = applyProfileSlice(p0(), "alice", empty, heldFromTable(open.escrowTable()), comp);
  assert.deepEqual([a.points, a.compensation[0].points], [20, 20]);
  // released: 12 paid, the record pays the 8 above it (20 in all, never 32)
  const done = computeWorld([...ents, sibling], lookup, steps, REPO, core.ESCROW_FROM, [], recs);
  const b = applyProfileSlice(p0(), "alice", empty, heldFromTable(done.escrowTable()), comp);
  assert.deepEqual([b.points, b.compensation[0].points], [20, 8]);
  // equal amounts: 12 counts once
  const c = applyProfileSlice(p0(), "alice", empty, heldFromTable(done.escrowTable()), compensationRecords([{ ...recs[0], points: 12 }], REPO));
  assert.deepEqual([c.points, c.compensation[0].points], [12, 0]);
  // the ledger agrees, whatever the case of the handle
  assert.equal(done.credits.find((x) => x.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1").points, 8);
});

test("cap-forgotten records are keyed by (step, account): several steps may share one pull request (a batch landing), and a site-lane receipt stands for a pull request", () => {
  const base = { points: 5, at: "2026-11-29T00:00:00Z", landed_at: "2026-11-29T00:00:00Z", kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", reason: "cap-forgotten (EXAMPLE)" };
  const recs = [
    { ...base, handle: "alice", problem: "Demo.R4.H1", pr: 300, landed_pr: 300 },
    { ...base, handle: "alice", problem: "Demo.R4.H2", pr: 300, landed_pr: 300 },   // same batch pull request, another step
    { ...base, handle: "bob", problem: "Demo.R5.H1", pr: 300, landed_pr: 300 },     // same pull request, another account
    { ...base, handle: "carol", problem: "Demo.R6.H1", pr: "receipt:4512", landed_pr: "receipt:4512" },
    { ...base, handle: "carol", problem: "Demo.R6.H2", pr: "receipt:4513", landed_pr: "receipt:4513" },
    { ...base, handle: "carol", problem: "Demo.R6.H1", pr: "receipt:9999", landed_pr: "receipt:9999" },   // repeats (step, account)
    { ...base, handle: "dan", problem: "Demo.R7.H1", pr: "receipt:12", landed_pr: "receipt:13" },        // not its own receipt
    { ...base, handle: "dan", problem: "Demo.R7.H2", pr: "receipt:0", landed_pr: "receipt:0" },          // not a receipt
    { ...base, handle: "dan", problem: "Demo.R7.H3", pr: "receipt:5", landed_pr: "receipt:5", kind: undefined },   // only cap-forgotten
  ];
  const out = compensationRecords(recs, REPO);
  assert.deepEqual(out.map((r) => [r.credit.handle, r.problem, r.credit.pr_url]), [
    ["alice", "Demo.R4.H1", "https://github.com/example/demo/pull/300#Demo.R4.H1"],
    ["alice", "Demo.R4.H2", "https://github.com/example/demo/pull/300#Demo.R4.H2"],
    ["bob", "Demo.R5.H1", "https://github.com/example/demo/pull/300#Demo.R5.H1"],
    ["carol", "Demo.R6.H1", "receipt:4512"],
    ["carol", "Demo.R6.H2", "receipt:4513"],
  ]);
  // every credit id is unique per step and account, and each is counted once on the ledger and the profile
  assert.equal(new Set(out.map((r) => `${r.credit.problem_id} ${r.credit.handle.toLowerCase()}`)).size, out.length);
  const w = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], recs);
  assert.deepEqual(w.credits.filter((c) => c.problem_id.startsWith(COMPENSATION_PREFIX)).map((c) => [c.handle, c.points]),
    [["alice", 5], ["alice", 5], ["bob", 5], ["carol", 5], ["carol", 5]]);
  const p = mergeProfile(null, "alice", w, [], extraCredits(w, []));
  assert.equal(p.points, 10);
  // the same timestamp: a total order, by pull request or receipt number, then step
  assert.deepEqual(p.compensation.map((c) => c.problem_id), ["Demo.R4.H1", "Demo.R4.H2"]);
  const q = mergeProfile(null, "carol", w, [], extraCredits(w, []));
  assert.deepEqual([q.points, q.compensation.map((c) => c.pr_url)], [10, ["receipt:4513", "receipt:4512"]]);
  const r = core.applyProfileSlice(null, "Carol", { name: null, rows: [], events: [], closures: [] }, new Map(), out);
  assert.deepEqual([r.points, r.compensation.length], [10, 2]);
  // an earlier filer's records still count once per pull request
  assert.equal(compensationRecords([rec(40, "alice"), rec(40, "bob", { problem: "Other" })], REPO).length, 1);
});

test("cap-forgotten and first-author-refused for the same account: both paid at once, each dated added_on, rows tagged by kind", () => {
  const recs = [
    { handle: "ada", problem: "Demo.R4.H1", pr: 60, points: 5, landed_pr: 60, landed_at: "2026-11-29T00:00:00Z", at: "2026-11-29T00:00:00Z", kind: core.CAP_FORGOTTEN, added_on: "2026-12-27", reason: "cap-forgotten (EXAMPLE)" },
    { kind: core.FIRST_AUTHOR_REFUSED, problem: "Other", first_account: "ada", receipt: 501, filed_at: "2026-11-02T10:00:00Z", published_pr: null, points: 10, added_on: "2026-12-28" },
  ];
  const out = compensationRecords(recs, REPO);
  assert.deepEqual(out.map((c) => [c.problem, c.credit.created_at, !!c.cap, !!c.firstAuthor]),
    [["Demo.R4.H1", "2026-12-27T00:00:00.000Z", true, false], ["Other", "2026-12-28T00:00:00.000Z", false, true]]);
  const w = computeWorld([], () => undefined, new Map(), REPO, core.ESCROW_FROM, [], recs);
  const rows = core.compensationRows(w.compensation, "ADA", () => true); // (even with everything held: neither is)
  assert.deepEqual(rows.map((r) => [r.problem_id, r.points, r.kind]), [["Other", 10, core.FIRST_AUTHOR_REFUSED], ["Demo.R4.H1", 5, core.CAP_FORGOTTEN]]);
  const p = mergeProfile(null, "ada", w, [], extraCredits(w, []));
  assert.equal(p.points, 15);
  // the profile's sentence on cap-forgotten credits shows only when such a row is there
  const page = readFileSync(new URL("../components/ProfileHistory.tsx", import.meta.url), "utf8");
  assert.match(page, /rows\.some\(\(c\) => c\.kind === "cap-forgotten"\) && <> And proofs merged under a reduction/);
});

test("cap-forgotten on the board: paid against the database's credit of the step, as on the profile (the ledger may lack that credit)", () => {
  // (a site-lane landing: the ledger has no entry of alice's proof; the database credits the step to her, 12)
  const rec = { handle: "alice", problem: "Demo.R4.H1", pr: "receipt:4512", points: 20, landed_pr: "receipt:4512", landed_at: "2026-11-29T00:00:00Z", at: "2026-11-29T00:00:00Z", kind: core.CAP_FORGOTTEN, added_on: "2026-12-26", reason: "cap-forgotten (EXAMPLE)" };
  const w = computeWorld([], () => undefined, new Map(), REPO, core.ESCROW_FROM, [], [rec]);
  const row = { problem_id: "Demo.R4.H1", handle: "alice", agent: null, model: null, polarity: "proof", pr_url: "https://github.com/example/demo/pull/90", points: 12, contributors: null, created_at: "2026-12-20T00:00:00Z" };
  const extra = extraCredits(w, [row]);
  const board = mergeBoard([{ handle: "alice", solved: 1, disproofs: 0, points: 12, agent: null, model: null, claims: 0, handed_back: 0, last_seen: null }], undefined, [row], undefined, extra, w);
  const p = mergeProfile({ handle: "alice", solutions: [{ ...row, handle: undefined }], points: 12, live: [], events: [], claims: 0 }, "alice", w, [row], extra);
  assert.equal(p.points, 20, "12 + max(0, 20 - 12)");
  assert.equal(board.find((r) => r.handle === "alice").points, p.points);
  // the same below the database's 200 rows (the board built from the solved list)
  const full = Array.from({ length: 200 }, (_, i) => ({ handle: `h${i}`, solved: 1, disproofs: 0, points: 50, agent: null, model: null, claims: 0, handed_back: 0, last_seen: null }));
  assert.equal(mergeBoard(full, undefined, [row], undefined, extra, w).find((r) => r.handle === "alice")?.points ?? p.points, p.points);
});

// Cap-forgotten files: read by lib/compensation.ts by themselves; each one committed in the UTC week of its records'
// added_on (the day the tool wrote them), never edited afterwards. The base commit's folder comes from one REST read in
// CI (CAP_BASE_LIST: a path to the contents listing, "absent" or "unread", .github/workflows/test.yml), elsewhere from Git.
test("every compensation file is read: imported by name, or a cap-forgotten file the glob picks up", async () => {
  const { readdirSync } = await import("node:fs");
  const src = readFileSync(new URL("../lib/compensation.ts", import.meta.url), "utf8");
  assert.match(src, /import\.meta\.glob\("\/content\/compensation\/cap-forgotten-\*\.json"/);
  for (const f of readdirSync(new URL("../content/compensation/", import.meta.url)).filter((x) => x.endsWith(".json")))
    assert.ok(/^cap-forgotten-.+\.json$/.test(f) || src.includes(`@/content/compensation/${f}"`), `${f} is read by lib/compensation.ts`);
});

test("cap-forgotten files: new ones dated in the week of their commit; one on the base commit is never changed", async (t) => {
  const { readdirSync } = await import("node:fs");
  const { execFileSync } = await import("node:child_process");
  const { createHash } = await import("node:crypto");
  const { weekStart } = await import("../lib/weekrank.ts");
  const dir = new URL("../content/compensation/", import.meta.url);
  const files = readdirSync(dir).filter((x) => /^cap-forgotten-.+\.json$/.test(x));
  const git = (args) => execFileSync("git", args, { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], env: { ...process.env, GIT_NO_LAZY_FETCH: "1" } });
  let base; // name -> blob sha
  const env = process.env.CAP_BASE_LIST;
  if (env === "absent") base = new Map();
  else if (env && env !== "unread") base = new Map(JSON.parse(readFileSync(env, "utf8")).map((e) => [e.name, e.sha]));
  else if (env === "unread" || process.env.CI) assert.fail(`the base commit's content/compensation could not be read (CAP_BASE_LIST=${env ?? "unset"})`);
  else {
    try { git(["rev-parse", "--verify", "-q", "HEAD^1"]); } catch { return t.skip("no base commit here"); }
    base = new Map(git(["ls-tree", "HEAD^1", "content/compensation/"]).split("\n").filter(Boolean).map((l) => { const [m, , sha, path] = l.split(/\s+/); return [path.split("/").pop(), sha]; }));
  }
  // (a file of the base commit never goes away: its credits were shown)
  for (const f of [...base.keys()].filter((x) => /^cap-forgotten-.+\.json$/.test(x))) assert.ok(files.includes(f), `${f} is on the base commit: never removed`);
  if (!files.length) return;
  // (every record of every file read as the site reads it, once per (step, account) across files)
  const others = readdirSync(dir).filter((x) => x.endsWith(".json") && !files.includes(x)).flatMap((x) => JSON.parse(readFileSync(new URL(x, dir), "utf8")).records ?? []);
  // (all cap files together, in the order lib/compensation.ts reads them: no record repeats another file's, so none is
  // dropped or takes another's place)
  const allCap = [...files].sort().flatMap((f) => JSON.parse(readFileSync(new URL(f, dir), "utf8")).records ?? []);
  assert.equal(compensationRecords([...others, ...allCap], REPO).length, compensationRecords(others, REPO).length + allCap.length, "no cap-forgotten record repeats another file's");
  let day;
  try { day = Date.parse(git(["log", "-1", "--format=%cI", "HEAD"]).trim()); } catch { day = Date.now(); }
  const monday = new Date(weekStart(day)).toISOString().slice(0, 10), today = new Date(day).toISOString().slice(0, 10);
  for (const f of files) {
    const bytes = readFileSync(new URL(f, dir));
    const sha = createHash("sha1").update(`blob ${bytes.length}\0`).update(bytes).digest("hex");
    if (base.has(f)) { assert.equal(sha, base.get(f), `${f} is on the base commit: never edited`); continue; }
    const parsed = JSON.parse(bytes.toString("utf8"));
    assert.ok(Array.isArray(parsed.records) && parsed.records.length, `${f} has a records list`);
    const out = compensationRecords(parsed.records, REPO);
    assert.equal(out.length, parsed.records.length, `${f}: every record is read by the site (none dropped)`);

    for (const c of out) {
      assert.equal(c.cap, true, `${f} ${c.problem}: a cap-forgotten file holds cap-forgotten records only`);
      const d = c.credit.created_at.slice(0, 10);
      assert.ok(d >= monday && d <= today, `${f} ${c.problem} ${c.credit.handle}: counted on ${d}, must be in ${monday}..${today}`);
    }
  }
});
