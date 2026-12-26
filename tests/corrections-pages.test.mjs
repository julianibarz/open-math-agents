import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";
import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";

const plain = process.env.CORRECTIONS_FIXTURE === "plain";
process.env.NEXT_PUBLIC_LANGS = "1";
const S = (globalThis.__brief = { solved: [], at: null, unread: false, outcome: "open", stop: null, reported: async () => [] });
const OriginalDate = Date;
globalThis.Date = class extends OriginalDate {
  constructor(...args) { super(...(args.length ? args : ["2026-12-26T12:00:00Z"])); }
  static now() { return OriginalDate.parse("2026-12-26T12:00:00Z"); }
};
const STUBS = {
  "server-only": "",
  "@/lib/catalog": `const P = { id: "Demo.one", decl: "Demo.one", title: "EXAMPLE ONLY", kind: "open", source: "test", fields: ["x"], difficulty: 30, statement: "EXAMPLE", lean: "theorem Demo.one : True", module: "M", file: "f.lean", line: 1 };
    export const PROBLEMS = [P, ...${plain ? "[]" : '[{...P, id: "Demo.one-c2", corrects: "Demo.one"}, {...P, id: "Demo.one-c3", corrects: "Demo.one-c2"}]'}], META = {}, KIND_LABEL = { open: "Open" }, getProblem = (id) => PROBLEMS.find(p => p.id === id), getFull = async (id) => getProblem(id) ?? null, getFullMany = async () => [], prizeOf = () => null, answerPlaceholder = () => null,
      skeleton = () => "", statementSkeleton = () => "", proofPath = () => "proofs/Demo.one.lean";`,
  "@/lib/d1": "export const upstreamFileFromDb = async () => null;",
  "@/lib/stepinfo": "export const findStep = async () => null;",
  "@/lib/team": "export const deadEnds = async () => [], getBoard = async () => null;",
  "@/lib/db": "export const getEvents = async () => [], getLiveMap = async () => new Map(), getSolvedNearKept = async () => ({ rows: globalThis.__brief.solved, at: globalThis.__brief.at, unread: globalThis.__brief.unread }), getStepTree = async () => ({ steps: [] }), isActive = async () => true;",
  "@/lib/outcome": "export const outcomeOf = () => globalThis.__brief.outcome;",
  "@/lib/reported": "export const reportedIds = () => globalThis.__brief.reported();",
  "@/lib/handoutstop": "export const handoutStop = () => globalThis.__brief.stop;",
  "@/lib/points": "export const points = () => 10;",
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "https://example.invalid/repo";`,
};
registerHooks({
  resolve(s, ctx, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, ctx);
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" } : next(url, ctx)),
});
const { buildBrief } = await import("../lib/pack.ts");
const { correctionNotices } = await import("../lib/statement-corrections.ts");
const { tr, sentenceId } = await import("../lib/i18n.ts");
const html = id => correctionNotices(id).map(p => `<p class="callout">${p.dangerouslySetInnerHTML.__html}</p>`).join("");

test("no correction files: page rendering is untouched and agent brief bytes match main", async () => {
  if (!plain) {
    execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", "--test", "--test-name-pattern=^no correction files:", new URL(import.meta.url).pathname],
      { env: { ...process.env, CORRECTIONS_FIXTURE: "plain" }, stdio: "pipe" });
    return;
  }
  assert.deepEqual(correctionNotices("Demo.one"), []);
  assert.equal(html("Demo.one"), "");
  const baseline = JSON.parse(readFileSync(new URL("./corrections-baseline.json", import.meta.url), "utf8"));
  assert.equal(createHash("sha256").update(await buildBrief("Demo.one")).digest("hex"), baseline.brief);
  const page = readFileSync(new URL("../app/p/[id]/page.tsx", import.meta.url), "utf8");
  assert.match(page, /if \(correctionNotes.length\) body =/);
});

test("original, intermediate and latest pages link to their adjacent statements", () => {
  assert.equal(html("Demo.one"), '<p class="callout">Corrected by <a href="/p/Demo.one-c2">Demo.one-c2</a></p>');
  assert.equal(html("Demo.one-c2"), '<p class="callout">Corrects <a href="/p/Demo.one">Demo.one</a></p><p class="callout">Corrected by <a href="/p/Demo.one-c3">Demo.one-c3</a></p>');
  assert.equal(html("Demo.one-c3"), '<p class="callout">Corrects <a href="/p/Demo.one-c2">Demo.one-c2</a></p>');
  assert.equal(html("unrelated"), "");
});

test("agent briefs show both directions without replacing the original proof target", async () => {
  const base = await buildBrief("Demo.one"), middle = await buildBrief("Demo.one-c2"), latest = await buildBrief("Demo.one-c3");
  assert.match(base, /Corrected by Demo.one-c2: https:\/\/example.invalid\/p\/Demo.one-c2/);
  assert.match(middle, /Corrects Demo.one: https:\/\/example.invalid\/p\/Demo.one\nCorrected by Demo.one-c3:/);
  assert.match(latest, /Corrects Demo.one-c2: https:\/\/example.invalid\/p\/Demo.one-c2/);
  for (const text of [base, middle, latest]) assert.match(text, /Prove or refute Demo.one/);
  const route = readFileSync(new URL("../app/p/[id]/agent.txt/route.ts", import.meta.url), "utf8");
  assert.match(route, /text = await buildBrief\(id\)/);
});

test("all six locale dictionaries preserve the link and identifier, using the existing i18n marks", () => {
  const keys = ["Corrects <a>{id}</a>", "Corrected by <a>{id}</a>"];
  for (const locale of ["es", "fr", "hi", "it", "pt", "zh"]) {
    const table = JSON.parse(readFileSync(new URL(`../content/i18n/${locale}.json`, import.meta.url), "utf8"));
    for (const key of keys) {
      const translated = table[key];
      assert.equal(typeof translated, "string", `${locale}: ${key}`);
      assert.notEqual(translated, key);
      assert.equal((translated.match(/<a>\{id\}<\/a>/g) ?? []).length, 1);
      assert.match(tr(translated, { a: "/p/sample" }, { id: "sample" }).dangerouslySetInnerHTML.__html, /<a href="\/p\/sample">sample<\/a>/);
    }
  }
  const notices = correctionNotices("Demo.one-c2");
  for (let i = 0; i < keys.length; i++) assert.equal(notices[i]["data-t"], sentenceId(keys[i]));
});

