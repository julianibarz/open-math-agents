import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import test from "node:test";
import { correctionId, correctionChains, correctionHeaderErrors } from "../lib/corrections.ts";
import { langFile } from "../scripts/build_i18n.mjs";

const ROOT = fileURLToPath(new URL("../", import.meta.url));
const FLAGS = ["--experimental-strip-types", "--no-warnings"];
const san = id => "S_" + id.replace(/[^A-Za-z0-9]/g, "_");
const statement = (id, header = "") => `${header}import Mathlib\nnamespace OMA.${san(id)}\ntheorem main : ∀ n : Nat, n + 0 = n := by sorry\nend OMA.${san(id)}\n`;
function write(dir, name, value) {
  const file = path.join(dir, name);
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, typeof value === "string" || Buffer.isBuffer(value) ? value : JSON.stringify(value));
}
function fixture(t) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "corrections-build-"));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  for (const folder of ["scripts", "lib", "docs/oeis-v2"]) fs.cpSync(path.join(ROOT, folder), path.join(dir, folder), { recursive: true });
  write(dir, "package.json", { type: "module" });
  fs.mkdirSync(path.join(dir, "public"));
  const p = { id: "sample", title: "Example title", source: "Example source", kind: "unformalized", fields: ["Number Theory"], tags: ["example"],
    difficulty: 68, prize: "$125", statement: "An example statement.", ref: "https://example.invalid/source", authors: ["A"], license: "Example licence",
    category: "unformalized", erdos: null, erdosState: null, forumPosts: 2, decl: "", module: "", lean: "", file: "", line: 0 };
  write(dir, "data/catalog.json", { meta: { upstreamCommit: "0123456789abcdef", upstream: "example", license: "Example", counts: { open: 0, known: 1, warmup: 0 }, total: 1 },
    problems: [{ ...p, id: "known", kind: "known", category: "known", decl: "Known.main", module: "FormalConjectures.Known", file: "Known.lean" }] });
  write(dir, "data/extra.json", { meta: {}, problems: [p, { ...p, id: "waiting" }] });
  write(dir, "data/extra2.json", { meta: {}, rows: [], sources: [], licenses: {} });
  write(dir, "data/extra3.json.gz", gzipSync(JSON.stringify({ meta: { total: 1 }, rows: [[42, "Example question", ["Algebra"], ["algebra"], 10, 100, 2, "2020-01-01", "B", "Example text"]] })));
  write(dir, "data/status_overrides.json", { entries: [] });
  write(dir, "data/fc_files.json.gz", gzipSync("{}"));
  write(dir, "content/open_review.json", { known: {} });
  for (const id of ["sample", "known", "mo-42"]) write(dir, `statements/${id}.lean`, statement(id));
  return dir;
}
function run(dir, script) {
  return execFileSync(process.execPath, [...FLAGS, `scripts/${script}.mjs`], { cwd: dir, env: { ...process.env, NEXT_PUBLIC_HISTORY: "0", NEXT_PUBLIC_CS: "0", NEXT_PUBLIC_CHEMISTRY: "0" }, encoding: "utf8" });
}
function build(dir) { run(dir, "build_statements"); run(dir, "build_data"); }
const read = (dir, file) => JSON.parse(fs.readFileSync(path.join(dir, file), "utf8"));
function hashes(dir) {
  const files = ["data/statements.json", ...fs.readdirSync(path.join(dir, "data/gen")).map(f => `data/gen/${f}`), ...fs.readdirSync(path.join(dir, "public")).map(f => `public/${f}`)];
  return Object.fromEntries(files.sort().map(f => [f, createHash("sha256").update(fs.readFileSync(path.join(dir, f))).digest("hex")]));
}
function details(dir) {
  // Execute the actual D1 SQL in local SQLite, including its full-text tables.
  return JSON.parse(execFileSync("python3", ["-I", "-c", `import sqlite3,json,sys; c=sqlite3.connect(':memory:'); c.executescript(open(sys.argv[1]).read()); print(json.dumps({i:json.loads(s) for i,s in c.execute("select id,group_concat(data, '') from (select * from problem order by id,part) group by id")}))`, path.join(dir, "data/gen/catalog.sql")], { encoding: "utf8" }));
}

test("IDs, parents and newest editions use numeric order and one original base", () => {
  assert.deepEqual(correctionId("problem-c2"), { base: "problem", k: 2, parent: "problem" });
  assert.deepEqual(correctionId("problem-c10"), { base: "problem", k: 10, parent: "problem-c9" });
  // (one suffix: a problem whose own id ends in -c7 is a base like any other)
  assert.deepEqual(correctionId("shannon-c7-c2"), { base: "shannon-c7", k: 2, parent: "shannon-c7" });
  const odd = correctionChains(["shannon-c7", "shannon-c7-c2"]);
  assert.equal(odd.newest("shannon-c7"), "shannon-c7-c2");
  assert.equal(correctionChains(["shannon-c7"]).newest("shannon-c7"), "shannon-c7", "an ordinary id ending in -c7 is no correction");
  for (const id of ["problem", "problem-c1", "problem-c02", "problem-c100"]) assert.equal(correctionId(id), null);
  const ids = ["problem", ...Array.from({ length: 98 }, (_, i) => `problem-c${i + 2}`)].reverse();
  const chain = correctionChains(ids);
  assert.equal(chain.newest("problem"), "problem-c99");
  assert.equal(chain.parent("problem-c3"), "problem-c2");
  assert.equal(chain.next("problem"), "problem-c2");
  assert.equal(chain.superseded("problem-c2.R1.H1.R2.H3"), true);
  assert.equal(chain.superseded("problem-c99"), false);
  assert.equal(chain.newest("other"), "other");
});

test("correction headers admit only the exact relationship", () => {
  const ids = new Set(["sample"]);
  assert.deepEqual(correctionHeaderErrors("sample-c2", "-- corrects: sample\nimport Mathlib", ids), []);
  for (const source of ["import Mathlib", "-- corrects: other", "-- corrects: sample\n-- difficulty: 100", "-- corrects: sample\n-- corrects: sample"])
    assert.ok(correctionHeaderErrors("sample-c2", source, ids).length);
  assert.ok(correctionHeaderErrors("sample", "-- corrects: other", ids).length);
  assert.ok(correctionHeaderErrors("sample-c2", "-- corrects: sample", new Set()).length);
});

test("without correction files every generated output matches the main baseline byte for byte", t => {
  const dir = fixture(t);
  build(dir);
  const baseline = read(ROOT, "tests/corrections-baseline.json");
  assert.deepEqual(hashes(dir), baseline.build);
});

test("corrections inherit every card and D1 metadata field, including processed kind and difficulty", t => {
  const dir = fixture(t);
  // Review processing must happen before inheritance.
  write(dir, "content/open_review.json", { known: { sample: {} } });
  build(dir);
  const before = { cards: read(dir, "data/gen/cards.json"), details: details(dir), statements: read(dir, "data/statements.json") };
  for (const base of ["sample", "known", "mo-42"]) {
    for (let k = 2; k <= 10; k++) {
      const id = `${base}-c${k}`, parent = k === 2 ? base : `${base}-c${k - 1}`;
      write(dir, `statements/${id}.lean`, statement(id, `-- corrects: ${parent}\n`));
    }
  }
  build(dir);
  const cards = read(dir, "data/gen/cards.json"), rows = new Map(cards.rows.map(r => [r[0], r])), d = details(dir), statements = read(dir, "data/statements.json");
  for (const row of before.cards.rows) assert.deepEqual(rows.get(row[0]), row);
  for (const id of Object.keys(before.statements)) assert.deepEqual(statements[id], before.statements[id]);
  for (const id of Object.keys(before.details)) assert.deepEqual(d[id], before.details[id]);
  for (const base of ["sample", "known", "mo-42"]) {
    for (let k = 2; k <= 10; k++) {
      const id = `${base}-c${k}`, parent = k === 2 ? base : `${base}-c${k - 1}`;
      assert.deepEqual(rows.get(id).slice(1, 11), rows.get(parent).slice(1, 11), id);
      assert.equal(rows.get(id)[11], `OMA.${san(id)}.main`);
      const changed = new Set(["lean", "module", "file", "formalizedHere"]);
      for (const [key, value] of Object.entries(d[parent])) if (!changed.has(key)) assert.deepEqual(d[id][key], value, `${id}.${key}`);
      assert.equal(d[id].module, `OMAStatements.${san(id)}`);
      assert.equal(d[id].file, `statements/${id}.lean`);
      assert.equal(d[id].formalizedHere, true);
      assert.equal(statements[id].corrects, parent);
    }
  }
  assert.equal(cards.kinds[rows.get("sample-c2")[3]], "known");
  assert.equal(cards.corrections.length, 27);
});

test("build refuses a correction with extra metadata, a missing parent or an incorrect relationship", t => {
  const dir = fixture(t);
  // (a file without the corrects line is an ordinary statement to the build, as today; the lint refuses it, tests/test_corrections.py)
  for (const header of ["-- corrects: sample\n-- title: Replacement\n", "-- corrects: other\n"]) {
    write(dir, "statements/sample-c2.lean", statement("sample-c2", header));
    const r = spawnSync(process.execPath, [...FLAGS, "scripts/build_statements.mjs"], { cwd: dir, encoding: "utf8" });
    assert.notEqual(r.status, 0);
    assert.match(r.stderr, /header|first line/);
  }
  write(dir, "statements/sample-c2.lean", statement("sample-c2", "-- corrects: sample\n"));
  fs.rmSync(path.join(dir, "statements/sample.lean"));
  const r = spawnSync(process.execPath, [...FLAGS, "scripts/build_statements.mjs"], { cwd: dir, encoding: "utf8" });
  assert.notEqual(r.status, 0);
  assert.match(r.stderr, /parent statements\/sample.lean must exist/);
});

test("language asset bytes are unchanged without corrections and include the translations once published", t => {
  const dir = fixture(t), dictionaries = new Map();
  for (const code of ["es", "fr", "hi", "it", "pt", "zh"]) {
    const real = read(ROOT, `content/i18n/${code}.json`);
    const table = { Statement: real.Statement, "Corrects <a>{id}</a>": real["Corrects <a>{id}</a>"], "Corrected by <a>{id}</a>": real["Corrected by <a>{id}</a>"] };
    dictionaries.set(code, table);
    write(dir, `content/i18n/${code}.json`, table);
  }
  const languages = () => execFileSync(process.execPath, [...FLAGS, "--input-type=module", "-e", "import { build } from './scripts/build_i18n.mjs'; build(true, true);"], { cwd: dir });
  for (const exists of [false, true]) {
    if (exists) write(dir, "data/statements.json", { sample: {} });
    languages();
    for (const [code, table] of dictionaries) assert.equal(fs.readFileSync(path.join(dir, `data/gen/i18n/${code}.js`), "utf8"), langFile(code, { Statement: table.Statement }));
  }
  write(dir, "data/statements.json", { sample: {}, "sample-c2": { corrects: "sample" } });
  languages();
  for (const [code, table] of dictionaries) assert.equal(fs.readFileSync(path.join(dir, `data/gen/i18n/${code}.js`), "utf8"), langFile(code, table));
});
