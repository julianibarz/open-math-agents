// The merged file a credit needs (lib/mergedsource.ts): GitHub's copy at the merge commit when GitHub answers, else the
// trusted credit workflow's copy, only when it hashes to the git blob id sent with it. No network, no database.
// Run: node --experimental-strip-types --test tests/mergedsource.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { gitBlobSha, claimedSource, mergedSource, kvSourceTrust, TRUST_OFF_KEY, AUDIT_ONE_IN } from "../lib/mergedsource.ts";

const hashObject = (text) => execFileSync("git", ["hash-object", "--stdin"], { input: text }).toString().trim();
const URL = "https://raw.githubusercontent.com/o/r/" + "a".repeat(40) + "/reductions/X.R1.lean";
const SRC = "theorem OMA.h1 : 1 + 1 = 2 := rfl\n-- ℕ, ≠ and a tab\there\n";

test("gitBlobSha is git's blob id (UTF-8 bytes, no trailing newline added)", async () => {
  for (const text of [SRC, "", "no newline at the end", "crlf\r\nline\r\n"]) assert.equal(await gitBlobSha(text), hashObject(text));
});

test("claimedSource: only a string that hashes to the blob id sent with it", async () => {
  const blob = hashObject(SRC);
  assert.deepEqual(await claimedSource({ source: SRC, sourceBlob: blob }), { source: SRC, blob });
  assert.equal(await claimedSource({ source: SRC + " ", sourceBlob: blob }), null);
  assert.equal(await claimedSource({ source: SRC, sourceBlob: blob.toUpperCase() }), null);
  assert.equal(await claimedSource({ source: SRC }), null);
  assert.equal(await claimedSource({ source: 1, sourceBlob: blob }), null);
  assert.equal(await claimedSource({}), null);
  assert.equal(await claimedSource(null), null);
});

const answer = (status, body = "") => async () => new Response(status === 200 ? body : "busy", { status });

test("mergedSource: GitHub's copy when it answers, and it wins over a different payload copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  assert.deepEqual(await mergedSource(URL, null, answer(200, "from github")), { ok: true, src: "from github", from: "github" });
  const errors = [];
  const original = console.error;
  console.error = (...a) => errors.push(a.join(" "));
  try {
    assert.deepEqual(await mergedSource(URL, claimed, answer(200, "tampered")), { ok: true, src: "tampered", from: "github" });
    assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC)), { ok: true, src: SRC, from: "github" });
  } finally {
    console.error = original;
  }
  assert.equal(errors.length, 1);
});

test("mergedSource: GitHub refusing (429, 404 before the CDN has the commit, 5xx) or failing falls back to the payload copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  for (const status of [429, 404, 502]) {
    assert.deepEqual(await mergedSource(URL, claimed, answer(status)), { ok: true, src: SRC, from: "payload" });
    // Without one, the status for the retryable 503 github_unavailable, as before.
    assert.deepEqual(await mergedSource(URL, null, answer(status)), { ok: false, status });
  }
  const broken = async () => { throw new TypeError("network"); };
  assert.deepEqual(await mergedSource(URL, claimed, broken), { ok: true, src: SRC, from: "payload" });
  assert.deepEqual(await mergedSource(URL, null, broken), { ok: false, status: 0 });
});

test("mergedSource: a hanging GitHub is cut short when the payload has a copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const seen = [];
  const hang = (url, init) => new Promise((_, reject) => {
    seen.push(init.cache);
    init.signal.addEventListener("abort", () => reject(init.signal.reason));
  });
  const started = Date.now();
  const keep = setInterval(() => {}, 1000); // AbortSignal.timeout's timer does not hold Node's event loop open
  try {
    assert.deepEqual(await mergedSource(URL, claimed, hang), { ok: true, src: SRC, from: "payload" });
  } finally {
    clearInterval(keep);
  }
  const took = Date.now() - started;
  assert.ok(took >= 2500 && took < 6000, `took ${took} ms`);
  assert.deepEqual(seen, ["no-store"]);
});

// Phase C1b: OMA_MERGED_SOURCE_TRUST. An authenticated copy stands for GitHub's except in a 1% audit; an audit that
// finds a different copy turns the trust off (KV key) and alerts.
function memoryKV(values = {}) {
  const kv = { values: { ...values }, reads: 0, puts: [], broken: false,
    async get(k) { kv.reads++; if (kv.broken) throw new Error("kv down"); return k in kv.values ? kv.values[k] : null; },
    async put(k, v) { kv.puts.push([k, v]); kv.values[k] = v; } };
  return kv;
}
const never = async () => { throw new Error("GitHub must not be read"); };
async function quiet(fn) {
  const errors = [];
  const original = console.error;
  console.error = (...a) => errors.push(a.join(" "));
  try { return [await fn(), errors]; } finally { console.error = original; }
}

test("trust: off unless the switch is 1, and then exactly today's reads (a mismatch alerts nothing, stores nothing)", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  for (const value of [undefined, "", "0", "true", 1.5]) {
    const kv = memoryKV();
    const trust = kvSourceTrust(() => kv, value, () => 0.5);
    assert.equal(await trust.on(), false);
    assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), trust), { ok: true, src: SRC, from: "github" });
    const [got, errors] = await quiet(() => mergedSource(URL, claimed, answer(200, "tampered"), trust));
    assert.deepEqual(got, { ok: true, src: "tampered", from: "github" });
    assert.equal(errors.length, 1);                       // today's log line only, no ALERT
    assert.ok(!errors[0].includes("ALERT"));
    assert.deepEqual(kv.puts, []);
    assert.equal(kv.reads, 0);
    assert.deepEqual(await mergedSource(URL, claimed, answer(429), trust), { ok: true, src: SRC, from: "payload" });
  }
});

test("trust: on, an authenticated copy is used without reading GitHub; no copy reads GitHub as before", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const trust = kvSourceTrust(() => memoryKV(), "1", () => 0.5);
  assert.deepEqual(await mergedSource(URL, claimed, never, trust), { ok: true, src: SRC, from: "trusted" });
  assert.deepEqual(await mergedSource(URL, null, answer(200, "gh"), trust), { ok: true, src: "gh", from: "github" });
  assert.deepEqual(await mergedSource(URL, null, answer(429), trust), { ok: false, status: 429 });
  // the route passes no trust for a caller without a verified workflow token (a maintainer's copy)
  assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), null), { ok: true, src: SRC, from: "github" });
});

test("trust: one credit in 100 is audited against GitHub", async () => {
  assert.equal(AUDIT_ONE_IN, 100);
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  let reads = 0;
  const github = async () => { reads++; return new Response(SRC, { status: 200 }); };
  let n = 0;
  const trust = kvSourceTrust(() => memoryKV(), "1", () => ((n++ * 37) % 1000) / 1000);
  const from = { trusted: 0, github: 0 };
  for (let i = 0; i < 1000; i++) from[(await mergedSource(URL, claimed, github, trust)).from]++;
  assert.equal(reads, 10);
  assert.deepEqual(from, { trusted: 990, github: 10 });
  // an audit GitHub does not answer decides nothing: the authenticated copy, the trust stays on
  const audited = kvSourceTrust(() => memoryKV(), "1", () => 0);
  assert.deepEqual(await mergedSource(URL, claimed, answer(503), audited), { ok: true, src: SRC, from: "payload" });
  assert.equal(await audited.on(), true);
});

test("trust: an audit mismatch turns the trust off for good, alerts, and that credit uses GitHub's copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  let audit = true;
  const trust = kvSourceTrust(() => kv, "1", () => (audit ? 0 : 0.5));
  const [got, errors] = await quiet(() => mergedSource(URL, claimed, answer(200, "github's copy"), trust));
  assert.deepEqual(got, { ok: true, src: "github's copy", from: "github" });
  assert.ok(errors.some((e) => e.startsWith("ALERT merged-source trust turned off")));
  assert.equal(kv.puts.length, 1);
  assert.equal(kv.puts[0][0], TRUST_OFF_KEY);
  const stored = JSON.parse(kv.puts[0][1]);
  assert.equal(stored.off, true);
  assert.equal(stored.claimedBlob, hashObject(SRC));
  assert.equal(stored.githubBlob, hashObject("github's copy"));
  audit = false;
  assert.equal(await trust.on(), false);
  let reads = 0;
  const github = async () => { reads++; return new Response(SRC, { status: 200 }); };
  assert.deepEqual(await mergedSource(URL, claimed, github, trust), { ok: true, src: SRC, from: "github" });
  assert.equal(reads, 1);
  // another isolate reads the stored key: off there too
  const other = kvSourceTrust(() => kv, "1", () => 0.5);
  assert.equal(await other.on(), false);
  assert.deepEqual(await mergedSource(URL, claimed, github, other), { ok: true, src: SRC, from: "github" });
  // a KV write that fails still turns this isolate off
  const failing = memoryKV();
  failing.put = async () => { throw new Error("kv down"); };
  const isolate = kvSourceTrust(() => failing, "1", () => 0);
  const [, failed] = await quiet(() => mergedSource(URL, claimed, answer(200, "x"), isolate));
  assert.equal(await isolate.on(), false);
  assert.ok(failed.some((e) => e.includes("could not be stored")));
});

test("trust: KV unreadable or missing means not trusted; a read serves a minute", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const down = memoryKV();
  down.broken = true;
  const trust = kvSourceTrust(() => down, "1", () => 0.5);
  assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), trust), { ok: true, src: SRC, from: "github" });
  assert.equal(await kvSourceTrust(() => null, "1").on(), false);
  let clock = 0;
  const kv = memoryKV();
  const cached = kvSourceTrust(() => kv, "1", () => 0.5, () => clock);
  assert.equal(await cached.on(), true);
  assert.equal(await cached.on(), true);
  assert.equal(kv.reads, 1);
  kv.values[TRUST_OFF_KEY] = '{"off":true}';   // an operator (or another isolate's audit) turns it off
  clock = 59_000;
  assert.equal(await cached.on(), true);
  clock = 61_000;
  assert.equal(await cached.on(), false);
  assert.equal(kv.reads, 2);
});
