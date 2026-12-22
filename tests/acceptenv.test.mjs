// lib/acceptenv.ts, the Worker settings of the credit at hz1 acceptance, with "cloudflare:workers" stubbed (env from
// globalThis.__env): MAIN_INDEX_MAX_AGE_MS is clamped to the 30 min the index's freshness is defined by (r3 review P2:
// a larger setting made the accept take a main confirmed hours ago as fresh).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptenv.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});
const { acceptShadowEnv, acceptMirrorEnv, mirrorFinalCreditOn, acceptCreditLive, acceptHoldsEnv } = await import("../lib/acceptenv.ts");
const { MAIN_INDEX_MAX_AGE_MS } = await import("../lib/mainindex.ts");

test("r3 review P2: MAIN_INDEX_MAX_AGE_MS is clamped to 30 min; a smaller one is kept; a bad one is the default", () => {
  assert.equal(MAIN_INDEX_MAX_AGE_MS, 30 * 60_000);
  const age = (v) => { globalThis.__env = { OMA_ACCEPT_SHADOW: "1", SUBMISSIONS: {}, MAIN_INDEX_MAX_AGE_MS: v }; return acceptShadowEnv().maxAgeMs; };
  assert.equal(age("86400000"), 30 * 60_000, "a day: clamped");
  assert.equal(age("1800001"), 30 * 60_000, "a ms over: clamped");
  assert.equal(age("600000"), 600_000, "10 min: kept");
  for (const v of [undefined, "", "0", "-5", "abc", "1.5"]) assert.equal(age(v), 30 * 60_000, String(v));
});

test('Build C switch is OFF unless exactly 1; shadow alone never enables live credit', () => {
  for (const v of [undefined, '', '0', 'true']) {
    globalThis.__env = { SUBMISSIONS: {}, OMA_ACCEPT_SHADOW: '1', OMA_MIRROR_FINAL_CREDIT: v };
    assert.equal(acceptShadowEnv().mirrorFinal, false);
    globalThis.__env.OMA_ACCEPT_CREDIT = '1';
    assert.equal(acceptCreditLive(), true, 'C off preserves legacy live acceptance');
    assert.equal(acceptShadowEnv().credit, true);
  }
  globalThis.__env = { SUBMISSIONS: {}, OMA_ACCEPT_SHADOW: '1', OMA_MIRROR_FINAL_CREDIT: '1', OMA_PUBLISHER_MIRROR:'1', OMA_MAIN_WRITER:'sole-publisher' };
  assert.equal(acceptShadowEnv().mirrorFinal, true);
  assert.equal(acceptShadowEnv().credit, false);
});

test('Build C drain settings do not enable new accepts while intake and shadow are off', () => {
  globalThis.__env = {SUBMISSIONS:{}, OMA_MIRROR_FINAL_CREDIT:'1', OMA_PUBLISHER_MIRROR:'1', OMA_MAIN_WRITER:'sole-publisher', MAIN_INDEX_MAX_AGE_MS:'600000'};
  assert.equal(acceptShadowEnv(),null);
  assert.deepEqual(acceptMirrorEnv(),{db:{},credit:false,kill:false,mirrorFinal:true,maxAgeMs:600000});
  globalThis.__env.OMA_ACCEPT_KILL = '1';
  assert.equal(acceptMirrorEnv().kill,true);
});

test('Build C startup refusal disables live acceptance credit and cannot create provisional receipts', () => {
  const messages = [], original = console.error;
  console.error = message => messages.push(message);
  try {
    for (const config of [{}, {OMA_PUBLISHER_MIRROR:'1'}, {OMA_MAIN_WRITER:'sole-publisher'},
      {OMA_PUBLISHER_MIRROR:'1',OMA_MAIN_WRITER:'mixed'}, {OMA_PUBLISHER_MIRROR:'1',OMA_MAIN_WRITER:'sole_publisher'},
      {OMA_PUBLISHER_MIRROR:'true',OMA_MAIN_WRITER:'sole-publisher'}]) {
      globalThis.__env = {SUBMISSIONS:{},OMA_ACCEPT_CREDIT:'1',OMA_MIRROR_FINAL_CREDIT:'1',...config};
      assert.equal(mirrorFinalCreditOn(),false);
      assert.equal(acceptCreditLive(),false);
      assert.equal(acceptHoldsEnv().credit,false);
      assert.equal(acceptShadowEnv(),null,'no shadow requested: acceptance stays disabled');
      assert.equal(acceptMirrorEnv(),null);
      globalThis.__env.OMA_ACCEPT_SHADOW = '1';
      assert.equal(acceptShadowEnv().mirrorFinal,false);
      assert.equal(acceptShadowEnv().credit,false,'explicit shadow still cannot award credit');
      assert.equal(acceptMirrorEnv().mirrorFinal,false);
    }
    assert.equal(messages.length,1,'one clear startup refusal per isolate');
    assert.match(messages[0],/refused.*live acceptance credit disabled/);
    globalThis.__env.OMA_PUBLISHER_MIRROR = '1';
    assert.equal(mirrorFinalCreditOn(),true);
    assert.equal(acceptCreditLive(),true);
    assert.equal(acceptShadowEnv().credit,true);
  } finally { console.error = original; }
});
