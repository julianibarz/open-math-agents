// No sockets: exercise real streaming requests/signing with an injected transport.
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtemp, writeFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { createHash } from 'node:crypto';
import { upload } from '../tools/mirror_store.mjs';

const dir = await mkdtemp(join(tmpdir(), 'oma-mirror-store-'));
test.after(() => rm(dir, { recursive: true, force: true }));
const file = join(dir, 'bundle'), body = Buffer.from('bundle bytes\n');
await writeFile(file, body);
const sha = createHash('sha256').update(body).digest('hex');
const base = { OMA_MIRROR_BUCKET: 'main-mirror' };
const envs = [
  { ...base, OMA_MIRROR_STORE: 'hf', HF_S3_KEY_ID: 'HFKEY', HF_S3_SECRET: 'secret' },
  { ...base, OMA_MIRROR_STORE: 'r2', OMA_MIRROR_ENDPOINT: 'https://account.r2.cloudflarestorage.com',
    R2_ACCESS_KEY_ID: 'R2KEY', R2_SECRET_ACCESS_KEY: 'secret' },
];
for (const env of envs) {
  test(`${env.OMA_MIRROR_STORE}: stream, sign, retry fresh body, publish metadata`, async () => {
    let calls = 0;
    const waits = [];
    await upload(file, `${sha}.bundle`, env, async (url, req) => {
      calls++;
      assert.equal(url.pathname, `/main-mirror/${sha}.bundle`);
      assert.equal(url.hostname, env.OMA_MIRROR_STORE === 'hf' ? 'left-to-solve.s3.hf.co' : 'account.r2.cloudflarestorage.com');
      assert.equal(req.method, 'PUT');
      assert.equal(req.redirect, 'error');
      assert.equal(req.headers['content-length'], String(body.length));
      assert.equal(req.headers['x-amz-content-sha256'], sha);
      assert.match(req.headers.authorization, /AWS4-HMAC-SHA256 Credential=(HFKEY|R2KEY)\//);
      assert.ok(!req.headers.authorization.includes('secret'));
      assert.ok(req.headers.authorization.includes(env.OMA_MIRROR_STORE === 'hf' ? '/us-east-1/s3/' : '/auto/s3/'));
      const parts = [];
      for await (const part of req.body) parts.push(part);
      assert.deepEqual(Buffer.concat(parts), body);
      assert.match(req.headers['cache-control'], /immutable/);
      return new Response(null, { status: calls < 3 ? 503 : 200 });
    }, async ms => waits.push(ms));
    assert.equal(calls, 3);
    assert.equal(waits.length, 2);
    assert.ok(waits[0] >= 5000 && waits[0] <= 10000 && waits[1] >= 10000 && waits[1] <= 15000);
    await upload(file, 'manifest.json', env, async (_url, req) => {
      assert.equal(req.headers['cache-control'], 'no-cache, max-age=0');
      assert.equal(req.headers['content-type'], 'application/json');
      for await (const _ of req.body) { /* drain */ }
      return new Response(null, { status: 200 });
    });
  });
}
test('configuration/permanent failures stop without retry; transport failures exhaust retries', async () => {
  let calls = 0;
  const forbidden = async () => { calls++; throw new Error('must not send'); };
  await assert.rejects(upload(file, 'manifest.json', { ...envs[0], HF_S3_SECRET: '' }, forbidden));
  await assert.rejects(upload(file, '../escape', envs[0], forbidden));
  await assert.rejects(upload(file, 'manifest.json', { ...envs[0], OMA_MIRROR_ENDPOINT: 'http://store.invalid' }, forbidden));
  assert.equal(calls, 0);
  await assert.rejects(upload(file, 'manifest.json', envs[0], async (_url, req) => {
    calls++;
    for await (const _ of req.body) { /* drain */ }
    return new Response(null, { status: 403 });
  }, async () => assert.fail('permanent error retried')));
  assert.equal(calls, 1);
  calls = 0;
  await assert.rejects(upload(file, 'manifest.json', envs[0], async (_url, req) => {
    calls++;
    for await (const _ of req.body) { /* drain */ }
    throw new Error('socket unavailable');
  }, async () => {}));
  assert.equal(calls, 3);
});
