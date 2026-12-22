// Streaming S3 upload using the existing HF client's signer; R2's Worker binding cannot run on a producer host.
import { createReadStream } from 'node:fs';
import { stat } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { pathToFileURL } from 'node:url';
import { HF_INTAKE, signV4 } from '../lib/hfbucket.ts';

export async function upload(file, key, env = process.env, send = fetch, sleep = ms => new Promise(r => setTimeout(r, ms))) {
  const hf = env.OMA_MIRROR_STORE === 'hf';
  if (!hf && env.OMA_MIRROR_STORE !== 'r2') throw new Error('invalid store');
  const endpoint = env.OMA_MIRROR_ENDPOINT || (hf ? HF_INTAKE.endpoint : '');
  const bucket = env.OMA_MIRROR_BUCKET; // dedicated mirror bucket; never default to the proof bodies bucket
  const keyId = hf ? env.HF_S3_KEY_ID : env.R2_ACCESS_KEY_ID;
  const secret = hf ? env.HF_S3_SECRET : env.R2_SECRET_ACCESS_KEY;
  if (!endpoint || !bucket || !keyId || !secret) throw new Error('missing mirror store configuration');
  if (!/^[a-zA-Z0-9_-]+$/.test(bucket) || !/^(manifest\.json|[0-9a-f]{64}\.bundle)$/.test(key)) throw new Error('invalid object name');
  const url = new URL(`${endpoint.replace(/\/$/, '')}/${bucket}/${key}`);
  if (url.protocol !== 'https:' || url.username || url.password || url.search || url.hash) throw new Error('store requires HTTPS');
  const hash = createHash('sha256');
  for await (const chunk of createReadStream(file)) hash.update(chunk);
  const payloadHash = hash.digest('hex'), size = (await stat(file)).size;
  for (let attempt = 0; attempt < 3; attempt++) {
    const amzDate = new Date().toISOString().replace(/[-:]/g, '').replace(/\.\d{3}/, '');
    const headers = { host: url.host, 'x-amz-content-sha256': payloadHash, 'x-amz-date': amzDate };
    const signed = await signV4({ method: 'PUT', path: url.pathname, headers, payloadHash, keyId, secret,
      region: env.OMA_MIRROR_REGION || (hf ? HF_INTAKE.region : 'auto'), service: 's3', amzDate });
    const { host, ...sent } = headers;
    const body = createReadStream(file);
    try {
      const res = await send(url, { method: 'PUT', headers: { ...sent, authorization: signed.authorization,
        'content-length': String(size), 'content-type': key === 'manifest.json' ? 'application/json' : 'application/octet-stream',
        'cache-control': key === 'manifest.json' ? 'no-cache, max-age=0' : 'public, max-age=31536000, immutable' },
        body, duplex: 'half', redirect: 'error', signal: AbortSignal.timeout(600_000) });
      await res.body?.cancel();
      if (res.ok) return;
      if (res.status !== 429 && res.status < 500) throw new Error('permanent upload failure');
    } catch (e) {
      if (e.message === 'permanent upload failure') throw e;
    } finally { body.destroy(); }
    if (attempt < 2) await sleep((5 * 2 ** attempt + Math.random() * 5) * 1000);
  }
  throw new Error('upload failed after three attempts');
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try { await upload(process.argv[2], process.argv[3]); }
  catch { console.error('mirror store upload failed (configuration, transport or HTTP error)'); process.exitCode = 1; }
}
