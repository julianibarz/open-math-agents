/**
 * The merged file a credit needs (a reduction's hypotheses, a proof's polarity), for app/api/verdict.
 *
 * GitHub's copy at the merge commit (raw.githubusercontent.com, anonymous) is used whenever it answers. When it does
 * not (since 30 Nov GitHub answers most anonymous reads with 429, and every such credit went to the merger's retry
 * list), the copy sent by the trusted credit workflow (tools/credit.sh, proved by its OIDC token) is used instead: the
 * same workflow already vouches for the merge commit, the file path and the author, and it reads the file at that
 * commit. Its copy comes with its git blob id, checked here, so a damaged copy (transport, encoding) is never used.
 * No other caller can supply a copy: the route passes one only for the trusted payload.
 */

/** Git's object id of a file with this content: sha1("blob <bytes>\0" + bytes), as `git hash-object` prints it. */
export async function gitBlobSha(text: string): Promise<string> {
  const body = new TextEncoder().encode(text);
  const head = new TextEncoder().encode(`blob ${body.length}\0`);
  const all = new Uint8Array(head.length + body.length);
  all.set(head);
  all.set(body, head.length);
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-1", all));
  return Array.from(digest, (b) => b.toString(16).padStart(2, "0")).join("");
}

export type ClaimedSource = { source: string; blob: string } | null;

/** The trusted payload's copy of the merged file, if it has one whose content matches the blob id sent with it. */
export async function claimedSource(body: { source?: unknown; sourceBlob?: unknown } | null): Promise<ClaimedSource> {
  const source = body?.source, blob = body?.sourceBlob;
  if (typeof source !== "string" || typeof blob !== "string" || !/^[0-9a-f]{40}$/.test(blob) || source.length > 2_000_000) return null;
  return (await gitBlobSha(source)) === blob ? { source, blob } : null;
}

export type MergedSource = { ok: true; src: string; from: "github" | "payload" | "trusted" } | { ok: false; status: number };
type Fetcher = (url: string, init: RequestInit) => Promise<Response>;

/**
 * Phase C1b, OMA_MERGED_SOURCE_TRUST (off unless "1"): every credit of a merged proof or reduction reads its file from
 * raw.githubusercontent.com, an anonymous read GitHub limits. With the switch on, a copy that came with an
 * authenticated caller (the credit workflow's OIDC payload, or the D1 receipt of a site landing) and hashes to its blob
 * id is used without that read. One credit in AUDIT_ONE_IN is still read from GitHub and compared: a copy that differs
 * from GitHub's turns the trust off for good (a KV key no deploy rewrites; only an operator clears it), alerts, and that
 * credit uses GitHub's copy, as without the switch. An audit GitHub does not answer decides nothing.
 */
export const AUDIT_ONE_IN = 100;
export const TRUST_OFF_KEY = "credit:merged-source-trust-off:v1";
export type SourceTrust = {
  /** The switch is on and no audit has turned it off. */
  on(): Promise<boolean>;
  /** This credit is audited against GitHub. */
  audit(): boolean;
  /** An audit found a different copy: turn the trust off and alert. */
  trip(detail: { url: string; claimedBlob: string; githubBlob: string }): Promise<void>;
};
export type TrustKV = { get(k: string, t: "text"): Promise<string | null>; put(k: string, v: string): Promise<void> };

/** How the off switch is stored after a trip: tries and the waits between them (ms), doubled each time. */
export const TRIP_WRITE_TRIES = 5;
export const TRIP_WRITE_FIRST_WAIT = 500;
export type TrustOptions = {
  /** ctx.waitUntil of the current request, so the write outlives the response; awaited in place when absent. */
  later?: (() => ((p: Promise<unknown>) => void) | null) | null;
  sleep?: (ms: number) => Promise<void>;
};

/**
 * The trust as the Worker reads it: the switch (OMA_MERGED_SOURCE_TRUST "1"), else nothing; then the KV key
 * TRUST_OFF_KEY, absent while trusted. KV unreadable or missing: not trusted (every credit reads GitHub, as before).
 * A read is kept for a minute per isolate, and concurrent reads share one KV get. A trip, whether this isolate's own
 * audit found it or a read saw the key, is kept for the isolate's life. The trip's KV write is retried with backoff
 * (TRIP_WRITE_TRIES, through waitUntil when the runtime has it); every failed write logs an ALERT, and while the key
 * is not stored, a later credit through this isolate tries again (at most a round a minute), so a lost write cannot
 * quietly undo a trip.
 */
export function kvSourceTrust(kv: () => TrustKV | null, switchValue: unknown, random: () => number = Math.random,
  now: () => number = Date.now, options: TrustOptions = {}): SourceTrust {
  const sleep = options.sleep ?? ((ms: number) => new Promise<void>((resolve) => setTimeout(resolve, ms)));
  let tripped = false;
  let read: { at: number; on: boolean } | null = null;
  let reading: Promise<boolean> | null = null;
  let record: string | null = null; // the off key's value while it is not stored yet
  let writing: Promise<void> | null = null;
  let retryAt = 0; // after a round of failed tries, the next round waits a minute

  async function store(): Promise<void> {
    let wait = TRIP_WRITE_FIRST_WAIT;
    for (let attempt = 1; record !== null; attempt++) {
      try {
        const target = kv();
        if (target === null) throw new Error("DESK_KV is not bound");
        await target.put(TRUST_OFF_KEY, record);
        record = null;
        return;
      } catch (e) {
        console.error(`ALERT merged-source trust: the off switch could not be stored (try ${attempt} of ${TRIP_WRITE_TRIES}; this isolate stays off)`, e);
        if (attempt >= TRIP_WRITE_TRIES) {
          retryAt = now() + 60_000;
          return;
        }
      }
      await sleep(wait);
      wait *= 2;
    }
  }
  function persist(): Promise<void> {
    if (record === null) return Promise.resolve();
    writing ??= store().finally(() => { writing = null; });
    let later: ((p: Promise<unknown>) => void) | null = null;
    try { later = options.later?.() ?? null; } catch { later = null; }
    if (later) {
      try { later(writing); return Promise.resolve(); } catch { /* awaited below */ }
    }
    return writing;
  }

  return {
    async on() {
      if (String(switchValue ?? "").trim() !== "1") return false;
      if (tripped) {
        if (record !== null && now() >= retryAt) await persist(); // the off key is still not stored: try again
        return false;
      }
      if (read && now() - read.at < 60_000) return read.on;
      reading ??= (async () => {
        let on = false;
        try {
          const store = kv();
          on = store !== null && (await store.get(TRUST_OFF_KEY, "text")) === null;
          if (store !== null && !on) tripped = true; // the key is there: off for this isolate's life
        } catch {
          on = false; // unreadable: off for now, read again in a minute
        }
        read = { at: now(), on };
        return on;
      })().finally(() => { reading = null; });
      return reading;
    },
    audit: () => random() * AUDIT_ONE_IN < 1,
    async trip(detail) {
      tripped = true;
      read = { at: now(), on: false };
      console.error("ALERT merged-source trust turned off: an audited credit's copy differs from GitHub's", JSON.stringify(detail));
      record ??= JSON.stringify({ off: true, at: new Date(now()).toISOString(), ...detail });
      await persist();
    },
  };
}

/**
 * GitHub's copy at the merge commit if it answers in time (and it wins over the payload's if the two differ), else the
 * trusted payload's copy, else the status GitHub answered (0: timeout or network error) for a retryable 503.
 * With a payload copy in hand, GitHub gets a short time: a slow GitHub must not make the credit miss credit.sh's 15 s.
 */
export async function mergedSource(url: string, claimed: ClaimedSource, fetcher: Fetcher = fetch,
  trust: SourceTrust | null = null): Promise<MergedSource> {
  // OMA_MERGED_SOURCE_TRUST (above): an authenticated copy stands for GitHub's, except in an audit.
  const trusted = claimed !== null && trust !== null && (await trust.on());
  if (trusted && !trust!.audit()) return { ok: true, src: claimed!.source, from: "trusted" };
  let status = 0;
  try {
    const res = await fetcher(url, { cache: "no-store", signal: AbortSignal.timeout(claimed ? 3000 : 10000) });
    if (res.ok) {
      const src = await res.text();
      const githubBlob = claimed ? await gitBlobSha(src) : "";
      if (claimed && githubBlob !== claimed.blob) {
        console.error("merged source: the credit workflow's copy differs from GitHub's", url);
        if (trusted) await trust!.trip({ url, claimedBlob: claimed.blob, githubBlob });
      }
      return { ok: true, src, from: "github" };
    }
    status = res.status;
  } catch {
    status = 0;
  }
  return claimed ? { ok: true, src: claimed.source, from: "payload" } : { ok: false, status };
}
