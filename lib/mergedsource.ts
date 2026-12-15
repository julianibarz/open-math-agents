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

/**
 * The trust as the Worker reads it: the switch (OMA_MERGED_SOURCE_TRUST "1"), else nothing; then the KV key
 * TRUST_OFF_KEY, absent while trusted. KV unreadable or missing: not trusted (every credit reads GitHub, as before).
 * A read is kept for a minute per isolate; a trip is kept for the isolate's life.
 */
export function kvSourceTrust(kv: () => TrustKV | null, switchValue: unknown, random: () => number = Math.random,
  now: () => number = Date.now): SourceTrust {
  let tripped = false;
  let read: { at: number; on: boolean } | null = null;
  return {
    async on() {
      if (String(switchValue ?? "").trim() !== "1" || tripped) return false;
      if (read && now() - read.at < 60_000) return read.on;
      let on = false;
      try {
        const store = kv();
        on = store !== null && (await store.get(TRUST_OFF_KEY, "text")) === null;
      } catch {
        on = false;
      }
      read = { at: now(), on };
      return on;
    },
    audit: () => random() * AUDIT_ONE_IN < 1,
    async trip(detail) {
      tripped = true;
      read = { at: now(), on: false };
      console.error("ALERT merged-source trust turned off: an audited credit's copy differs from GitHub's", JSON.stringify(detail));
      try {
        await kv()?.put(TRUST_OFF_KEY, JSON.stringify({ off: true, at: new Date(now()).toISOString(), ...detail }));
      } catch (e) {
        console.error("ALERT merged-source trust: the off switch could not be stored (this isolate stays off)", e);
      }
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
