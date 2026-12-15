import "server-only";
import * as cfWorkers from "cloudflare:workers";
import { env } from "cloudflare:workers";
import { kvSourceTrust, type SourceTrust, type TrustKV } from "@/lib/mergedsource";

/**
 * The Worker's merged-source trust (lib/mergedsource.ts, OMA_MERGED_SOURCE_TRUST, off unless "1"): the switch from the
 * Worker's variables, the audit's off switch from DESK_KV (credit:merged-source-trust-off:v1). One per isolate.
 */
let trust: SourceTrust | undefined;
export function mergedSourceTrust(): SourceTrust {
  const e = env as unknown as { OMA_MERGED_SOURCE_TRUST?: unknown; DESK_KV?: TrustKV };
  return (trust ??= kvSourceTrust(() => e.DESK_KV ?? null, e.OMA_MERGED_SOURCE_TRUST, Math.random, Date.now,
    { later: waitUntilFn }));
}

/** ctx.waitUntil of the current request (cloudflare:workers exports it), or null where the runtime has none. */
function waitUntilFn(): ((p: Promise<unknown>) => void) | null {
  try {
    const w = (cfWorkers as unknown as { waitUntil?: (p: Promise<unknown>) => void }).waitUntil;
    return typeof w === "function" ? w : null;
  } catch {
    return null;
  }
}
