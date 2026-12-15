import "server-only";
import { env } from "cloudflare:workers";
import { kvSourceTrust, type SourceTrust, type TrustKV } from "@/lib/mergedsource";

/**
 * The Worker's merged-source trust (lib/mergedsource.ts, OMA_MERGED_SOURCE_TRUST, off unless "1"): the switch from the
 * Worker's variables, the audit's off switch from DESK_KV (credit:merged-source-trust-off:v1). One per isolate.
 */
let trust: SourceTrust | undefined;
export function mergedSourceTrust(): SourceTrust {
  const e = env as unknown as { OMA_MERGED_SOURCE_TRUST?: unknown; DESK_KV?: TrustKV };
  return (trust ??= kvSourceTrust(() => e.DESK_KV ?? null, e.OMA_MERGED_SOURCE_TRUST));
}
