import { POST as single } from "../route";
import { json, guarded } from "@/lib/desk";
import { commitCredits } from "@/lib/db";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { creditBatch, withBatchTokens } from "@/lib/creditbatch";

/** { oidc, items: [the existing verdict payload, without oidc] }, in input order, at most 500. */
export const POST = guarded(async (req: Request) => withBatchTokens(async () => {
  const body = await req.json().catch(() => null);
  if (!body || !Array.isArray(body.items) || body.items.length < 1 || body.items.length > 500)
    return json({ error: "bad_request", hint: "send oidc and 1–500 items" }, 400);
  if (!await verifyWorkflowToken(body.oidc)) return json({ error: "unauthorized" }, 401);
  const results = await creditBatch(body.items, async item => {
    if (!item || typeof item !== "object" || Array.isArray(item)) return json({ error: "bad_request" }, 400);
    // Only the verified envelope supplies authentication. Never forward a maintainer header or an item token.
    return single(new Request(req.url.replace(/\/batch$/, ""), {
      method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ ...item, oidc: body.oidc }),
    }));
  }, commitCredits);
  return json({ results });
}));
