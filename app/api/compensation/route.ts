import { NextResponse } from "next/server";
import { getProfile } from "@/lib/db";
import { compensationList } from "@/lib/compensation";

/**
 * GET /api/compensation?pr=N: whether the compensation credit of pull request N (content/compensation/*.json,
 * lib/ledgercore.ts compensationRecords) is live on its author's profile, read through the same path as the profile
 * page (getProfile). tools/comment_filed_early.py posts its comment only once this says live (and not held), so a
 * person is never told about points the site does not show yet. Public, read-only, cached 60 s.
 * pr may be receipt:<seq> (a cap-forgotten record of a site-lane landing). Several cap-forgotten records may share a
 * batch pull request: &step=<id> (and &handle=) picks one; without them, the first valid record of that pull request.
 * Only valid records (as the site counts them) are answered.
 */
const H = { "Cache-Control": "public, max-age=60", "Access-Control-Allow-Origin": "*" };
const RECEIPT_RE = /^receipt:[1-9][0-9]{0,11}$/;

export async function GET(req: Request) {
  const q = new URL(req.url).searchParams, raw = (q.get("pr") ?? "").trim(), step = q.get("step"), handle = q.get("handle")?.toLowerCase() ?? null;
  const receipt = RECEIPT_RE.test(raw) ? raw : null, pr = receipt ? 0 : Number(raw);
  if (!receipt && (!Number.isInteger(pr) || pr <= 0)) return NextResponse.json({ error: "bad_request", hint: "?pr=<number>|receipt:<seq>[&step=<id>][&handle=<name>]" }, { status: 400, headers: H });
  // (the record's own link: <pull>, <pull>#<step> for a cap-forgotten one, or receipt:<seq>)
  const ofPr = (url: string) => (receipt ? url === receipt : /\/pull\/(\d+)(?:#|$)/.exec(url)?.[1] === String(pr));
  const recs = compensationList().filter((r) => !r.firstAuthor && ofPr(r.credit.pr_url) && (!step || r.problem === step) && (!handle || r.credit.handle.toLowerCase() === handle));
  // (an earlier filer's record first: one per pull request)
  const rec = recs.find((r) => !r.cap) ?? recs[0];
  const id = receipt ?? pr;
  if (!rec) return NextResponse.json({ pr: id, record: false }, { status: 404, headers: H });
  const p = await getProfile(rec.credit.handle).catch(() => null);
  const row = p?.compensation?.find((c) => c.problem_id === rec.problem && c.pr_url === rec.credit.pr_url) ?? null;
  return NextResponse.json({
    pr: id, record: true, handle: rec.credit.handle, problem: rec.problem, points: rec.credit.points, ...(recs.length > 1 ? { others: recs.length - 1 } : {}),
    live: Boolean(row), shown: row?.points ?? null, held: row?.held ?? 0,
  }, { headers: p?.partial ? { ...H, "Cache-Control": "no-store" } : H });
}
