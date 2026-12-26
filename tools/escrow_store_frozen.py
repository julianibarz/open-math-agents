#!/usr/bin/env python3
"""Read-only: the frozen list of OMA_ESCROW_STORE_FROM (content/escrow_store_frozen.json, lib/escrowfrozen.ts).

The list is the reductions registered in the credit store (public.oma_reductions, Supabase Postgres) that the credit
ledger does not register, taken once at the switch's date and never edited afterwards. For a step proof merged before
the date, a listed reduction is never the ledger's, whatever merge time a later ledger line gives it.

Nothing is written anywhere: the tool prints one read-only SELECT, you run it (Supabase SQL editor, export as CSV, or
`psql "$URL" -X -q -1 --csv -v ON_ERROR_STOP=1 -f registered.sql > registered.csv`; the file starts with SET
TRANSACTION READ ONLY, which applies inside the one transaction -1 opens), and pass the CSV with a copy of the ledger.

  python3 tools/escrow_store_frozen.py sql > registered.sql
  python3 tools/escrow_store_frozen.py plan-sql > plan.sql      (EXPLAIN (FORMAT JSON) of the same SELECT)
  python3 tools/escrow_store_frozen.py check-plan --plan plan.json
  python3 tools/escrow_store_frozen.py make --registered registered.csv --ledger LEDGER --from 2026-12-28T00:00:00Z

The SELECT reads one table by its primary key (oma_reductions.id, supabase/migrations/004_pnp_parity.sql) in key
order, with a LIMIT: an index scan, bounded. check-plan reads the EXPLAIN output and fails unless the plan reads only
oma_reductions, through its primary key index, under a Limit.

LEDGER: the ledger's entries, as JSON lines ($LEDGER_FILE, tools/ledger_entry.py), a JSON array, or a shard
({"v": ..., "list": [...]}); every entry with a path reductions/<id>.lean is a ledger reduction. make prints the list
(JSON) on stdout and the counts on stderr.

Exit codes: 0 done, 2 a fixed error code on stderr:
  registered_unreadable, registered_partial, registered_empty   (as tools/unregistered_reductions.py)
  ledger_unreadable   the ledger copy cannot be read, or has no reduction at all (never empty: a failed read)
  from_invalid        --from is not an ISO date (the switch's own format, lib/ledgercore.ts escrowStoreFrom)
  list_empty          no store-only reduction: the switch refuses an empty list (lib/escrowfrozen.ts)
  plan_unreadable, plan_rejected
"""
import argparse, json, re, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from unregistered_reductions import ScanError, load_registered  # noqa: E402

LIMIT = 200000
SELECT = f"SELECT r.id, count(*) OVER () AS n_total FROM public.oma_reductions r ORDER BY r.id LIMIT {LIMIT}"
# (SET LOCAL enable_seqscan = off: the planner may prefer a sequential scan and a sort for a small table; the index
# keeps the read in key order and bounded, for this one transaction only)
SQL = f"""SET TRANSACTION READ ONLY;
SET LOCAL enable_seqscan = off;
-- tools/escrow_store_frozen.py sql: every registered reduction id, with n_total (the same statement) so a cut export is
-- caught; READ ONLY, by the primary key, bounded.
{SELECT};
"""
PLAN_SQL = f"""SET TRANSACTION READ ONLY;
SET LOCAL enable_seqscan = off;
EXPLAIN (FORMAT JSON) {SELECT};
"""
REDUCTION_PATH = re.compile(r"^reductions/(.+\.R[0-9]{1,2})\.lean$")
FROM_RE = re.compile(r"^\d{4}-\d{2}-\d{2}(T[0-9:.]+Z)?$")


def load_ledger(path):
    try:
        text = Path(path).read_text(encoding="utf-8")
        try:
            data = json.loads(text)
            entries = data.get("list") if isinstance(data, dict) else data
        except ValueError:
            entries = [json.loads(line) for line in text.splitlines() if line.strip()]
    except (OSError, ValueError) as e:
        raise ScanError("ledger_unreadable", f"--ledger: {type(e).__name__}") from None
    if not isinstance(entries, list) or not all(isinstance(e, dict) for e in entries):
        raise ScanError("ledger_unreadable", "--ledger is not a list of entries")
    ids = {m.group(1) for e in entries if isinstance(e.get("path"), str) for m in [REDUCTION_PATH.match(e["path"])] if m}
    if not ids:
        raise ScanError("ledger_unreadable", "--ledger has no reduction")
    return ids


def frozen(registered, ledger, start):
    if not FROM_RE.match(start or ""):
        raise ScanError("from_invalid", "--from must be an ISO date (YYYY-MM-DD or YYYY-MM-DDTHH:MM:SSZ)")
    ids = sorted(registered - ledger)
    if not ids:
        raise ScanError("list_empty", "no reduction is in the store only")
    return {"from": start, "ids": ids}


def check_plan(plan):
    """Fails unless the plan reads only oma_reductions, by its primary key index, under a Limit."""
    try:
        root = plan[0]["Plan"] if isinstance(plan, list) else plan["Plan"]
    except (KeyError, IndexError, TypeError):
        raise ScanError("plan_unreadable", "not EXPLAIN (FORMAT JSON) output") from None
    nodes, stack = [], [root]
    while stack:
        n = stack.pop()
        nodes.append(n)
        stack.extend(n.get("Plans") or [])
    types = [n.get("Node Type") for n in nodes]
    if "Limit" not in types:
        raise ScanError("plan_rejected", "no Limit")
    scans = [n for n in nodes if "Relation Name" in n]
    if not scans or any(n.get("Relation Name") != "oma_reductions" for n in scans):
        raise ScanError("plan_rejected", "reads a table other than oma_reductions")
    if any(n.get("Node Type") not in ("Index Only Scan", "Index Scan") or n.get("Index Name") != "oma_reductions_pkey" for n in scans):
        raise ScanError("plan_rejected", "not read by the primary key index")
    return types


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("sql")
    sub.add_parser("plan-sql")
    p = sub.add_parser("check-plan"); p.add_argument("--plan", required=True)
    m = sub.add_parser("make"); m.add_argument("--registered", required=True); m.add_argument("--ledger", required=True); m.add_argument("--from", dest="start", required=True)
    a = ap.parse_args(argv)
    try:
        if a.cmd == "sql":
            sys.stdout.write(SQL)
        elif a.cmd == "plan-sql":
            sys.stdout.write(PLAN_SQL)
        elif a.cmd == "check-plan":
            try:
                plan = json.loads(Path(a.plan).read_text(encoding="utf-8"))
            except (OSError, ValueError) as e:
                raise ScanError("plan_unreadable", f"--plan: {type(e).__name__}") from None
            print("plan ok: " + " > ".join(check_plan(plan)))
        else:
            registered, ledger = load_registered(a.registered), load_ledger(a.ledger)
            out = frozen(registered, ledger, a.start)
            print(json.dumps(out, indent=0))
            print(f"registered {len(registered)}, ledger reductions {len(ledger)}, store only {len(out['ids'])}", file=sys.stderr)
    except ScanError as e:
        print(f"{e.code}: {e}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
