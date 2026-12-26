"""Credit for proofs the 3-per-target reduction cap left unpaid (issue 132736). Off by default.

The cap (oma_register_reduction, supabase/migrations/004_pnp_parity.sql) refuses a 4th reduction of a target with
too_many_reductions, so the reduction is never registered, its steps never exist, and every proof under it is refused
by the credit endpoint (app/api/verdict: unknown_step). The merger, the linter and the site accepted those proofs, and
the owner decided (26 Dec 2026) to credit them. Crediting them through tools/credit.sh (the backfill path) cannot work
without registering the reduction, which the cap refuses, so this tool writes nothing to the site or the database. It
writes a compensation file (content/compensation/*.json, lib/ledgercore.ts compensationRecords, kind "cap-forgotten"):
the existing additive credit path for maintainer decisions, read by the ledger and every profile, which needs no
registration. The cap is unchanged; the reduction stays unregistered and the step stays unsolved.

    python3 tools/cap_credit.py INPUT.tsv --sha256 HEX [--id NAME] [--credited SOLVED.json] [--ledger LEDGER] [--root DIR]
    OMA_CAP_CREDIT=1 python3 tools/cap_credit.py INPUT.tsv --sha256 HEX --credited SOLVED.json --ledger LEDGER --id NAME --apply

INPUT.tsv: a header line, then one line per proof, tab-separated (the last two columns are optional, as a pair):
    step  account  pr  merged_at  points  mode  dup  [filed_at  published_pr]
  step       the step the merged proof proves (<reduction>.H<k>; any problem id when published_pr is given)
  account    the GitHub account that authored the merged pull request
  pr         the merged pull request, or receipt:<seq> for a site-lane landing with no pull request; several lines
             (different steps) may share one pull request (a batch landing): a credit is keyed by (step, account)
  merged_at  when the merged proof merged (pr's own merge, or published_pr's), UTC ISO 8601 (2026-11-29T03:04:05Z)
  points     the points to credit, 1..500 (the owner's list: this tool never computes or changes them)
  mode       pay (credited) or hold (listed under "held" in the file, not credited)
  dup        empty, or a group id: lines that prove the same thing. A group whose id starts with C (an identical step
             already credited) is skipped; any other group pays its earliest line (merged_at, then line) and holds the
             rest, and holds every line when one of its lines is malformed or the earliest is not paid
  filed_at   optional: when the account filed its proof (kept as the record's at; a cap-forgotten credit is dated
             added_on, the day the record is written, so no past week's ranking moves)
  published_pr  optional: for a proof wrongly rejected, the pull request that merged instead (a later number); the
             record is then an earlier filer's (landed_pr = published_pr, as content/compensation/earlier-filer-*.json),
             not a cap-forgotten one (landed_pr = pr)
--sha256 must match the file's bytes, so the list applied is the list that was reviewed.

Rules (each skip is printed with its reason; nothing is ever fixed):
  - with --ledger (a copy of the credit ledger: JSON lines as $LEDGER_FILE, a JSON array, or a shard {"list": [...]};
    needed by --apply): a line whose pull request's ledger entry for proofs/<step>.lean has kind "shorter" (it
    replaced an existing proof, worth 0), or whose step's earlier first proof in the ledger is another account's, is
    skipped ("skipped: shorter" in the totals): the account named is not the one that proved it;
  - at most one credit per (step, account): a later line repeating it is skipped (an earlier filer's line, with
    published_pr, also once per pull request, as lib/ledgercore.ts compensationRecords counts it);
  - a line without published_pr for a step the site credits to anyone is skipped: that step is registered, so its
    merged proof is not one the cap left unpaid (and it would be paid twice);
  - --apply needs --credited (save the site's /api/solved answer just before);
  - skipped when already credited: a compensation record on main for the same (step, account), or a credit of the step
    to the account in --credited (a saved /api/solved answer); an earlier filer's line also when its pull request is;
  - a line for a step already credited to another account is allowed (additive: the other credit and the recorded
    first solve stay as they are); the dry run lists those lines apart, with their extra points;
  - additive only: never a first solve (compensation:<step> ids), never lowers or replaces any credit; points are the
    owner's, and a credit already there is never topped up;
  - rate: a record pays 100% of the step's rule points (the problem's points at the reduction's merge divided by its
    number of hypotheses, at least 1), minus any normal credit already paid for the same step and account; the file
    says so in its header (rate 1, points), as content/compensation/earlier-filer-2026-12-23.json states its 75%;
  - escrow: a cap-forgotten record is never held (paid at once; its step has no tree on the site), so mode hold is
    refused for it (left out, listed as a skip); were its step registered later, the site counts only the larger of
    the record and the normal credit (lib/ledgercore.ts capPaid). mode hold keeps back an earlier filer's line.
    The limit of that: the record is dated added_on and the normal credit its own merge, so a step registered later
    shrinks the record by the normal credit in the record's own week (the total never goes down; that week's ranking
    can). Held lines are listed in the dry run only, never written.
Dry run (the default): totals per account and each skip. --apply also needs OMA_CAP_CREDIT=1, writes
content/compensation/cap-forgotten-<id>.json (never over an existing file), which lib/compensation.ts picks up by
itself (import.meta.glob); a maintainer reviews and commits it (the site reads only files bundled on main), in the
UTC week of its added_on (tests/compensation.test.mjs refuses another week).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from datetime import datetime, timezone

SWITCH = "OMA_CAP_CREDIT"
KIND = "cap-forgotten"
# The day a record is written (UTC): its added_on (lib/ledgercore.ts compensationRecords dates it so). Set by main().
ADDED_ON = datetime.now(timezone.utc).strftime("%Y-%m-%d")
COLUMNS = ["step", "account", "pr", "merged_at", "points", "mode", "dup"]
EXTRA = ["filed_at", "published_pr"]
POINTS_MAX = 500                     # lib/ledgercore.ts COMPENSATION_MAX
EARLIEST = datetime(2026, 1, 1, tzinfo=timezone.utc)   # lib/ledgercore.ts EARLIEST
STEP_RE = re.compile(r"[A-Za-z0-9_.'-]{1,280}\.R[0-9]{1,2}\.H[1-4]")
PROBLEM_RE = re.compile(r"[A-Za-z0-9_.'-]{1,300}")    # lib/ledgercore.ts PROBLEM_ID_RE
HANDLE_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}")   # (a bot account is never credited here)
GROUP_RE = re.compile(r"[A-Za-z0-9._-]{1,64}")
ID_RE = re.compile(r"[A-Za-z0-9._-]{1,64}")
TIME_RE = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,6})?Z")
PR_URL_RE = re.compile(r"/pull/([0-9]+)$")


def parse_time(text):
    if not TIME_RE.fullmatch(text):
        return None
    try:
        return datetime.fromisoformat(text[:-1] + "+00:00")
    except ValueError:
        return None


def read_lines(path, expected):
    data = Path(path).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != expected.lower():
        raise SystemExit(f"cap credit: sha256 of {path} is {digest}, not the expected {expected}: nothing done")
    try:
        lines = data.decode("utf-8").splitlines()
    except UnicodeDecodeError:
        raise SystemExit(f"cap credit: {path} is not UTF-8: nothing done")
    header = lines[0].rstrip("\r").split("\t") if lines else []
    if header not in (COLUMNS, COLUMNS + EXTRA):
        raise SystemExit("cap credit: the first line must be the header " + "\\t".join(COLUMNS)
                         + " (optionally followed by " + "\\t".join(EXTRA) + "): nothing done")
    return digest, len(header), [line.rstrip("\r") for line in lines[1:]]


def parse_row(number, line, width=len(COLUMNS), now=None):
    """(row, None) or (None, reason)."""
    now = now or datetime.now(timezone.utc)
    fields = line.split("\t")
    if len(fields) != width:
        return None, f"bad line: {len(fields)} fields, not {width}"
    step, account, pr, merged_at, points, mode, dup = (f.strip() for f in fields[:len(COLUMNS)])
    filed_at, published = (f.strip() for f in fields[len(COLUMNS):]) if width > len(COLUMNS) else ("", "")
    # (a wrongly rejected proof, published_pr given, may be of any problem id; a cap-forgotten one is of a step)
    if not (STEP_RE if not published else PROBLEM_RE).fullmatch(step):
        return None, "bad step id"
    if not HANDLE_RE.fullmatch(account):
        return None, "bad account"
    receipt = re.fullmatch(r"receipt:[1-9][0-9]{0,11}", pr) is not None
    if not receipt and not re.fullmatch(r"[1-9][0-9]{0,8}", pr):
        return None, "bad pull request (a number, or receipt:<seq>)"
    if receipt and published:
        return None, "bad pr: a wrongly rejected proof names its own pull request (a number)"
    when = parse_time(merged_at)
    if when is None or when < EARLIEST or when > now:
        return None, "bad merged_at (UTC ISO 8601, 2026 or later, not in the future)"
    filed = parse_time(filed_at) if filed_at else when
    if filed is None or filed < EARLIEST or filed > when:
        return None, "bad filed_at (UTC ISO 8601, 2026 or later, not after merged_at)"
    if published and (not re.fullmatch(r"[1-9][0-9]{0,8}", published) or int(published) <= int(pr)):
        return None, "bad published_pr (a later pull request than pr)"
    if not re.fullmatch(r"[1-9][0-9]{0,2}", points) or int(points) > POINTS_MAX:
        return None, f"bad points (1..{POINTS_MAX})"
    if mode not in ("pay", "hold"):
        return None, "bad mode (pay or hold)"
    if dup and not GROUP_RE.fullmatch(dup):
        return None, "bad dup group id"
    return dict(line=number, step=step, account=account, pr=pr if receipt else int(pr), merged_at=merged_at, at=when,
                filed_at=filed_at or merged_at, published=int(published) if published else None,
                points=int(points), mode=mode, dup=dup), None


def pr_text(pr):
    """#<number>, or receipt:<seq> as it is."""
    return pr if isinstance(pr, str) else f"#{pr}"


def existing_compensation(root):
    """(step, account lower case) pairs and pull requests of every compensation record on main."""
    keys, prs = set(), set()
    folder = Path(root) / "content/compensation"
    if not folder.is_dir():
        raise SystemExit(f"cap credit: {folder} is not there (wrong --root?): nothing done")
    for path in sorted(folder.glob("*.json")):
        try:
            records = json.loads(path.read_text()).get("records") or []
        except (OSError, ValueError, AttributeError):
            raise SystemExit(f"cap credit: cannot read {path}: nothing done")
        for record in records:
            if isinstance(record, dict):
                if isinstance(record.get("problem"), str) and isinstance(record.get("handle"), str):
                    keys.add((record["problem"], record["handle"].lower()))
                if record.get("kind") != KIND:   # (a cap-forgotten record is keyed by (step, account) alone)
                    try:
                        prs.add(int(record.get("pr")))
                    except (TypeError, ValueError):
                        pass
    return keys, prs


def credited_list(path):
    """(step, account lower case) -> points, and pull request -> points, from a saved /api/solved answer."""
    if not path:
        return {}, {}
    try:
        data = json.loads(Path(path).read_text())
    except (OSError, ValueError):
        raise SystemExit(f"cap credit: cannot read {path}: nothing done")
    rows = data.get("solved", data.get("rows")) if isinstance(data, dict) else data
    if not isinstance(rows, list):
        raise SystemExit(f"cap credit: {path} has no list of credits: nothing done")
    keys, prs = {}, {}
    for row in rows:
        if not isinstance(row, dict) or not isinstance(row.get("problem_id"), str):
            continue
        points = row.get("points") if isinstance(row.get("points"), int) else 0
        if isinstance(row.get("handle"), str):
            keys[(row["problem_id"], row["handle"].lower())] = points
        found = PR_URL_RE.search(str(row.get("pr_url", "")).replace("#closed", ""))
        if found:
            prs[int(found.group(1))] = points
    return keys, prs


def ledger_index(path):
    """proofs/<step>.lean -> its ledger entries [(merged_at, pr, handle lower case, kind)], sorted; from a ledger copy."""
    if not path:
        return None
    try:
        text = Path(path).read_text(encoding="utf-8")
        try:
            data = json.loads(text)
        except ValueError:
            data = None
        if isinstance(data, list) or (isinstance(data, dict) and isinstance(data.get("list"), list)):
            entries = data if isinstance(data, list) else data["list"]
        elif isinstance(data, dict) and not ("path" in data and "pr" in data):
            raise ValueError("not a ledger")   # (another JSON file, e.g. the solved list: never read as one entry)
        else:   # (JSON lines, one entry or more)
            entries = [json.loads(line) for line in text.splitlines() if line.strip()]
    except (OSError, ValueError):
        raise SystemExit(f"cap credit: cannot read the ledger copy {path}: nothing done")
    if not isinstance(entries, list) or not entries:
        raise SystemExit(f"cap credit: {path} has no ledger entries: nothing done")
    index = {}
    for e in entries:
        if not isinstance(e, dict) or not isinstance(e.get("path"), str) or not e["path"].startswith("proofs/"):
            continue
        try:
            pr = int(e.get("pr"))
        except (TypeError, ValueError):
            continue
        # (merged_at with or without fractional seconds: compared as times, never as text)
        at = parse_time(str(e.get("merged_at") or "").replace(".000Z", "Z")) or parse_time(str(e.get("merged_at") or ""))
        if at is None:
            raise SystemExit(f"cap credit: {path}: an entry for {e['path']} has no readable merged_at: nothing done")
        index.setdefault(e["path"], []).append((at, pr, str(e.get("handle") or "").lower(), str(e.get("kind") or "")))
    if not index:
        raise SystemExit(f"cap credit: {path} has no proofs/ entries: not a ledger copy, nothing done")
    for v in index.values():
        v.sort()
    return index


def shorter(row, ledger):
    """The reason a line names the wrong account (a replacement, or another account's earlier first proof), or None."""
    if ledger is None or row.get("published"):
        return None
    entries = ledger.get(f"proofs/{row['step']}.lean", [])
    number = isinstance(row["pr"], int)   # (else receipt:<seq>, a site-lane landing: no pull request in the ledger)
    if number and any(pr == row["pr"] and kind == "shorter" for _, pr, _, kind in entries):
        return "shorter: the pull request replaced an existing proof (ledger kind shorter, worth 0)"
    first = next((e for e in entries if e[3] != "shorter"), None)
    # (the first solve as lib/ledgercore.ts gives it: the earliest merge, then the lower pull request)
    earlier = first and ((first[0], first[1]) < (row["at"], row["pr"]) if number else first[0] <= row["at"])
    if first and first[1] != row["pr"] and first[2] != row["account"].lower() and earlier:
        return f"shorter: the step's first proof is another account's (#{first[1]})"
    return None


def others(pay, compensated, credited):
    """The lines credited here for a step that another account already has (a credit, a compensation on main, or
    another line of this list): additive, listed apart with their extra points."""
    owners = {}
    for step, account in [*compensated[0], *credited[0]]:
        owners.setdefault(step, set()).add(account)
    for row in pay:
        owners.setdefault(row["step"], set()).add(row["account"].lower())
    return [row for row in pay if owners[row["step"]] - {row["account"].lower()}]


def plan(rows, compensated, credited, members=None, ledger=None):
    """(pay, held, skips): the lines credited, the lines kept back with their reason, and the lines skipped.
    members: dup group -> number of input lines naming it, skipped and malformed ones included (else counted here).
    A C group is skipped; any other group pays its earliest line and holds the rest (all, when a line is malformed or
    the earliest is skipped). ledger: ledger_index(), for the "shorter" skips."""
    comp_keys, comp_prs = compensated
    cred_keys, cred_prs = credited
    cred_steps = {step for step, _ in cred_keys}
    seen_keys, seen_prs = set(), set()
    kept, skips, paid_groups = [], [], set()
    for row in rows:
        key = (row["step"], row["account"].lower())
        # (a group with a line already credited on the site or compensated on main is paid once: marked whatever the
        # reason this line is skipped for)
        if row["dup"] and ((not row.get("published") and row["step"] in cred_steps) or key in comp_keys or key in cred_keys
                           or (row.get("published") and (row["pr"] in comp_prs or row["pr"] in cred_prs))):
            paid_groups.add(row["dup"])
        why = shorter(row, ledger)
        if why:
            skips.append((row, why))
        elif row["dup"].startswith("C"):
            skips.append((row, f"dup group {row['dup']}: an identical step is already credited"))
        elif not row.get("published") and row["step"] in cred_steps and key not in cred_keys:
            # a step credited on the site is registered: its merged proof is not one the cap left unpaid (and a
            # record for it would be paid on top of the site's own credit of the same merged proof)
            skips.append((row, "step credited on the site (registered): not a cap-forgotten proof"))
            paid_groups.add(row["dup"])
        elif key in comp_keys or (row.get("published") and row["pr"] in comp_prs):
            # (a cap-forgotten credit is keyed by (step, account) alone: a batch pull request carries several steps)
            skips.append((row, "already compensated on main"))
            paid_groups.add(row["dup"])
        elif key in cred_keys:
            skips.append((row, f"already credited to the account ({cred_keys[key]} points)"))
            paid_groups.add(row["dup"])
        elif row.get("published") and row["pr"] in cred_prs:
            skips.append((row, f"pull request already credited ({cred_prs[row['pr']]} points)"))
            paid_groups.add(row["dup"])
        elif key in seen_keys:
            skips.append((row, "repeats a (step, account) of an earlier line"))
        elif row.get("published") and row["pr"] in seen_prs:
            skips.append((row, "repeats the pull request of an earlier line"))
        else:
            seen_keys.add(key)
            if row.get("published"):
                seen_prs.add(row["pr"])
            kept.append(row)
    if members is None:
        members = {}
        for row in rows:
            if row["dup"]:
                members[row["dup"]] = members.get(row["dup"], 0) + 1
    # (each group's earliest line, of every parsed line naming it: merged_at, then line)
    parsed, earliest = {}, {}
    for row in rows:
        if row["dup"]:
            parsed[row["dup"]] = parsed.get(row["dup"], 0) + 1
            if row["dup"] not in earliest or (row["at"], row["line"]) < (earliest[row["dup"]]["at"], earliest[row["dup"]]["line"]):
                earliest[row["dup"]] = row
    pay, held = [], []
    for row in kept:
        g = row["dup"]
        if g and g in paid_groups:
            # (a line of the group is already credited on the site or compensated on main: the group is paid once)
            held.append((row, f"dup group {g}: a line of it is already credited or compensated"))
        elif g and members.get(g, 0) != parsed.get(g, 0):
            held.append((row, f"dup group {g}: a line of it is malformed"))
        elif g and earliest[g] is not row:
            held.append((row, f"dup group {g}: its earliest line (line {earliest[g]['line']}) pays"))
        elif row["mode"] == "hold" and not row.get("published"):
            # (a cap-forgotten record is never held on the site: paid at once, lib/ledgercore.ts compensationHeld)
            skips.append((row, "mode hold refused for a cap-forgotten line (never held: paid at once, or left out)"))
        elif row["mode"] == "hold":
            held.append((row, "mode hold"))
        else:
            pay.append(row)
    return pay, held, skips


RATE_RULE = ("100% of the step's rule points: the problem's points at the reduction's merge divided by its number of hypotheses, at least 1; the site pays only what exceeds a normal credit already paid for the same step and account (lib/ledgercore.ts capPaid)")
REASON = ("cap-forgotten: merged under a 4th or later reduction of its target, which the 3-per-target cap left "
          "unregistered (issue 132736)")
REJECTED = "earlier filer: wrongly rejected, filed before the proof that merged for this step"


def record(row):
    if row["published"]:   # an earlier filer's record (lib/ledgercore.ts compensationRecords: pr < landed_pr)
        return dict(handle=row["account"], problem=row["step"], pr=row["pr"], points=row["points"],
                    landed_pr=row["published"], landed_at=row["merged_at"], at=row["filed_at"], reason=REJECTED)
    # (counted from added_on, the day the record is written, 00:00 UTC: never in a week already shown)
    return dict(handle=row["account"], problem=row["step"], pr=row["pr"], points=row["points"], landed_pr=row["pr"],
                landed_at=row["merged_at"], at=row["filed_at"], kind=KIND, reason=REASON, added_on=ADDED_ON)


def report(pay, held, skips, extra=(), out=None):
    out = out or sys.stdout
    totals = {}
    for row in pay:
        t = totals.setdefault(row["account"].lower(), [row["account"], 0, 0, 0, 0])
        t[1] += 1
        t[2] += row["points"]
    for row, _ in held:
        t = totals.setdefault(row["account"].lower(), [row["account"], 0, 0, 0, 0])
        t[3] += 1
        t[4] += row["points"]
    print("account\tcredited\tpoints\theld\theld_points", file=out)
    for name, n, p, hn, hp in sorted(totals.values(), key=lambda t: (-t[2], t[0].lower())):
        print(f"{name}\t{n}\t{p}\t{hn}\t{hp}", file=out)
    print(f"total: {len(pay)} credited, {sum(r['points'] for r in pay)} points; {len(held)} held, "
          f"{sum(r['points'] for r, _ in held)} points; {len(skips)} skipped "
          f"(skipped: shorter {sum(1 for _, why in skips if why.startswith('shorter:'))})", file=out)
    if extra:
        print(f"additive to another account's credit of the same step: {len(extra)} lines, "
              f"{sum(r['points'] for r in extra)} extra points (the other credit and the first solve stay)", file=out)
        for row in extra:
            print(f"also line {row['line']}: {pr_text(row['pr'])} {row['step']} {row['account']}: {row['points']} points", file=out)
    for row, reason in held:
        print(f"held line {row['line']}: {pr_text(row['pr'])} {row['step']} {row['account']}: {reason}", file=out)
    for row, reason in skips:
        where = f"{pr_text(row['pr'])} {row['step']} {row['account']}" if "pr" in row else " ".join(row.get("text", "").split())[:120]
        print(f"skip line {row['line']}: {where}: {reason}", file=out)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("input")
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--id", default="")
    parser.add_argument("--credited", default="")
    parser.add_argument("--ledger", default="")
    parser.add_argument("--root", default=str(Path(__file__).resolve().parents[1]))
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args(argv)
    if args.apply and os.environ.get(SWITCH) != "1":
        raise SystemExit(f"cap credit: --apply needs {SWITCH}=1: nothing done")
    if args.apply and not args.credited:
        raise SystemExit("cap credit: --apply needs --credited (a fresh /api/solved answer): nothing done")
    if args.apply and not args.ledger:
        raise SystemExit("cap credit: --apply needs --ledger (a copy of the credit ledger, for the shorter check): nothing done")
    if args.apply and not ID_RE.fullmatch(args.id):
        raise SystemExit("cap credit: --apply needs --id NAME (letters, digits, . _ -): nothing done")
    digest, width, lines = read_lines(args.input, args.sha256)
    rows, bad = [], []
    for number, line in enumerate(lines, start=2):
        if not line.strip():
            continue
        row, reason = parse_row(number, line, width)
        if row:
            rows.append(row)
        else:
            bad.append((dict(line=number, text=line), reason))
    compensated, credited = existing_compensation(args.root), credited_list(args.credited)
    members = {}   # every line naming a dup group counts, a skipped or malformed one too
    for line in lines:
        fields = line.split("\t")
        group = fields[6].strip() if len(fields) > 6 else ""
        if group:
            members[group] = members.get(group, 0) + 1
    pay, held, skips = plan(rows, compensated, credited, members, ledger_index(args.ledger))
    skips = bad + skips
    skips.sort(key=lambda s: s[0]["line"])
    report(pay, held, skips, others(pay, compensated, credited))
    if not args.apply:
        print("dry run: nothing written (--apply with " + SWITCH + "=1 writes the compensation file)")
        return 0
    if any(row.get("published") for row in pay):
        # (an earlier filer's record is dated by its filing, a week already shown: it never goes in a cap-forgotten file)
        raise SystemExit("cap credit: --apply writes cap-forgotten records only; lines with published_pr go in their own "
                         "earlier-filer file: nothing done")
    target = Path(args.root) / "content/compensation" / f"{KIND}-{args.id}.json"
    body = {
        "description": "Proofs merged on main under a reduction the 3-per-target cap never registered (issue 132736): "
                       "credited from the day the record was added (added_on) with the owner's points, additive, never a solve; see "
                       "lib/ledgercore.ts compensationRecords (kind cap-forgotten) and tools/cap_credit.py. Maintainers "
                       "only; never edit or remove a record once applied.",
        "decided": "",
        "rate": 1,
        "points": RATE_RULE,
        "kind": KIND,
        "source_sha256": digest,
        "records": [record(row) for row in pay],
    }
    try:   # exclusive: never over an existing file (or a link)
        with open(target, "x") as out:
            out.write(json.dumps(body, indent=1) + "\n")
    except FileExistsError:
        raise SystemExit(f"cap credit: {target} exists: nothing written (a record is never edited once applied)")
    print(f"wrote {target}: {len(pay)} records ({len(held)} held lines left out); lib/compensation.ts reads it by itself."
          " Review it, set \"decided\", and commit it in the UTC week of its added_on.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
