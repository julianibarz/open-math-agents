"""Filing order: an earlier open submission of the same file, from another author, goes first, in every lane.

The batch job (tools/batch_pr.sh) and the site's lanes (tools/site_batch.sh) already let an earlier open pull request,
batch or site receipt from another author go first. The merger (tools/verdict_one.sh) did not: a fresh single-file pull
request that checked quickly was merged ahead of earlier submissions of the same file still waiting (a batch, or a pull
request whose check had not run yet), and took the first solve (issue #219053). This file is the one definition of a
pull request's filing time and files, for the merger, for the published list of open pull requests (so the batch job
and the site's lanes compare the same time) and for the batch job's own time.

FILING TIME of a pull request: when its current content was filed into main's queue, by GitHub's clock, never the
author's: the latest of its opening, its last reopening, its last retargeting (base change) and the push of its current
head. The push time is GitHub's: the opening time while the pull request still has its one first commit and was never
force-pushed, or the time of the force push that made the current head. Any other history (commits pushed onto it, a
force push followed by more commits) has no server time: the merger then uses when it first saw that head (the end of
the listing that first showed it, every 15 minutes: an upper bound), and the batch job, which keeps no listing, now.
So a placeholder opened early and pushed later with someone else's proof does not keep its early place, and neither
does a pull request closed and reopened, or retargeted to main.

FILES of a pull request: GitHub's list of the files it changes (up to 3,000), read for its current head. Never its
title or description.

Commands:
  refresh <merger root> <open_all.jsonl> <listing start, unix> <listing end, unix>
      After each listing of the open pull requests (merger_loop.sh, publish_pending). Reads the details of every head not
      read before (GraphQL, 30 pull requests a call, within OMA_FILING_READ_SECONDS, 240), keeps them per head
      (<root>/filing/heads.json) and the first sighting of each head (filing/seen.tsv), both saved with the merger's
      state, and writes filing/open.json: every open pull request into main (not [infra] or [site]) with its author,
      head, filing time, files (null while its head is not read yet) and whether the merger rejected it at that head.
  since <merger root>
      {"<number>": {"since": "<filing time>", "f": "<its one file>"}} for publish_pending: the "since" the site's list
      of open pull requests shows and its view=earliest orders by, so tools/batch_pr.sh and tools/site_batch.sh compare
      filing times too; "f" (a single pull request's one file) makes view=earliest match its file, not its title.
  check <filing dir> <path> <author> <number> <head> [<now>]
      First line "filed <time>": this pull request's filing time (tools/site_receipt.sh compares it with the receipts';
      now when not known). Then "clear"; or "earlier <number> <head> <time>" for each earlier open pull request (single
      or batch) from another author, not rejected at its head, whose files include <path>, oldest first; or "unknown
      <reason>" when that cannot be decided yet (no listing, this head not listed and read yet, an open pull request
      opened before this filing whose files are not read yet): held, asked again after the next listing. When the
      listings have failed for OMA_FILING_STALE_GO seconds (7200; from the merger's start when there is none yet), what
      cannot be decided goes ahead ("late ..." lines, logged), but every known earlier submission still holds. An
      earlier submission holds for at most OMA_FILING_HOLD_HOURS (120, as SITE_MISSING_HOLD_HOURS) after its filing
      time: one whose check never runs cannot hold a problem for good (the merger gives verdicts oldest pull request
      first, so one that has a check is decided long before).
  filed <repo> <number>
      For tools/batch_pr.sh: "<time>" (this pull request's filing time by GitHub's clock) or "now" when it has none.
"""
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

HEAD_RE = re.compile(r"[0-9a-f]{40}")
PATH_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean")
SKIP_TITLE = re.compile(r"^[\s\x00-\x1f\x7f]*\[(infra|site)\]", re.I)   # never merged as submissions (verdict_one.sh)
BATCH_TITLE = re.compile(r"^[\s\x00-\x1f\x7f]*\[batch\]", re.I)
DETAILS = """number headRefOid baseRefName title createdAt author{login __typename}
  commits{totalCount}
  pushes: timelineItems(itemTypes:[HEAD_REF_FORCE_PUSHED_EVENT], last:1){totalCount nodes{... on HeadRefForcePushedEvent{createdAt afterCommit{oid}}}}
  reopens: timelineItems(itemTypes:[REOPENED_EVENT], last:1){nodes{... on ReopenedEvent{createdAt}}}
  retargets: timelineItems(itemTypes:[BASE_REF_CHANGED_EVENT], last:1){nodes{... on BaseRefChangedEvent{createdAt}}}
  files(first:100){totalCount nodes{path} pageInfo{hasNextPage endCursor}}"""


def iso(t):
    return datetime.fromtimestamp(int(t), timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def unix(s):
    try:
        return int(datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp())
    except (TypeError, ValueError):
        return None


def env_int(name, default):
    v = os.environ.get(name, "")
    return int(v) if v.isdigit() else default


def write_whole(path, text):
    tmp = path.with_name(f".{path.name}.{os.getpid()}")
    tmp.write_text(text)
    os.replace(tmp, path)


def gh_graphql(query, **variables):
    """One GraphQL call through the caller's gh (the merger's exported function and token, or plain gh)."""
    args = ["api", "graphql", "-f", "query=" + query]
    for k, v in variables.items():
        args += ["-F" if isinstance(v, int) else "-f", f"{k}={v}"]
    p = subprocess.run(["bash", "-c", 'gh "$@"', "_", *args], capture_output=True, text=True, timeout=120)
    if p.returncode != 0:
        raise RuntimeError(f"GitHub GraphQL failed: {p.stderr.strip()[:200]}")
    d = json.loads(p.stdout)
    if d.get("errors"):
        raise RuntimeError(f"GitHub GraphQL errors: {json.dumps(d['errors'])[:200]}")
    return d["data"]


def push_time(pr):
    """GitHub's time for the push of the current head, or None (no server time for it)."""
    head = pr.get("headRefOid")
    pushes = pr.get("pushes") or {}
    last = (pushes.get("nodes") or [None])[-1]
    if (pushes.get("totalCount") or 0) == 0:
        return unix(pr.get("createdAt")) if (pr.get("commits") or {}).get("totalCount") == 1 else None
    if last and (last.get("afterCommit") or {}).get("oid") == head:
        return unix(last.get("createdAt"))
    return None


def floor_time(pr):
    """The latest of opening, last reopening and last retargeting: no filing is earlier."""
    t = [unix(pr.get("createdAt")) or 0]
    for k in ("reopens", "retargets"):
        node = ((pr.get(k) or {}).get("nodes") or [None])[-1]
        if node:
            t.append(unix(node.get("createdAt")) or 0)
    return max(t)


def all_files(repo, number, pr):
    """The pull request's files, every page (GitHub lists at most 3,000)."""
    files = [n["path"] for n in pr["files"]["nodes"]]
    page = pr["files"]["pageInfo"]
    owner, name = repo.split("/", 1)
    while page["hasNextPage"]:
        q = ("query($o:String!,$r:String!,$n:Int!,$c:String!){repository(owner:$o,name:$r){pullRequest(number:$n){"
             "headRefOid files(first:100,after:$c){nodes{path} pageInfo{hasNextPage endCursor}}}}}")
        d = gh_graphql(q, o=owner, r=name, n=number, c=page["endCursor"])["repository"]["pullRequest"]
        if d["headRefOid"] != pr["headRefOid"]:
            raise RuntimeError("head moved while its files were read")
        files += [n["path"] for n in d["files"]["nodes"]]
        page = d["files"]["pageInfo"]
    return files


def read_details(repo, numbers, deadline):
    """number -> GraphQL details (with every file), for as many as fit before the deadline."""
    owner, name = repo.split("/", 1)
    out = {}
    for i in range(0, len(numbers), 30):
        if time.time() > deadline:
            break
        part = numbers[i:i + 30]
        q = "query($o:String!,$r:String!){repository(owner:$o,name:$r){%s}}" % " ".join(
            f"p{n}: pullRequest(number:{n}){{{DETAILS}}}" for n in part)
        try:
            repo_d = gh_graphql(q, o=owner, r=name)["repository"]
        except (RuntimeError, ValueError, subprocess.TimeoutExpired) as e:
            print(f"filing order: {e}", file=sys.stderr)
            break
        for n in part:
            pr = repo_d.get(f"p{n}")
            if not pr:
                continue
            try:
                pr["allFiles"] = all_files(repo, n, pr)
            except (RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired) as e:
                print(f"filing order: #{n}: {e}", file=sys.stderr)
                continue
            out[n] = pr
    return out


def read_seen(path):
    """(pr, head) -> first sighting (unix)."""
    seen = {}
    try:
        lines = path.read_text().splitlines()
    except OSError:
        return seen
    for line in lines:
        f = line.split("\t")
        if len(f) == 3 and f[0].isdigit() and HEAD_RE.fullmatch(f[1]) and f[2].isdigit():
            seen[(int(f[0]), f[1])] = int(f[2])
    return seen


def rejected_heads(root):
    """number -> heads the merger rejected (in rejected.txt, with the decision marker done/pr.<n>.<head>)."""
    try:
        numbers = set((root / "rejected.txt").read_text().split())
    except OSError:
        return {}
    out = {}
    try:
        for e in os.scandir(root / "done"):
            m = re.fullmatch(r"pr\.([0-9]+)\.([0-9a-f]{40})", e.name)
            if m and m[1] in numbers:
                out.setdefault(int(m[1]), set()).add(m[2])
    except OSError:
        pass
    return out


def refresh(root, open_all, start, end):
    root, start, end = Path(root), int(start), int(end)
    fdir = root / "filing"
    fdir.mkdir(parents=True, exist_ok=True)
    repo = os.environ["REPO"]
    seen = read_seen(fdir / "seen.tsv")
    try:
        heads = json.loads((fdir / "heads.json").read_text())
    except (OSError, ValueError):
        heads = {}
    try:
        old = json.loads((fdir / "open.json").read_text())
    except (OSError, ValueError):
        old = {}
    listed = {}
    with open(open_all) as f:
        for line in f:
            try:
                row = json.loads(line)
            except ValueError:
                continue
            n, head, created = row.get("number"), row.get("head"), unix(row.get("created_at"))
            if type(n) is int and isinstance(head, str) and HEAD_RE.fullmatch(head) and created is not None:
                listed[n] = (head, created)
    want = sorted(n for n, (h, _) in listed.items() if h not in heads)
    got = read_details(repo, want, time.time() + env_int("OMA_FILING_READ_SECONDS", 240))
    for n, pr in got.items():
        if pr.get("headRefOid") != listed[n][0]:
            continue   # pushed again since the listing: read at the next one
        a = pr.get("author") or {}
        by = a.get("login") or ""
        if a.get("__typename") == "Bot" and by and not by.endswith("[bot]"):
            by += "[bot]"
        heads[listed[n][0]] = {"pr": n, "by": by, "base": pr.get("baseRefName"), "title": (pr.get("title") or "")[:200],
                               "push": push_time(pr), "floor": floor_time(pr), "files": pr["allFiles"]}
    rejected = rejected_heads(root)
    prs, new_seen = {}, {}
    for n, (head, created) in listed.items():
        first = seen.get((n, head), end)   # first sighting: the end of the listing that first showed it
        new_seen[(n, head)] = first
        d = heads.get(head)
        if d is not None and d.get("pr") != n:
            d = None
        if d is not None and (d["base"] != "main" or SKIP_TITLE.match(d["title"])):
            continue   # not a submission into main: verdict_one.sh never merges it
        entry = {"head": head, "created": created, "seen": first}
        if d is None:
            entry["files"] = None
        else:
            push = d["push"] if d["push"] is not None else first
            entry.update(by=d["by"], filed=max(push, d["floor"]), files=d["files"], batch=bool(BATCH_TITLE.match(d["title"])))
        if head in rejected.get(n, ()):
            entry["rejected"] = True
        prs[str(n)] = entry
    live = {h for h, _ in listed.values()}
    heads = {h: v for h, v in heads.items() if h in live}
    write_whole(fdir / "heads.json", json.dumps(heads, separators=(",", ":")))
    write_whole(fdir / "seen.tsv", "".join(f"{n}\t{h}\t{t}\n" for (n, h), t in sorted(new_seen.items())))
    started = old.get("started") if isinstance(old, dict) and isinstance(old.get("started"), int) else start
    write_whole(fdir / "open.json", json.dumps({"asof": start, "started": started, "prs": prs}, separators=(",", ":")))
    unread = sum(1 for v in prs.values() if v["files"] is None)
    print(f"filing order: {len(prs)} open pull requests into main, {len(got)} heads read now, {unread} not read yet; "
          f"listing {iso(start)} to {iso(end)}")


def since(root):
    try:
        prs = json.loads((Path(root) / "filing/open.json").read_text())["prs"]
    except (OSError, ValueError, KeyError, TypeError):
        prs = {}
    out = {}
    for k, v in prs.items():
        if isinstance(v, dict) and isinstance(v.get("filed"), int):
            out[k] = {"since": iso(v["filed"])}
            files = [f for f in v.get("files") or () if PATH_RE.fullmatch(f)]
            if not v.get("batch") and len(files) == 1:
                out[k]["f"] = files[0]   # the site's view=earliest then matches it by its file, not its title
    print(json.dumps(out))


def check(fdir, path, author, pr, head, now=None):
    fdir = Path(fdir)
    now = int(now) if now else int(time.time())
    hold = env_int("OMA_FILING_HOLD_HOURS", 120) * 3600
    stale_go = env_int("OMA_FILING_STALE_GO", 7200)
    if not PATH_RE.fullmatch(path) or not pr.isdigit() or not HEAD_RE.fullmatch(head):
        return [f"filed {iso(now)}", "unknown bad arguments"]
    try:
        data = json.loads((fdir / "open.json").read_text())
        asof, prs = int(data["asof"]), data["prs"]
        if not isinstance(prs, dict):
            raise ValueError
    except (OSError, ValueError, KeyError, TypeError):
        try:
            started = int((fdir / "started").read_text().split()[0])
        except (OSError, ValueError, IndexError):
            started = now
        if now - started > stale_go:
            return [f"filed {iso(now)}", f"late no listing of the open pull requests since {iso(started)}"]
        return [f"filed {iso(now)}", "unknown no listing of the open pull requests yet"]
    late = now - asof > stale_go
    notes, me = [], prs.get(pr)
    if isinstance(me, dict) and me.get("head") == head and isinstance(me.get("filed"), int):
        filed = me["filed"]
    elif late:
        filed = now
        notes.append(f"late this head is not in the listings (last {iso(asof)}): taken as filed now")
    else:
        return [f"filed {iso(now)}", f"unknown this head is not listed and read yet (last listing {iso(asof)})"]
    me_by = author.lower()
    earlier, unknown = [], []
    for k, o in prs.items():
        if k == pr or not k.isdigit() or not isinstance(o, dict) or o.get("rejected"):
            continue
        if o.get("files") is None:   # not read yet: author, time and files unknown; opened after this filing: later
            if int(o.get("created", 0)) > filed:
                continue
            if now - int(o.get("seen", now)) > stale_go:
                notes.append(f"late #{k}: its head has not been read since {iso(o.get('seen', now))}")
            else:
                unknown.append(k)
            continue
        if str(o.get("by", "")).lower() == me_by:
            continue
        of = int(o["filed"])
        if (of, int(k)) >= (filed, int(pr)) or now - of >= hold or path not in o["files"]:
            continue
        earlier.append((of, int(k), o["head"]))
    out = [f"filed {iso(filed)}"] + notes + [f"earlier {k} {h} {iso(t)}" for t, k, h in sorted(earlier)]
    if unknown:
        u = sorted(unknown, key=int)
        out.append(f"unknown the files of #{', #'.join(u[:5])}{' and more' if len(u) > 5 else ''} are not read yet")
    if not earlier and not unknown:
        out.append("clear")
    return out


def filed_of(repo, number):
    owner, name = repo.split("/", 1)
    q = "query($o:String!,$r:String!,$n:Int!){repository(owner:$o,name:$r){pullRequest(number:$n){%s}}}" % DETAILS
    pr = gh_graphql(q, o=owner, r=name, n=int(number))["repository"]["pullRequest"]
    p = push_time(pr)
    return "now" if p is None else iso(max(p, floor_time(pr)))


def main(argv):
    try:
        if len(argv) == 5 and argv[0] == "refresh":
            refresh(*argv[1:])
        elif len(argv) == 2 and argv[0] == "since":
            since(argv[1])
        elif len(argv) in (6, 7) and argv[0] == "check":
            print("\n".join(check(*argv[1:])))
        elif len(argv) == 3 and argv[0] == "filed":
            print(filed_of(argv[1], argv[2]))
        else:
            print(__doc__.split("Commands:")[1], file=sys.stderr)
            return 2
    except (RuntimeError, OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as e:
        print(f"filing order: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
