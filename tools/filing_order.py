"""Filing order for the merger: an earlier open submission of the same file, from another author, goes first.

The batch job (tools/batch_pr.sh) and the site's lanes (tools/site_batch.sh) already let an earlier open pull request,
batch or site receipt from another author go first. The merger (tools/verdict_one.sh) did not: a fresh single-file pull
request that checked quickly was merged ahead of earlier submissions of the same problem that were still waiting (a
batch, or a pull request whose check had not run yet), and took the first solve (issue #219053). This keeps the same
rule there, from what the merger already lists every 15 minutes (merger_loop.sh, publish_pending), so it costs no
GitHub call for a pull request that nobody else filed first.

refresh <filing dir> <open_all.jsonl> <st_rejected.json> <listed at, unix> <batch queue | ->
    After each listing of the open pull requests: records when this merger first saw each pull request's current head
    (seen.tsv, kept with the merger's state) and writes open.json, the open submissions with their filing time and the
    files they are for. The filing time of a pull request is when its current head was first seen: its opening time if
    it was opened since the listing before (its first head), else this listing's start (a head pushed onto an older
    pull request since the last listing: a new push is a new filing, so an old pull request cannot keep its place with
    content copied from a later one). On a first listing without saved state, every head counts as filed when its pull
    request was opened (the benefit of the doubt). A batch's files are those its description lists (the author's
    word, as in tools/site_batch.sh); the merger checks that its head really has the file before it holds for it. The
    batch queue is list_open_batches' output (tools/batch_lib.sh), "-" when it could not be read: the batches then keep
    the files of the last list that could, and batches_asof stays as it was.

check <filing dir> <path> <author> <pr> <head> [<now>]
    Prints "clear", "stale <reason>" (the listing does not show this pull request's head yet, or is older than it: held
    and asked again after the next listing), "late <reason>" (the listings have been failing for OMA_FILING_STALE_GO
    seconds: go ahead, logged) or one "earlier <pr> <head> <filed> <single|batch>" line per earlier submission that may
    hold this file, oldest first. A candidate holds only once the caller has seen the file at its head (a title or a
    description says nothing about the content). An earlier submission holds for at most OMA_FILING_HOLD_HOURS (120,
    as SITE_MISSING_HOLD_HOURS) after it was filed: one whose check never runs cannot hold a problem for good.
"""
import json
import os
import re
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

PREFIX = re.compile(r"^(proof|disproof|statement|reduction|reduce|step|formalize|Proof)\s*:\s*")
ID_RE = re.compile(r"[A-Za-z0-9_.'-]{1,200}")
PATH_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean")
HEAD_RE = re.compile(r"[0-9a-f]{40}")
BATCH_RE = re.compile(r"^[\s\x00-\x1f]*\[batch\]", re.I)


def iso(t):
    return datetime.fromtimestamp(int(t), timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def unix(s):
    try:
        return int(datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc).timestamp())
    except (TypeError, ValueError):
        return None


def title_id(title):
    """The problem id a single pull request is for: its title, as the merger publishes it (publish_pending)."""
    t = PREFIX.sub("", (title or "").strip()).strip()
    return t.lower() if ID_RE.fullmatch(t) else None


def write_whole(path, text):
    tmp = path.with_name(f".{path.name}.{os.getpid()}")
    tmp.write_text(text)
    os.replace(tmp, path)


def read_seen(path):
    """(pr, head) -> first seen (unix), and the listing time the file was written at (None: no saved state)."""
    seen, at = {}, None
    try:
        lines = path.read_text().splitlines()
    except OSError:
        return seen, None
    for line in lines:
        f = line.split("\t")
        if len(f) == 2 and f[0] == "listed" and f[1].isdigit():
            at = int(f[1])
        elif len(f) == 3 and f[0].isdigit() and HEAD_RE.fullmatch(f[1]) and f[2].isdigit():
            seen[(int(f[0]), f[1])] = int(f[2])
    return seen, at


def read_batches(queue):
    """list_open_batches' output: "<n> <author> <opened>" lines, and "<n>\t<path>" lines in <queue>.paths."""
    paths = {}
    with open(queue) as f:
        for line in f:
            p = line.split()
            if p and p[0].isdigit():
                paths.setdefault(int(p[0]), set())
    with open(queue + ".paths") as f:
        for line in f:
            p = line.rstrip("\n").split("\t")
            if len(p) == 2 and p[0].isdigit() and PATH_RE.fullmatch(p[1]) and int(p[0]) in paths:
                paths[int(p[0])].add(p[1])
    return paths


def refresh(fdir, open_all, rejected_json, listed_at, batch_queue):
    fdir = Path(fdir)
    fdir.mkdir(parents=True, exist_ok=True)
    listed_at = int(listed_at)
    seen, prev = read_seen(fdir / "seen.tsv")
    try:
        rejected = json.loads(Path(rejected_json).read_text())
    except (OSError, ValueError):
        rejected = {}
    try:
        old = json.loads((fdir / "open.json").read_text())
    except (OSError, ValueError):
        old = {}
    old_prs = old.get("prs", {}) if isinstance(old, dict) else {}
    if batch_queue != "-":
        batch_paths, batches_asof = read_batches(batch_queue), listed_at
    else:   # the batches keep the files of the last list that could be read
        batch_paths = {int(k): set(v.get("paths", [])) for k, v in old_prs.items() if isinstance(v, dict) and v.get("batch")}
        batches_asof = old.get("batches_asof") if isinstance(old, dict) else None
    known = {pr for pr, _ in seen}
    prs, new_seen = {}, {}
    with open(open_all) as f:
        for line in f:
            try:
                row = json.loads(line)
            except ValueError:
                continue
            n, head, by, created = row.get("number"), row.get("head"), row.get("by"), unix(row.get("created_at"))
            if type(n) is not int or not isinstance(head, str) or not HEAD_RE.fullmatch(head) or not isinstance(by, str) or created is None:
                continue
            first = seen.get((n, head))
            if first is None:
                # no saved state: the benefit of the doubt; a pull request opened since the last listing: its first head;
                # else a head pushed since the last listing
                first = created if prev is None or (n not in known and created > prev) else listed_at
            new_seen[(n, head)] = first
            batch = bool(BATCH_RE.match(row.get("title") or ""))
            entry = {"by": by, "head": head, "filed": first, "batch": batch}
            if str(n) in rejected:
                entry["rejected"] = True
            if batch:
                entry["paths"] = sorted(batch_paths.get(n, ()))
            else:
                tid = title_id(row.get("title"))
                if tid:
                    entry["id"] = tid
            prs[str(n)] = entry
    write_whole(fdir / "seen.tsv", f"listed\t{listed_at}\n" + "".join(
        f"{n}\t{h}\t{t}\n" for (n, h), t in sorted(new_seen.items())))
    since = old.get("since") if isinstance(old, dict) and isinstance(old.get("since"), int) else listed_at
    write_whole(fdir / "open.json", json.dumps({"asof": listed_at, "batches_asof": batches_asof, "since": since, "prs": prs}))
    print(f"filing order: {len(prs)} open pull requests ({sum(1 for v in prs.values() if v['batch'])} batches), "
          f"listed {iso(listed_at)}, batches as of {iso(batches_asof) if batches_asof else 'never'}")


def env_int(name, default):
    v = os.environ.get(name, "")
    return int(v) if v.isdigit() else default


def check(fdir, path, author, pr, head, now=None):
    now = int(now) if now else int(time.time())
    hold = env_int("OMA_FILING_HOLD_HOURS", 120) * 3600
    stale_go = env_int("OMA_FILING_STALE_GO", 7200)
    if not PATH_RE.fullmatch(path) or not pr.isdigit() or not HEAD_RE.fullmatch(head):
        return ["stale bad arguments"]
    try:
        data = json.loads((Path(fdir) / "open.json").read_text())
        asof, prs = int(data["asof"]), data["prs"]
        basof = data.get("batches_asof")
    except (OSError, ValueError, KeyError, TypeError):
        return ["stale no listing yet"]
    me = prs.get(pr)
    # since when the batches have not been listed: the last list, or (never listed) the first listing of this directory
    bsince = basof if isinstance(basof, int) else data.get("since") if isinstance(data.get("since"), int) else asof
    if me is None or me.get("head") != head:
        if now - asof > stale_go:
            return [f"late the open pull requests were last listed at {iso(asof)}"]
        return [f"stale head not listed yet (last listing {iso(asof)})"]
    filed = int(me["filed"])
    if not isinstance(basof, int) or basof < filed:
        if now - bsince > stale_go:
            return [f"late the open batches were last listed at {iso(basof) if isinstance(basof, int) else 'never'}"]
        return [f"stale open batches not listed since this head was filed ({iso(filed)})"]
    me_by = author.lower()
    fid = path.rsplit("/", 1)[-1][:-5].lower()
    out = []
    for k, o in prs.items():
        if k == pr or not isinstance(o, dict) or o.get("rejected") or str(o.get("by", "")).lower() == me_by:
            continue
        of = int(o.get("filed", 0))
        if (of, int(k)) >= (filed, int(pr)) or now - of >= hold:
            continue
        if o.get("batch"):
            if path not in o.get("paths", ()):
                continue
        elif o.get("id") != fid:
            continue
        out.append((of, int(k), o["head"], "batch" if o.get("batch") else "single"))
    if not out:
        return ["clear"]
    return [f"earlier {k} {h} {iso(t)} {kind}" for t, k, h, kind in sorted(out)]


def main(argv):
    if len(argv) == 6 and argv[0] == "refresh":
        refresh(*argv[1:])
        return 0
    if len(argv) in (6, 7) and argv[0] == "check":
        print("\n".join(check(*argv[1:])))
        return 0
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
