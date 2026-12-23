#!/usr/bin/env python3
"""File-backed curl replacement. No sockets and no GitHub access."""
import base64
import functools
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import urllib.parse

root = Path(os.environ["REST_FIXTURE"])
args = sys.argv[1:]
assert args[0] == "-q" and "-K" in args and args[args.index("-K") + 1] == "-"
assert not any(a in args for a in ("-L", "--location", "--location-trusted"))
config = sys.stdin.read()
assert "Authorization: Bearer ghs_job_fixture" in config
assert "ghp_personal_fixture" not in config
assert not any("ghs_job_fixture" in a or "ghp_personal_fixture" in a for a in args)
url = urllib.parse.urlsplit(args[-1])
assert url.scheme == "https" and url.netloc == "api.github.com"
path = url.path.removeprefix("/repos/o/r/")
query = urllib.parse.parse_qs(url.query)
with (root / "calls").open("a") as f:
    f.write(path + "?" + url.query + "\n")
settings = json.loads((root / "settings").read_text())
status = settings.get("status", 200)
headers = f"HTTP/2 {status}\r\nX-RateLimit-Remaining: {settings.get('remaining', 4999)}\r\nX-RateLimit-Reset: {int(time.time()) + 3600}\r\n"
if settings.get("headerless"):
    headers = f"HTTP/2 {status}\r\n"
if "retry" in settings:
    headers += f"Retry-After: {settings['retry']}\r\n"
if status == 302:
    headers += "Location: https://redirect.invalid/steal\r\n"
Path(args[args.index("--dump-header") + 1]).write_bytes((headers + "\r\n").encode())


def git(*argv):
    return subprocess.check_output([os.environ["REST_REAL_GIT"], "-C", str(root / "src"), *argv])


@functools.lru_cache(maxsize=None)
def rev(name):
    return git("rev-parse", name).decode().strip()


def commit(head):
    fields = git("show", "-s", "--format=%an%x00%ae%x00%aI%x00%cn%x00%ce%x00%cI", head).decode().strip().split("\0")
    raw = git("cat-file", "commit", head).decode()
    parents = [{"sha": p} for p in git("show", "-s", "--format=%P", head).decode().split()]
    return {"sha": head, "tree": {"sha": rev(head + "^{tree}")}, "parents": parents,
            "author": dict(zip(("name", "email", "date"), fields[:3])),
            "committer": dict(zip(("name", "email", "date"), fields[3:])), "message": raw.partition("\n\n")[2].rstrip("\n")}


def changed(base, head):
    rows = []
    for line in git("diff", "--name-status", "--no-renames", base, head).decode().splitlines():
        status, name = line.split("\t")
        rows.append({"filename": name, "status": {"A": "added", "D": "removed"}.get(status, "modified"),
                     "sha": rev((base if status == "D" else head) + ":" + name)})
    return rows


def rest_commit(head):
    c = commit(head)
    result = {"sha": head, "commit": {k: v for k, v in c.items() if k not in ("sha", "parents")}, "parents": c["parents"]}
    return result


def answer():
    if status != 200:
        return {"message": "fixture refused"}
    if path == "git/ref/heads/main":
        return {"object": {"type": "commit", "sha": rev("main")}}
    if path.startswith("git/commits/"):
        return commit(path.split("/")[-1])
    if path.startswith("git/trees/"):
        sha = path.split("/")[-1]
        rows = []
        for line in git("ls-tree", "-z", sha).decode().split("\0"):
            if not line:
                continue
            meta, name = line.split("\t")
            mode, kind, blob = meta.split()
            rows.append({"path": name, "mode": mode, "type": kind, "sha": blob})
        if settings.get("bad_tree") and rows:
            rows[0]["sha"] = "0" * 40
        return {"sha": sha, "truncated": settings.get("truncated", False), "tree": rows}
    if path.startswith("git/blobs/"):
        sha = path.split("/")[-1]
        data = git("cat-file", "blob", sha)
        if settings.get("bad_blob"):
            data += b"wrong bytes"
        return {"sha": sha, "encoding": "base64", "content": base64.b64encode(data).decode()}
    if path.startswith("compare/"):
        base, head = path.split("/")[-1].split("...")
        mb = git("merge-base", base, head).decode().strip()
        if settings.get("spoof_merge_base"):
            mb = head
        commits = git("rev-list", "--reverse", mb + ".." + head).decode().split()
        # GitHub's real shape: commits is paginated; there is NO head_commit.
        result = {"base_commit": rest_commit(base), "merge_base_commit": rest_commit(mb),
                  "commits": [rest_commit(c) for c in commits[:int(query.get("per_page", [250])[0])]],
                  "status": "identical" if base == head else "ahead" if mb == base else "behind" if mb == head else "diverged",
                  "total_commits": len(commits)}
        if not settings.get("bad_tree") and not settings.get("truncated"):
            result["files"] = changed(mb, head)[:300]
        return result
    count = settings.get("pulls", 301)
    def pull(n):
        return {"number": n, "state": "closed" if n in settings.get("closed", []) else "open",
                "head": {"sha": settings.get("pull_heads", {}).get(str(n), settings.get("pull_head", rev("pr")))}}
    if path == "pulls":
        page = int(query["page"][0])
        nums = [n for n in range(1, count + 1) if n not in settings.get("closed", [])]
        return [pull(n) for n in nums[(page - 1) * 100:page * 100]]
    if path.startswith("pulls/"):
        return pull(int(path.split("/")[-1]))
    raise AssertionError(path)


response = json.dumps(answer())
Path(args[args.index("--output") + 1]).write_text(response)
with (root / "answers").open("a") as f:
    f.write(response + "\n")
sys.exit(settings.get("curl_exit", 0))
