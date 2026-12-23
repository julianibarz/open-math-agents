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


def answer():
    if status != 200:
        return {"message": "fixture refused"}
    if path == "git/ref/heads/main":
        return {"object": {"type": "commit", "sha": rev("main")}}
    if path.startswith("git/ref/pull/"):
        ref = "refs/" + path.removeprefix("git/ref/")
        return {"ref": ref, "object": {"type": "commit", "sha": rev(ref)}}
    if path.startswith("compare/"):
        main, head = path.removeprefix("compare/").split("...")
        base = git("merge-base", main, head).decode().strip()
        commits = []
        for sha in git("rev-list", "--reverse", "--topo-order", f"{main}..{head}").decode().split():
            c = commit(sha)
            if settings.get("bad_head_commit"):
                c["message"] += "wrong bytes"
            commits.append({"sha": sha, "commit": c, "parents": c["parents"]})
        rows = git("diff", "--name-status", "--no-renames", "-z", base, head).decode().split("\0")[:-1]
        files = [{"filename": name, "status": {"A": "added", "D": "removed", "M": "modified"}[status],
                  "sha": rev(f"{base if status == 'D' else head}:{name}")}
                 for status, name in zip(rows[::2], rows[1::2])]
        if settings.get("omit_file"):
            files = files[1:]
        if settings.get("full_files"):
            files = files * 300
        return {"base_commit": {"sha": main}, "merge_base_commit": {"sha": base},
                "total_commits": len(commits), "commits": commits, "files": files}
    if path.startswith("git/commits/"):
        c = commit(path.split("/")[-1])
        if settings.get("bad_commit"):
            c["message"] += "wrong bytes"
        if settings.get("bad_parent"):
            c["parents"] = []
        return c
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
    raise AssertionError(path)


response = json.dumps(answer())
Path(args[args.index("--output") + 1]).write_text(response)
with (root / "answers").open("a") as f:
    f.write(response + "\n")
sys.exit(settings.get("curl_exit", 0))
