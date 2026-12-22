#!/usr/bin/env python3
"""Build C post-landing hook: prepare/report PAGE SHA, or expire.

PAGE is an exact mirror_pending response; SHA must be the fetched origin/main tip.
The bulk publisher must push first, fetch origin/main, and complete main_sync for SHA
before report. This hook does not publish files or award points. prepare is offline.
No tokens are written to disk or printed; transport errors are fixed messages.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.parse
import urllib.request

HEX40 = re.compile(r"[0-9a-f]{40}")
PATH = re.compile(r"(?:proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")


class Refused(Exception):
    pass


def git(*args):
    r = subprocess.run(["git", *args], env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=30)
    if r.returncode:
        raise Refused("local main evidence unavailable")
    return r.stdout


def prepare(page, sha):
    if not HEX40.fullmatch(sha) or git("rev-parse", "refs/remotes/origin/main").decode().strip() != sha:
        raise Refused("mirror SHA must be the fetched origin/main tip")
    files = page.get("files") if isinstance(page, dict) and page.get("ok") is True else None
    if not isinstance(files, list) or not 1 <= len(files) <= 2000:
        raise Refused("invalid mirror page")
    seqs, paths = [], set()
    for row in files:
        if not isinstance(row, dict):
            raise Refused("invalid mirror row")
        seq, path, blob = row.get("seq"), row.get("path"), row.get("gitBlob")
        if (type(seq) is not int or not 0 < seq <= 9007199254740991 or seq in seqs
                or not isinstance(path, str) or not PATH.fullmatch(path) or path in paths
                or not isinstance(blob, str) or not HEX40.fullmatch(blob)):
            raise Refused("invalid mirror identity")
        tree = git("ls-tree", sha, "--", path).decode().strip().split()
        if len(tree) != 4 or tree[0] not in ("100644", "100755") or tree[1:] != ["blob", blob, path]:
            raise Refused("mirror file is absent or differs on main")
        content = git("cat-file", "blob", f"{sha}:{path}")
        if hashlib.sha256(content).hexdigest() != row.get("sha256"):
            raise Refused("mirror bytes differ from receipt")
        seqs.append(seq)
        paths.add(path)
    return {"action": "mirrored", "seqs": seqs, "mirror_sha": sha}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def read_json(req):
    with urllib.request.build_opener(NoRedirect).open(req, timeout=30) as r:
        return json.load(r)


def post(body):
    site = os.environ.get("OMA_SITE", "https://lefttosolve.com").rstrip("/")
    if site != "https://lefttosolve.com":
        raise Refused("this hook requires the production site")
    oidc = os.environ.get("SITE_OIDC")
    if not oidc:
        url = os.environ.get("ACTIONS_ID_TOKEN_REQUEST_URL", "")
        bearer = os.environ.get("ACTIONS_ID_TOKEN_REQUEST_TOKEN", "")
        if urllib.parse.urlsplit(url).scheme != "https" or not bearer:
            raise Refused("workflow identity unavailable")
        url += ("&" if "?" in url else "?") + "audience=lefttosolve.com"
        oidc = read_json(urllib.request.Request(url, headers={"Authorization": "bearer " + bearer})).get("value")
    if not isinstance(oidc, str) or not oidc:
        raise Refused("workflow identity unavailable")
    answer = read_json(urllib.request.Request(site + "/api/queue", method="POST",
        data=json.dumps({**body, "oidc": oidc}).encode(), headers={"Content-Type": "application/json"}))
    if not isinstance(answer, dict) or answer.get("ok") is not True:
        raise Refused("site refused mirror transition")
    if body["action"] == "mirrored":
        # Idempotent reports return updated=0. The caller can retry after main_sync;
        # completion must be checked by re-reading mirror_pending, not inferred from this count.
        return {"ok": True, "updated": int(answer.get("updated", 0))}
    return {"ok": True, "revoked": int(answer.get("revoked", 0))}


def main(argv=None):
    if os.environ.get("OMA_MIRROR_FINAL_CREDIT", "0") != "1":
        return 0
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="command", required=True)
    for mode in ("prepare", "report"):
        p = sub.add_parser(mode)
        p.add_argument("page")
        p.add_argument("sha")
    sub.add_parser("expire")
    args = ap.parse_args(argv)
    try:
        if args.command == "expire":
            result = post({"action": "mirror_expire"})
        else:
            with open(args.page, encoding="utf-8") as f:
                request = prepare(json.load(f), args.sha)
            result = request if args.command == "prepare" else post(request)
        print(json.dumps(result, sort_keys=True))
        return 0
    except Exception:
        print("mirror transition not confirmed; retry after checking main and the site", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
