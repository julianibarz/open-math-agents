#!/usr/bin/env python3
"""Finalize confirmed main landings (default OFF; never pushes or awards points).

finalize LANDED INDEX_SHA: LANDED is [{path, blob, commit}]. main_sync must have
completed at INDEX_SHA. prepare PAGE LANDED INDEX_SHA emits the wire request offline.
reconcile INDEX_SHA recovers missed reports from mirror_pending and local main history.
All git reads are local; missing/shallow history fails closed. See NOTES.md.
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
HEX64 = re.compile(r"[0-9a-f]{64}")
BOT = "github-actions[bot]"
BOT_EMAIL = "41898282+github-actions[bot]@users.noreply.github.com"
PUBLISHED_BY = "Published-by: oma-sole-publisher"


class Refused(Exception):
    pass


class AttributionConflict(Refused):
    pass


def git(*args, repo="."):
    r = subprocess.run(["git", "-C", os.fspath(repo), *args], env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=30)
    if r.returncode:
        raise Refused("local main evidence unavailable")
    return r.stdout


def main_tip(sha, repo, main_ref):
    if (not isinstance(sha, str) or not HEX40.fullmatch(sha)
            or git("rev-parse", main_ref, repo=repo).decode().strip() != sha
            or git("rev-parse", "--is-shallow-repository", repo=repo).strip() != b"false"):
        raise Refused("index SHA must be the fetched main tip with complete local history")


def tree_blob(sha, path, repo):
    tree = git("ls-tree", sha, "--", path, repo=repo).decode().strip().split()
    if not tree:
        return None
    if len(tree) != 4 or tree[0] not in ("100644", "100755") or tree[1] != "blob" or tree[3] != path:
        raise Refused("main path is not a regular file")
    return tree[2]


def first_landing(path, blob, sha, repo):
    # First-parent history means a merge is the landing, not an unmerged branch's commit.
    if tree_blob(sha, path, repo) != blob:
        raise Refused("mirror file is absent or differs on main")
    for commit in git("rev-list", "--first-parent", "--full-history", "--reverse", sha, "--", path,
                      repo=repo).decode().splitlines():
        if tree_blob(commit, path, repo) == blob:
            return commit
    raise Refused("landing commit unavailable")


def validate_landings(landed, sha, repo=".", main_ref="refs/remotes/origin/main"):
    main_tip(sha, repo, main_ref)
    if not isinstance(landed, list) or not 1 <= len(landed) <= 2000:
        raise Refused("invalid landed list")
    paths = set()
    for row in landed:
        if not isinstance(row, dict):
            raise Refused("invalid landing")
        path, blob, commit = row.get("path"), row.get("blob"), row.get("commit")
        if (not isinstance(path, str) or not PATH.fullmatch(path) or path in paths
                or not isinstance(blob, str) or not HEX40.fullmatch(blob)
                or not isinstance(commit, str) or not HEX40.fullmatch(commit)):
            raise Refused("invalid landing identity")
        if first_landing(path, blob, sha, repo) != commit:
            raise Refused("commit is not the first main landing of these bytes")
        paths.add(path)
    return {r["path"]: r for r in landed}


def page_files(page):
    files = page.get("files") if isinstance(page, dict) and page.get("ok") is True else None
    if not isinstance(files, list) or len(files) > 2000:
        raise Refused("invalid mirror page")
    seqs, paths = set(), set()
    for row in files:
        if not isinstance(row, dict):
            raise Refused("invalid mirror row")
        seq, path, blob = row.get("seq"), row.get("path"), row.get("gitBlob")
        if (type(seq) is not int or not 0 < seq <= 9007199254740991 or seq in seqs
                or not isinstance(path, str) or not PATH.fullmatch(path) or path in paths
                or not isinstance(blob, str) or not HEX40.fullmatch(blob)):
            raise Refused("invalid mirror identity")
        seqs.add(seq); paths.add(path)
    return files


def landing_attribution(row, commit, repo):
    """Trust the site's landing format, never a Receipt line copied into a PR/merge.

    Like site_batch.sh's recovery, require the bot, a single parent, the claim,
    and this receipt's identity. Build C requires the entry hash (no legacy fallback).
    Missing/foreign evidence holds the receipt for explicit mirror_conflict withdrawal.
    """
    handle, entry, claim = (row.get(k) for k in ("handle", "entryHash", "claim"))
    if (not isinstance(handle, str) or not re.fullmatch(r"[A-Za-z0-9-]{1,39}", handle)
            or not isinstance(entry, str) or not HEX64.fullmatch(entry)
            or not isinstance(claim, str) or not re.fullmatch(r"c[A-Za-z0-9]+", claim)):
        raise Refused("receipt attribution unavailable")
    parts = git("show", "-s", "--format=%P%x00%an%x00%ae%x00%cn%x00%ce%x00%B", commit,
                repo=repo).decode().split("\0", 5)
    parents, author, email, committer, committer_email, body = parts
    lines = body.strip().splitlines()
    subject = re.fullmatch(r"\[site\] [1-9][0-9]* files \(claims? (c[A-Za-z0-9]+(?: c[A-Za-z0-9]+)*)\)", lines[0]) if lines else None
    expected = f"Receipt: {row['seq']} {row['path']} {handle} {entry}"
    # Neither duplicate/ambiguous attribution nor another receipt for the same path is accepted.
    receipts = [line for line in lines if line.startswith("Receipt:") and
                (line.split()[1:2] == [str(row['seq'])] or line.split()[2:3] == [row['path']])]
    published = [line for line in lines if line.startswith("Published-by:")]
    if (not HEX40.fullmatch(parents) or (author, email, committer, committer_email) != (BOT, BOT_EMAIL, BOT, BOT_EMAIL)
            or not subject or claim not in subject[1].split() or receipts != [expected]
            or (published and (published != [PUBLISHED_BY] or lines[-1] != PUBLISHED_BY))):
        raise AttributionConflict("landing attribution conflict; hold for explicit mirror_conflict withdrawal")
    return {"handle": handle, "entryHash": entry, "claim": claim}


def request_for(files, landed, sha, repo):
    rows = []
    for row in files:
        item = landed.get(row["path"])
        if item is None or item["blob"] != row["gitBlob"]:
            continue  # Other receipts may be pending; only this exact landing is reported.
        content = git("cat-file", "blob", row["gitBlob"], repo=repo)
        if hashlib.sha256(content).hexdigest() != row.get("sha256"):
            raise Refused("mirror bytes differ from receipt")
        attribution = landing_attribution(row, item["commit"], repo)
        rows.append({"seq": row["seq"], **{k: item[k] for k in ("path", "blob", "commit")}, "attribution": attribution})
    return {"action": "mirrored", "seqs": [r["seq"] for r in rows], "mirror_sha": sha, "landings": rows}


def prepare(page, landed, sha, *, repo=".", main_ref="refs/remotes/origin/main"):
    return request_for(page_files(page), validate_landings(landed, sha, repo, main_ref), sha, repo)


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
    return answer


def finalize_landed(landed, index_sha, *, repo=".", main_ref="refs/remotes/origin/main", send=None):
    """Publisher interface: call after confirmed push and main_sync. Retry the same list on failure.

    Returns {ok, matched, updated}. Zero matches is a successful no-op (ordinary
    landings or an already-finalized report). The flag is checked before any I/O.
    The authenticated endpoint rejects unsettled receipts even on a partial update.
    """
    if os.environ.get("OMA_MIRROR_FINAL_CREDIT", "0") != "1":
        return {"ok": True, "disabled": True, "matched": 0, "updated": 0}
    send = send or post
    checked = validate_landings(landed, index_sha, repo, main_ref)
    return pending_reports(index_sha, repo, main_ref, send, checked)


def pending_reports(sha, repo, main_ref, send, landed=None):
    after, matched, updated = 0, 0, 0
    while True:
        page = send({"action": "mirror_pending", "limit": 200, "after": after})
        files = page_files(page)
        if any(r["seq"] <= after for r in files) or [r["seq"] for r in files] != sorted(r["seq"] for r in files):
            raise Refused("mirror cursor did not advance")
        selected = landed
        if selected is None:
            selected = {}
            for row in files:
                if tree_blob(sha, row["path"], repo) == row["gitBlob"]:
                    selected[row["path"]] = {"path": row["path"], "blob": row["gitBlob"],
                        "commit": first_landing(row["path"], row["gitBlob"], sha, repo)}
        request = request_for(files, selected, sha, repo)
        if request["seqs"]:
            # Recheck the local ref too: never silently report a snapshot different from the caller's.
            main_tip(sha, repo, main_ref)
            answer = send(request)
            if not isinstance(answer, dict) or answer.get("ok") is not True:
                raise Refused("site refused mirror transition")
            matched += len(request["seqs"])
            updated += int(answer.get("updated", 0))
        if page.get("more") is False:
            return {"ok": True, "matched": matched, "updated": updated}
        if page.get("more") is not True or not files:
            raise Refused("invalid mirror pagination")
        after = files[-1]["seq"]


def reconcile(index_sha, *, repo=".", main_ref="refs/remotes/origin/main", send=None):
    """Recover missed notifications using only pending receipts already present on fetched main."""
    if os.environ.get("OMA_MIRROR_FINAL_CREDIT", "0") != "1":
        return {"ok": True, "disabled": True, "matched": 0, "updated": 0}
    main_tip(index_sha, repo, main_ref)
    return pending_reports(index_sha, repo, main_ref, send or post)


def main(argv=None):
    if os.environ.get("OMA_MIRROR_FINAL_CREDIT", "0") != "1":
        return 0
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="command", required=True)
    for mode in ("prepare", "finalize", "reconcile"):
        p = sub.add_parser(mode)
        if mode == "prepare":
            p.add_argument("page")
        if mode != "reconcile":
            p.add_argument("landed")
        p.add_argument("sha")
        p.add_argument("--repo", default=".")
        p.add_argument("--main-ref", default="refs/remotes/origin/main")
    args = ap.parse_args(argv)
    try:
        opts = {"repo": args.repo, "main_ref": args.main_ref}
        if args.command == "reconcile":
            result = reconcile(args.sha, **opts)
        else:
            with open(args.landed, encoding="utf-8") as f:
                landed = json.load(f)
            if args.command == "prepare":
                with open(args.page, encoding="utf-8") as f:
                    result = prepare(json.load(f), landed, args.sha, **opts)
            else:
                result = finalize_landed(landed, args.sha, **opts)
        print(json.dumps(result, sort_keys=True))
        return 0
    except AttributionConflict:
        print("mirror attribution conflict; held provisional; resolve with mirror_revoke reason mirror_conflict", file=sys.stderr)
        return 1
    except Exception:
        print("mirror transition not confirmed; retry after checking main and the site", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
