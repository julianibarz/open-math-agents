#!/usr/bin/env python3
"""Build C's finalization interface for build F (OFF by default).

F supplies confirmed journal landings, restores their Git objects, and completes
main_sync before calling finalize_landed. F alone retries from its journal.
No pending-page sweep, working-tree reads, fetching, publishing or payout here.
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


def git(*args, repo=".", exit_code=False):
    r = subprocess.run(["git", "-C", os.fspath(repo), *args], env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=30)
    if exit_code and r.returncode in (0, 1):
        return r.returncode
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


def verify_landing(row, sha, repo, ancestry):
    commit, path, blob = (row[k] for k in ("commit", "path", "blob"))
    # F persists the exact remote main tip observed just after its push. Local
    # ancestry alone cannot distinguish a main landing from a merged side branch.
    confirmed = row.get("push_confirmed_main")
    if confirmed is None:
        raise Refused("journal lacks main push confirmation")
    if confirmed != commit:
        raise AttributionConflict("main push confirmation does not name the landing")
    # F already journaled L. Inspect only L and its parent, never search for L
    # from the root. A later attribution-only commit cannot claim existing bytes.
    if tree_blob(commit, path, repo) != blob or tree_blob(commit + "^1", path, repo) == blob:
        raise AttributionConflict("journal commit did not land these bytes")
    key = (commit, sha)
    if key not in ancestry:
        try:
            # A confirmed main landing remains eligible at any depth. Share
            # reachability (or its failure) across receipts in the same push.
            ancestry[key] = git("merge-base", "--is-ancestor", commit, sha, repo=repo, exit_code=True)
        except (Refused, subprocess.TimeoutExpired):
            ancestry[key] = None
    if ancestry[key] is None:
        raise Refused("landing ancestry unavailable")
    if ancestry[key] != 0:
        raise AttributionConflict("confirmed journal landing is no longer on main")


def enabled():
    if os.environ.get("OMA_MIRROR_FINAL_CREDIT", "0").strip() != "1":
        return False
    if (os.environ.get("OMA_PUBLISHER_MIRROR", "0").strip() != "1"
            or os.environ.get("OMA_MAIN_WRITER", "").strip() != "sole-publisher"):
        print("OMA_MIRROR_FINAL_CREDIT refused: requires OMA_PUBLISHER_MIRROR=1 "
              "and OMA_MAIN_WRITER=sole-publisher; legacy credit unchanged", file=sys.stderr)
        return False
    return True


def validate_landing(row):
    if not isinstance(row, dict):
        raise AttributionConflict("invalid journal receipt")
    seq = row.get("seq")
    if type(seq) is not int or not 0 < seq <= 9007199254740991:
        raise AttributionConflict("invalid receipt number")
    for key, pattern in (("path", PATH), ("blob", HEX40), ("commit", HEX40), ("sha256", HEX64)):
        if not isinstance(row.get(key), str) or not pattern.fullmatch(row[key]):
            raise AttributionConflict("invalid journal identity")


def landing_attribution(row, commit, repo):
    """Trust the site's landing format, never a Receipt line copied into a PR/merge.

    Require the publisher marker, the bot, a single parent, the claim,
    and this receipt's identity. Build C requires the entry hash (no legacy fallback).
    Missing/foreign evidence holds the receipt for explicit mirror_conflict withdrawal.
    """
    handle, entry, claim = (row.get(k) for k in ("handle", "entryHash", "claim"))
    if (not isinstance(handle, str) or not re.fullmatch(r"[A-Za-z0-9-]{1,39}", handle)
            or not isinstance(entry, str) or not HEX64.fullmatch(entry)
            or not isinstance(claim, str) or not re.fullmatch(r"c[A-Za-z0-9]+", claim)):
        raise AttributionConflict("receipt attribution unavailable")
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
            or published != [PUBLISHED_BY] or lines[-1] != PUBLISHED_BY):
        raise AttributionConflict("landing attribution conflict; hold for explicit mirror_conflict withdrawal")
    return {"handle": handle, "entryHash": entry, "claim": claim}


def request_for(row, sha, repo, ancestry):
    validate_landing(row)
    attribution = landing_attribution(row, row["commit"], repo)
    verify_landing(row, sha, repo, ancestry)
    # Read by immutable object ID, including in a bare/sparse checkout. F must
    # hydrate missing objects before retrying; never use checkout or HTTP bytes.
    content = git("cat-file", "blob", row["blob"], repo=repo)
    if hashlib.sha256(content).hexdigest() != row["sha256"]:
        raise AttributionConflict("mirror bytes differ from journal receipt")
    landing = {k: row[k] for k in ("seq", "path", "blob", "commit")}
    landing["attribution"] = attribution
    return {"action": "mirrored", "seqs": [row["seq"]], "mirror_sha": sha, "landings": [landing]}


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
    """Finalize F's confirmed journal rows independently; retry unresolved rows.

    Each row: seq, path, blob, commit (L), push_confirmed_main (L), sha256,
    handle, entryHash, claim. F records push_confirmed_main only from a push
    result or immediate remote-main observation confirming that main became L.
    index_sha (U) is the fetched/indexed main tip, possibly after replacement.
    Returns {ok, matched, updated, results}; each result has seq and status
    final/conflict/retry. Global envelope/history errors raise Refused. Nothing
    here revokes credit. A disabled call returns before reading files or Git.
    """
    if not enabled():
        return {"ok": True, "disabled": True, "matched": 0, "updated": 0}
    if not isinstance(landed, list) or len(landed) > 2000:
        raise Refused("expected at most 2000 journal receipts")
    main_tip(index_sha, repo, main_ref)
    send = send or post
    results, matched, updated = [], 0, 0
    seqs = [r.get("seq") for r in landed if isinstance(r, dict) and type(r.get("seq")) is int]
    duplicates = {seq for seq in seqs if seqs.count(seq) > 1}
    ancestry = {}
    for row in landed:
        seq = row.get("seq") if isinstance(row, dict) and type(row.get("seq")) is int else None
        try:
            if seq in duplicates:
                raise AttributionConflict("duplicate journal receipt")
            request = request_for(row, index_sha, repo, ancestry)
            # A changed snapshot refuses this report; prior final rows remain final.
            main_tip(index_sha, repo, main_ref)
            matched += 1
            answer = send(request)
            if (not isinstance(answer, dict) or answer.get("ok") is not True
                    or type(answer.get("updated")) is not int or answer["updated"] not in (0, 1)
                    or answer.get("finalized") != [seq]
                    or type(answer["finalized"][0]) is not int):
                raise Refused("site did not confirm finalization")
            updated += answer["updated"]
            results.append({"seq": seq, "status": "final", "updated": answer["updated"]})
        except AttributionConflict:
            results.append({"seq": seq, "status": "conflict"})
        except Exception:
            # Missing objects, refusals and transport failures are retryable per
            # receipt. Never log raw exceptions (they may contain credentials).
            results.append({"seq": seq, "status": "retry"})
    return {"ok": all(r["status"] == "final" for r in results),
            "matched": matched, "updated": updated, "results": results}


def main(argv=None):
    if not enabled():
        return 2 if os.environ.get("OMA_MIRROR_FINAL_CREDIT", "0").strip() == "1" else 0
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("finalize")
    p.add_argument("landed")
    p.add_argument("sha")
    p.add_argument("--repo", default=".")
    p.add_argument("--main-ref", default="refs/remotes/origin/main")
    args = ap.parse_args(argv)
    try:
        with open(args.landed, encoding="utf-8") as f:
            landed = json.load(f)
        result = finalize_landed(landed, args.sha, repo=args.repo, main_ref=args.main_ref)
        print(json.dumps(result, sort_keys=True))
        return 0 if result["ok"] else 1
    except Exception:
        print("mirror transition not confirmed; retain journal and retry after checking main and the site", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
