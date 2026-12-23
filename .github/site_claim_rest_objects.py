"""Verified object primitives copied from rb/tools/api_objects.py (claim reader only)."""
import base64
import datetime
import hashlib
import os
import re
import subprocess
import time

OID = re.compile(r"[0-9a-f]{40}")
class NoAnswer(Exception):
    """GitHub did not give the object: nothing is built from it."""


BAD = (NoAnswer, KeyError, IndexError, TypeError, ValueError, AttributeError, OSError, subprocess.SubprocessError)


def number(name, default):
    value = os.environ.get(name, "")
    return int(value) if re.fullmatch(r"[0-9]{1,6}", value) else default


def oid_of(kind, data):
    return hashlib.sha1(b"%s %d\0" % (kind.encode(), len(data)) + data).hexdigest()


def git(directory, *args, data=None, env=None):
    return subprocess.run(["git", "--git-dir", directory, *args], input=data, capture_output=True, check=True, timeout=60,
                          env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "LC_ALL": "C", **(env or {})}).stdout


def stamps(date):
    """Git's "<seconds> <zone>" for a date of the API, which drops the zone: every zone, the likeliest first."""
    seconds = int(datetime.datetime.fromisoformat(date.replace("Z", "+00:00")).timestamp())
    return [f"{seconds} {'-' if m < 0 else '+'}{abs(m) // 60:02d}{abs(m) % 60:02d}"
            for m in sorted(range(-12 * 60, 14 * 60 + 1, 15), key=abs)]


def commit_bytes(oid, commit, parents):
    """The commit <oid> as Git stores it, from the API's description. NoAnswer unless its id is <oid>."""
    said = commit.get("verification") or {}
    if said.get("payload") and said.get("signature"):
        head, _, body = said["payload"].partition("\n\n")
        lines = said["signature"].rstrip("\n").replace("\n", "\n ")
        for end in ("", "\n ", "\n \n "):
            data = f"{head}\ngpgsig {lines}{end}\n\n{body}".encode()
            if oid_of("commit", data) == oid:
                return data
        raise NoAnswer("signed commit")
    author, committer = commit["author"], commit["committer"]
    first = f"tree {commit['tree']['sha']}\n" + "".join(f"parent {p['sha']}\n" for p in parents)
    ours, theirs = stamps(author["date"]), stamps(committer["date"])
    pairs = list(zip(ours, theirs)) + [(a, c) for a in ours for c in theirs]
    for end in ("\n", ""):
        for a, c in pairs:
            data = (f"{first}author {author['name']} <{author['email']}> {a}\n"
                    f"committer {committer['name']} <{committer['email']}> {c}\n\n{commit['message']}{end}").encode()
            if oid_of("commit", data) == oid:
                return data
    raise NoAnswer("commit")


def store(directory, kind, data, oid, env=None):
    if oid_of(kind, data) != oid or \
            git(directory, "hash-object", "-t", kind, "-w", "--stdin", data=data, env=env).decode().strip() != oid:
        raise NoAnswer("object id")


def missing(directory, oids, env=None):
    said = git(directory, "cat-file", "--batch-check=%(objectname)", data="".join(o + "\n" for o in oids).encode(), env=env)
    return [line.split()[0].decode() for line in said.splitlines() if line.endswith(b" missing")]


class Api:
    def __init__(self, repository, seconds):
        if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
            raise NoAnswer("repository")
        self.repository, self.end, self.made = repository, time.monotonic() + seconds, 0

    def blob(self, oid):
        said = self.get(f"git/blobs/{oid}")
        if said["encoding"] != "base64":
            raise NoAnswer("blob")
        data = base64.b64decode(said["content"])
        if oid_of("blob", data) != oid:
            raise NoAnswer("blob")
        return data
