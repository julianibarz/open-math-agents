#!/usr/bin/env python3
"""Run the already-proved gate through lint from the exact proposed main parent.

Only selected paths are read; no checkout, catalogue history or site index is used.
The incumbent length comparison is prooflen.py's batch_check/verdict_one rule.
Twins share taken-core.ts's data, rather than a second list in the mirror.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

BASE_FILES = ("tools/lint.py", "tools/landing_recheck.py", "tools/prooflen.py", "data/twins.json")


def git(repo, *args, lazy=False):
    return subprocess.check_output(
        ["git", "--literal-pathspecs", "-C", repo, *args], env={**os.environ, "GIT_NO_LAZY_FETCH": "0" if lazy else "1"},
        stderr=subprocess.PIPE, timeout=60)


def entry(repo, main, path):
    raw = git(repo, "ls-tree", "-z", main, "--", path)
    if not raw:
        return None
    meta, found = raw.rstrip(b"\0").split(b"\t", 1)
    mode, kind, blob = meta.decode().split()
    if found.decode() != path or kind != "blob" or mode not in ("100644", "100755"):
        raise ValueError(f"unreadable regular file: {path}")
    return blob


def already_proved(path, source, present, read, prooflen, issues, step_re):
    if path.startswith("statements/"):
        return None
    pid = path.split("/", 1)[1][:-5]
    kind = "reduction" if path.startswith("reductions/") else "step" if step_re.fullmatch(pid) else "proof"
    reasons = issues(path, kind, pid, present=present)
    if reasons:
        return reasons[0].removeprefix("already proved: ")
    if path.startswith("proofs/") and path in present:
        old = len(prooflen.canonicalize(read(path).decode("utf-8", "replace")))
        new = len(prooflen.canonicalize(source().decode("utf-8", "replace")))
        if not prooflen.shorter(old, new):
            return f"{path} is on main; not at least 5% and 20 characters shorter (yours: {new}, current: {old})"
    return None


def check_main(repo, main, rows_file, *, base_paths, issues, step_re):
    """Called by the staged lint.py --already-proved; all rules/data are at main."""
    root = Path(__file__).resolve().parent.parent
    spec = importlib.util.spec_from_file_location("landing_prooflen", root / "tools/prooflen.py")
    prooflen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prooflen)
    rows = json.loads(Path(rows_file).read_text())
    for row in rows:
        if (not isinstance(row, dict) or not isinstance(row.get("index"), int)
                or not re.fullmatch(r"(?:proofs|statements)/[A-Za-z0-9_.'\-]+\.lean|reductions/[A-Za-z0-9_.'\-]+\.R\d{1,2}\.lean", row.get("path", ""))
                or not re.fullmatch(r"[0-9a-f]{40}", row.get("blob", ""))):
            raise ValueError("invalid recheck row")
    wanted = sorted({path for row in rows for path in base_paths(row["path"])})
    blobs = dict.fromkeys(wanted)
    # Batch exact path queries: do not walk the proof tree or spawn Git per row.
    for offset in range(0, len(wanted), 256):
        raw = git(repo, "ls-tree", "-z", main, "--", *wanted[offset:offset + 256])
        for record in raw.split(b"\0"):
            if not record:
                continue
            meta, path = record.split(b"\t", 1)
            mode, kind, blob = meta.decode().split()
            path = path.decode()
            if path not in blobs or mode not in ("100644", "100755") or kind != "blob":
                raise ValueError("unreadable proof tree entry")
            blobs[path] = blob

    present = {path for path, blob in blobs.items() if blob is not None}

    def read(path):
        return git(repo, "cat-file", "blob", blobs[path], lazy=True)

    results = []
    for row in rows:
        # Incoming blobs were verified and written locally by accept_mirror.
        source = lambda: git(repo, "cat-file", "blob", row["blob"])
        reason = already_proved(row["path"], source, present, read, prooflen, issues, step_re)
        results.append({"index": row["index"], "reason": f"already_proved:{reason}"[:240] if reason else None})
    print(json.dumps(results))


def stage_and_check(repo, main, rows_file):
    if not re.fullmatch(r"[0-9a-f]{40}", main):
        raise ValueError("main must be an exact commit")
    # The same main base as check.sh: trusted lint and length rules, with their data.
    # Missing code/data is inconclusive, never permission to land unchecked.
    with tempfile.TemporaryDirectory(prefix="mirror-recheck-") as tmp:
        base = Path(tmp)
        for path in BASE_FILES:
            blob = entry(repo, main, path)
            if blob is None:
                raise ValueError(f"missing recheck base: {path}")
            dest = base / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(git(repo, "cat-file", "blob", blob, lazy=True))
        subprocess.run([sys.executable, "-I", str(base / "tools/lint.py"), "--already-proved",
                        repo, main, rows_file], check=True, timeout=120)


if __name__ == "__main__":
    try:
        stage_and_check(*sys.argv[1:])
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        print(f"landing recheck unavailable: {exc}", file=sys.stderr)
        sys.exit(2)
