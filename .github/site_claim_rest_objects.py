"""Deadline-bound claim writes, reusing tools/api_objects.py's verified primitives.

Each reader has its own deadline. Map/blocker Git calls retain their existing
timeouts, even when a claim reader lives in the same Python process.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import time


class Objects:
    def __init__(self, shared, seconds):
        self.shared = shared
        self.end = time.monotonic() + seconds

    def __getattr__(self, name):
        return getattr(self.shared, name)

    def git(self, directory, *args, data=None, env=None):
        seconds = min(60, self.end - time.monotonic())
        if seconds <= 0:
            raise self.NoAnswer("claim object time cap")
        return subprocess.run(
            ["git", "--git-dir", directory, *args], input=data,
            capture_output=True, check=True, timeout=seconds,
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "LC_ALL": "C", **(env or {})},
        ).stdout

    def store(self, directory, kind, data, oid, env=None):
        if (self.oid_of(kind, data) != oid or
                self.git(directory, "hash-object", "-t", kind, "-w", "--stdin",
                         data=data, env=env).decode().strip() != oid):
            raise self.NoAnswer("object id")

    def store_commits(self, directory, commits):
        """One Git writer per compare page; check both reconstructed and stored IDs."""
        with tempfile.TemporaryDirectory() as tmp:
            paths, expected = [], []
            for oid, data in commits:
                if self.oid_of("commit", data) != oid:
                    raise self.NoAnswer("commit id")
                path = Path(tmp) / oid
                path.write_bytes(data)
                paths.append(str(path))
                expected.append(oid)
            actual = self.git(directory, "hash-object", "-t", "commit", "-w", "--stdin-paths",
                              data="".join(path + "\n" for path in paths).encode()).decode().splitlines()
            if actual != expected:
                raise self.NoAnswer("commit ids")

    def missing(self, directory, oids, env=None):
        said = self.git(directory, "cat-file", "--batch-check=%(objectname)",
                        data="".join(o + "\n" for o in oids).encode(), env=env)
        return [line.split()[0].decode() for line in said.splitlines() if line.endswith(b" missing")]
