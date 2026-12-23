#!/usr/bin/env python3
"""Offline, object-ID-only Lean tree migration. Run with python3 -I.

No mutation without --apply. Checked-out refs require the entire selected kind
to be absent (sparse checkout); other refs and bare repositories need no index.
"""

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


KINDS = ("proofs", "statements", "reductions")
BUCKETS = tuple(f"{n:02x}" for n in range(256))


class MigrationError(Exception):
    pass


class Git:
    def __init__(self):
        self.lock_fd = None
        self.env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="",
                        GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0",
                        GIT_NO_REPLACE_OBJECTS="1")

    def run(self, *args, data=None, env=None, check=True):
        result = subprocess.run(
            ["git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
             "-c", "commit.gpgSign=false", *args], input=data,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env or self.env,
            pass_fds=() if self.lock_fd is None else (self.lock_fd,))
        if check and result.returncode:
            # Do not echo arbitrary hook/config/remote output into reports.
            raise MigrationError(f"git {args[0]} failed (exit {result.returncode}); "
                                 "check local objects, ref locks and Git identity; fetching is disabled")
        return result

    def out(self, *args, **kwargs):
        return self.run(*args, **kwargs).stdout

    def oid(self, ref):
        return self.out("rev-parse", "--verify", "--end-of-options",
                        ref + "^{commit}").decode().strip()

    def tree(self, oid, recursive=False):
        args = ("-r", "-t") if recursive else ()
        result = {}
        for row in self.out("ls-tree", "--full-tree", "-z", *args, oid).split(b"\0"):
            if not row:
                continue
            meta, raw_name = row.split(b"\t", 1)
            mode, kind, object_id = meta.decode("ascii").split()
            name = raw_name.decode("utf-8", "surrogateescape")
            if name in result:
                raise MigrationError(f"duplicate tree entry: {name!r}")
            result[name] = Entry(mode, kind, object_id)
        return result

    def mktree(self, entries):
        data = b"".join(
            f"{entry.mode} {entry.kind} {entry.oid}\t".encode("ascii")
            + name.encode("utf-8", "surrogateescape") + b"\0"
            for name, entry in entries.items())
        return self.out("mktree", "--missing", "-z", data=data).decode().strip()


@dataclass(frozen=True)
class Entry:
    mode: str
    kind: str
    oid: str


def storage_path(filename):
    stem = filename[:-5]
    if not stem:
        raise MigrationError("empty .lean filename stem")
    try:
        bucket = hashlib.sha256(stem.encode("utf-8")).hexdigest()[:2]
    except UnicodeEncodeError as error:
        raise MigrationError(f"non-UTF-8 Lean filename: {filename!r}") from error
    return f"{bucket}/{filename}"


class Snapshot:
    def __init__(self, git, treeish, kind):
        self.root = git.tree(treeish)
        directory = self.root.get(kind)
        if directory and directory.kind != "tree":
            raise MigrationError(f"{kind}/ is not a tree")
        self.entries = git.tree(directory.oid, True) if directory else {}
        self.logical = {}
        self.flat = {}
        self.sharded = {}
        self.errors = []
        targets = {}
        for path, entry in self.entries.items():
            filename = path.rsplit("/", 1)[-1]
            if not filename.endswith(".lean"):
                continue
            try:
                target = storage_path(filename)
            except MigrationError as error:
                self.errors.append(str(error))
                continue
            if entry.kind != "blob" or entry.mode not in ("100644", "100755"):
                self.errors.append(f"unsupported Lean entry: {kind}/{path!s} ({entry.mode})")
                continue
            if "/" in path and path != target:
                self.errors.append(f"wrong storage path: {kind}/{path}; expected {kind}/{target}")
            prior = self.logical.get(filename)
            if prior is not None and prior != entry:
                self.errors.append(f"collision: {filename!r} occurs with different blobs or modes")
            self.logical[filename] = entry
            collection = self.sharded if "/" in path else self.flat
            collection[filename] = entry
            if target in targets and targets[target] != filename:
                self.errors.append(f"collision: {targets[target]!r} and {filename!r} -> {target!r}")
            targets[target] = filename
            if "/" not in path:
                incumbent = self.entries.get(target)
                if incumbent is not None and incumbent != entry:
                    self.errors.append(f"target collision: {kind}/{target} has a different blob or mode")
                bucket = self.entries.get(target[:2])
                if bucket is not None and bucket.kind != "tree":
                    self.errors.append(f"bucket collision: {kind}/{target[:2]} is not a directory")
        self.dedupes = self.flat.keys() & self.sharded.keys()

    def validate(self):
        if self.errors:
            raise MigrationError("invalid layout:\n  " + "\n  ".join(sorted(set(self.errors))))


def compare(before, after, kind, complete=False):
    before.validate()
    after.validate()
    if before.logical and not after.logical:
        raise MigrationError(f"verification failed: empty {kind}/ listing while baseline contains Lean entries")
    errors = []
    for name in sorted(before.logical.keys() | after.logical.keys()):
        if before.logical.get(name) != after.logical.get(name):
            errors.append(f"logical name/blob/mode mismatch: {kind}/{name}")
    if complete and after.flat:
        errors.append(f"{len(after.flat)} flat .lean entries remain")
    # Check every non-Lean entry, including empty metadata directories, while
    # allowing the selected kind's root and canonical bucket tree IDs to change.
    def metadata(snapshot):
        return {p: e for p, e in snapshot.entries.items()
                if not p.endswith(".lean") and not (p in BUCKETS and e.kind == "tree")}
    if metadata(before) != metadata(after):
        errors.append(f"non-.lean metadata changed inside {kind}/")
    if {p: e for p, e in before.root.items() if p != kind} != {
            p: e for p, e in after.root.items() if p != kind}:
        errors.append(f"paths outside {kind}/ changed")
    if errors:
        raise MigrationError("verification failed:\n  " + "\n  ".join(errors))


def report(snapshot, kind, tip, batch, list_moves):
    print(f"Tree {tip}; kind={kind}; batch={batch}")
    print(f"Logical names: {len(snapshot.logical)}; flat: {len(snapshot.flat)}; "
          f"already sharded: {len(snapshot.sharded)}")
    print(f"Moves planned: {len(snapshot.flat) - len(snapshot.dedupes)}; "
          f"already moved duplicates to dedupe: {len(snapshot.dedupes)}")
    counts = {b: [0, 0, 0] for b in BUCKETS}
    for name in snapshot.logical:
        counts[storage_path(name)[:2]][0] += 1
    for name in snapshot.flat:
        counts[storage_path(name)[:2]][2 if name in snapshot.dedupes else 1] += 1
    totals = [c[0] for c in counts.values()]
    print(f"Buckets used: {sum(n > 0 for n in totals)}/256; min={min(totals)}; max={max(totals)}")
    print("Per bucket: hex=final/moves/dedupes (min/max include empty buckets)")
    for offset in range(0, 256, 8):
        print("  " + " ".join(f"{b}={'/'.join(map(str, counts[b]))}"
                               for b in BUCKETS[offset:offset + 8]))
    pending = {storage_path(n)[:2] for n in snapshot.flat}
    batches = sum(bool(pending.intersection(BUCKETS[n:n + batch]))
                  for n in range(0, 256, batch))
    print(f"Tree diff: {len(snapshot.flat)} deletions, "
          f"{len(snapshot.flat) - len(snapshot.dedupes)} additions; {batches} pending batches")
    if list_moves:
        for name in sorted(snapshot.flat):
            action = "DEDUPE" if name in snapshot.dedupes else "MOVE"
            print(f"{action} {kind}/{name!s} -> {kind}/{storage_path(name)} "
                  f"blob={snapshot.flat[name].oid}")


def migrated_tree(git, snapshot, kind, buckets):
    entries = dict(snapshot.entries)
    names = [n for n in snapshot.flat if storage_path(n)[:2] in buckets]
    for name in names:
        entries[storage_path(name)] = entries.pop(name)
    top = {p: e for p, e in entries.items() if "/" not in p}
    for bucket in sorted({storage_path(n)[:2] for n in names}):
        # Preserve immediate child trees as IDs, including their metadata.
        children = {p[3:]: e for p, e in entries.items()
                    if p.startswith(bucket + "/") and "/" not in p[3:]}
        top[bucket] = Entry("040000", "tree", git.mktree(children))
    root = dict(snapshot.root)
    root[kind] = Entry("040000", "tree", git.mktree(top))
    return git.mktree(root), names


def recorded_base(git, tip, kind):
    # Search ancestry, including across ordinary commits and merges. A later
    # trailer must never reset an interrupted migration's original baseline.
    marker = f"Shard-Migration: {kind} v1"
    commits = git.out("log", "--format=%H", "--fixed-strings", "--grep=" + marker,
                      tip, "--").decode().splitlines()
    recorded = set()
    for commit in commits:
        # Commit metadata only: never use cat-file on a blob.
        message = git.out("cat-file", "commit", commit).split(b"\n\n", 1)[1]
        lines = message.decode("utf-8", "replace").splitlines()
        if marker not in lines:
            continue
        bases = [line.removeprefix("Shard-Base: ") for line in lines
                 if line.startswith("Shard-Base: ")]
        if len(bases) != 1 or len(bases[0]) not in (40, 64) or any(
                c not in "0123456789abcdef" for c in bases[0]):
            raise MigrationError("invalid Shard-Base migration trailer")
        recorded.add(bases[0])
    if len(recorded) > 1:
        raise MigrationError("conflicting Shard-Base migration trailers")
    return next(iter(recorded), None)


def working_clean(git):
    if git.run("diff-files", "--quiet", "--ignore-submodules=none", check=False).returncode:
        raise MigrationError("dirty worktree; tracked files differ from the index")
    if git.out("ls-files", "--others", "--exclude-standard", "-z", "--", ":/"):
        raise MigrationError("dirty worktree; untracked files are present")


def index_clean(git, head):
    if git.run("diff-index", "--cached", "--quiet", "--no-renames", head,
               "--", check=False).returncode:
        raise MigrationError("dirty index; staged changes or conflicts are present")


def file_digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


class Worktree:
    """Coordinate a checked-out sparse index with the compare-and-swap ref.

    A small journal allows recovery if execution stops between ref publication
    and index replacement. The index lock also excludes concurrent index writers.
    """
    def __init__(self, git, ref, kind):
        self.git, self.ref, self.kind = git, ref, kind
        self.bare = git.out("rev-parse", "--is-bare-repository").strip() == b"true"
        self.head_ref = git.out("symbolic-ref", "-q", "HEAD", check=False).decode().strip()
        self.active = not self.bare and self.head_ref == ref
        self.root = None if self.bare else Path(git.out(
            "rev-parse", "--show-toplevel").decode().strip())
        self.location = self.root or Path(git.out(
            "rev-parse", "--absolute-git-dir").decode().strip())
        self.index = Path(git.out("rev-parse", "--git-path", "index").decode().strip()).resolve()
        self.lock = Path(str(self.index) + ".lock")
        self.journal = self.index.with_name("shard-proofs-journal.json")
        self.preparation = self.index.with_name("shard-proofs-prepare")
        self.owner = self.preparation / "lock"
        self.prepared = self.preparation / "index"
        self.check_branch_context()

    def check_branch_context(self):
        # Enumerate all worktrees: for-each-ref's worktreepath misses checkouts
        # whose HEAD spells a loose ref differently on case-insensitive disks.
        location = None
        for field in self.git.out("worktree", "list", "--porcelain", "-z").split(b"\0"):
            if field.startswith(b"worktree "):
                location = Path(os.fsdecode(field[9:])).resolve()
            elif field.startswith(b"branch "):
                branch = field[7:].decode()
                if branch.casefold() == self.ref.casefold():
                    if branch != self.ref:
                        raise MigrationError("case-variant target branch checkout; use the exact branch name")
                    if location != self.location.resolve():
                        raise MigrationError("target ref is checked out in another worktree")
        # Git config subsection (branch) names are case-sensitive. Refuse
        # tracking recorded under an alias before resolving the exact ref's upstream.
        config = self.git.run("config", "--null", "--name-only", "--get-regexp",
                              r"^branch\..*\.(remote|merge)$", check=False)
        if config.returncode not in (0, 1):
            raise MigrationError("cannot read branch tracking config")
        name = self.ref.removeprefix("refs/heads/")
        for key in config.stdout.decode().split("\0"):
            if not key:
                continue
            branch = key[len("branch."):].rsplit(".", 1)[0]
            if branch.casefold() == name.casefold() and branch != name:
                raise MigrationError("case-variant branch tracking config; use the exact branch name")

    def owns_lock(self):
        return self.lock.exists() and self.owner.exists() and self.lock.samefile(self.owner)

    def discard_preparation(self):
        # The hard link proves ownership even after a kill before journaling.
        # Never remove an unrelated Git writer's index.lock.
        if self.owns_lock():
            self.lock.unlink()
        if self.preparation.exists():
            shutil.rmtree(self.preparation)

    def guard(self, tip, moving=True):
        if self.git.oid(self.ref) != tip:
            raise MigrationError("diverged ref: tip changed during migration")
        if self.git.out("symbolic-ref", "-q", "HEAD", check=False).decode().strip() != self.head_ref:
            raise MigrationError("HEAD changed during migration")
        if self.git.out("symbolic-ref", "-q", self.ref, check=False).strip():
            raise MigrationError("--apply refuses symbolic target refs")
        self.check_branch_context()
        upstream = self.git.out("for-each-ref", "--format=%(upstream)", "--", self.ref).decode().strip()
        if upstream and self.git.run("merge-base", "--is-ancestor", upstream, tip,
                                     check=False).returncode:
            raise MigrationError("diverged or behind ref: local upstream is not an ancestor (no fetch attempted)")
        if not self.bare:
            working_clean(self.git)
            index_clean(self.git, self.git.oid("HEAD"))
        if self.active and moving and os.path.lexists(self.root / self.kind):
            raise MigrationError(f"checked-out ref requires {self.kind}/ entirely excluded by sparse checkout; "
                                 "use a bare repo or an unchecked-out --ref instead")

    def recover(self):
        if not self.journal.exists():
            if self.preparation.exists():
                self.discard_preparation()
                print("Recovered interrupted index preparation.")
            return
        state = json.loads(self.journal.read_text())
        keys = {"ref", "kind", "old", "new", "old_index", "new_index"}
        if not isinstance(state, dict) or state.keys() != keys or not all(
                isinstance(value, str) for value in state.values()):
            raise MigrationError("invalid migration index journal; recovery stopped")
        if not self.active or state["ref"] != self.ref or state["kind"] != self.kind:
            raise MigrationError("pending index recovery belongs to a different ref/kind")
        if self.git.out("symbolic-ref", "-q", self.ref, check=False).strip():
            raise MigrationError("target ref became symbolic; recovery stopped")
        if os.path.lexists(self.root / self.kind):
            raise MigrationError("cannot recover while selected kind exists in worktree")
        tip, current = self.git.oid(self.ref), file_digest(self.index)
        if not ((tip == state["old"] and current == state["old_index"]) or
                (tip == state["new"] and current in (state["old_index"], state["new_index"]))):
            raise MigrationError("dirty or diverged ref/index during recovery; no state overwritten")
        working_clean(self.git)
        # Older versions prepared directly in index.lock; retain recovery for
        # their complete journals, but do not guess ownership of stale locks.
        prepared = self.prepared if self.preparation.exists() else self.lock
        if self.preparation.exists() and self.lock.exists() and not self.owns_lock():
            raise MigrationError("index lock changed; recovery stopped")
        if tip == state["new"] and current == state["old_index"]:
            if file_digest(prepared) != state["new_index"]:
                raise MigrationError("prepared index missing or changed; recovery stopped")
            os.replace(prepared, self.index)
        if self.preparation.exists():
            self.discard_preparation()
        elif self.lock.exists():
            if file_digest(self.lock) != state["new_index"]:
                raise MigrationError("index lock changed; recovery stopped")
            self.lock.unlink()
        self.journal.unlink()
        print("Recovered interrupted ref/index publication.")

    def publish(self, old, new, snapshot, names):
        self.guard(old)
        if not self.active:
            self.git.out("update-ref", "--no-deref", self.ref, new, old)
            return
        # Publish an owned hard-link lock before copying. Git may replace the
        # alternate index during preparation without losing lock ownership.
        try:
            self.preparation.mkdir()
            self.owner.touch(exist_ok=False)
            os.link(self.owner, self.lock)
            with self.prepared.open("xb") as stream:
                stream.write(self.index.read_bytes())
            env = dict(self.git.env, GIT_INDEX_FILE=str(self.prepared))
            rows = []
            targets = []
            for name in names:
                entry = snapshot.flat[name]
                target = f"{self.kind}/{storage_path(name)}".encode("utf-8")
                rows.append(f"0 {'0' * len(entry.oid)}\t{self.kind}/{name}".encode("utf-8") + b"\0")
                rows.append(f"{entry.mode} {entry.oid}\t".encode() + target + b"\0")
                targets.append(target + b"\0")
            self.git.out("update-index", "-z", "--index-info", data=b"".join(rows), env=env)
            self.git.out("update-index", "--skip-worktree", "-z", "--stdin",
                         data=b"".join(targets), env=env)
            if self.git.run("diff-index", "--cached", "--quiet", "--no-renames", new,
                            "--", env=env, check=False).returncode:
                raise MigrationError("prepared index does not match the migration tree")
            self.guard(old)
            state = dict(ref=self.ref, kind=self.kind, old=old, new=new,
                         old_index=file_digest(self.index), new_index=file_digest(self.prepared))
            with self.prepared.open("rb") as stream:
                os.fsync(stream.fileno())
            pending_journal = self.preparation / "journal.json"
            with pending_journal.open("x") as stream:
                json.dump(state, stream)
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(pending_journal, self.journal)
            try:
                self.git.out("update-ref", "--no-deref", self.ref, new, old)
            except MigrationError:
                if self.git.oid(self.ref) != new:
                    self.journal.unlink()
                raise
            os.replace(self.prepared, self.index)
            self.lock.unlink()
            self.journal.unlink()
        finally:
            if not self.journal.exists():
                self.discard_preparation()


def batch_size(value):
    number = int(value)
    if not 1 <= number <= 256:
        raise argparse.ArgumentTypeError("batch must be between 1 and 256 hex folders")
    return number


@contextmanager
def apply_lock(git):
    # Keep the lock in in-flight Git children too: a killed parent must not allow
    # recovery while its update-index/update-ref subprocess is still running.
    try:
        import fcntl
    except ImportError as error:
        raise MigrationError("--apply requires POSIX advisory locks (macOS/Linux)") from error
    path = Path(git.out("rev-parse", "--git-path", "shard-proofs.lock").decode().strip())
    with path.open("a+b") as stream:
        try:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise MigrationError("another migration is running in this worktree") from error
        git.lock_fd = stream.fileno()
        try:
            yield
        finally:
            git.lock_fd = None
            fcntl.flock(stream, fcntl.LOCK_UN)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--apply", action="store_true", help="create local migration commits (default: off)")
    mode.add_argument("--dry-run", action="store_true", help="explicit read-only plan (the default)")
    parser.add_argument("--kind", choices=KINDS, default="proofs")
    parser.add_argument("--ref", help="tree-ish to inspect, or existing local branch to apply (default: HEAD)")
    parser.add_argument("--batch", type=batch_size, default=16, metavar="N")
    parser.add_argument("--verify", action="store_true", help="verify final storage and pre-move blob/mode identity")
    parser.add_argument("--base", help="pre-move commit for verification; default: migration's Shard-Base trailer")
    parser.add_argument("--list-moves", action="store_true", help="include every planned path and blob ID in the diff")
    args = parser.parse_args(argv)
    git = Git()
    if args.apply:
        with apply_lock(git):
            return execute(args, git)
    return execute(args, git)


def execute(args, git):
    ref = args.ref or "HEAD"
    if args.apply:
        if ref.casefold() == "head" and ref != "HEAD":
            raise MigrationError("--apply requires exact HEAD spelling")
        if os.environ.get("GIT_INDEX_FILE"):
            raise MigrationError("--apply refuses a GIT_INDEX_FILE override; use the worktree's own index")
        if ref == "HEAD":
            ref = git.out("symbolic-ref", "-q", "HEAD", check=False).decode().strip()
            if not ref:
                raise MigrationError("--apply requires a branch; detached HEAD is read-only")
        elif not ref.startswith("refs/"):
            ref = "refs/heads/" + ref
        if not ref.startswith("refs/heads/"):
            raise MigrationError("--apply only updates existing local branches under refs/heads/")
        if git.out("for-each-ref", "--format=%(refname)", "--", ref).decode().splitlines() != [ref]:
            raise MigrationError("--apply requires an exact, unambiguous existing local branch name")
        if git.out("symbolic-ref", "-q", ref, check=False).strip():
            raise MigrationError("--apply refuses symbolic target refs")
        worktree = Worktree(git, ref, args.kind)
        worktree.recover()
    tip = git.oid(ref)
    snapshot = Snapshot(git, tip, args.kind)
    snapshot.validate()
    report(snapshot, args.kind, tip, args.batch, args.list_moves)
    if not args.apply and not args.verify:
        print("DRY RUN: no objects, refs, index or worktree files changed.")
        return 0
    saved_base = recorded_base(git, tip, args.kind)
    base = git.oid(args.base) if args.base else saved_base
    if saved_base and args.base and saved_base != base:
        raise MigrationError("--base differs from the migration's recorded Shard-Base")
    if base is None:
        if not args.apply or (args.verify and snapshot.logical and not snapshot.flat):
            raise MigrationError("--verify requires a Shard-Base trailer or explicit --base pre-move-commit")
        base = tip
    if git.run("merge-base", "--is-ancestor", base, tip, check=False).returncode:
        raise MigrationError("diverged ref: pre-move baseline is not an ancestor")
    baseline = Snapshot(git, base, args.kind)
    compare(baseline, snapshot, args.kind)
    if args.apply:
        worktree.guard(tip, moving=bool(snapshot.flat))
        commits = 0
        for offset in range(0, 256, args.batch):
            buckets = BUCKETS[offset:offset + args.batch]
            if not any(storage_path(n)[:2] in buckets for n in snapshot.flat):
                continue
            worktree.guard(tip)
            tree, names = migrated_tree(git, snapshot, args.kind, buckets)
            candidate = Snapshot(git, tree, args.kind)
            compare(baseline, candidate, args.kind)
            label = f"{buckets[0]}-{buckets[-1]}"
            message = (f"[infra] shard {args.kind} buckets {label}\n\n"
                       f"Shard-Migration: {args.kind} v1\nShard-Base: {base}\n"
                       f"Shard-Buckets: {' '.join(buckets)}\n")
            new = git.out("commit-tree", tree, "-p", tip, data=message.encode()).decode().strip()
            worktree.publish(tip, new, snapshot, names)
            tip, snapshot = new, candidate
            commits += 1
            print(f"Committed {label}: {len(names)} flat entries removed; {tip}", flush=True)
        print(f"Applied {commits} batch commits." if commits else "No-op: tree is already fully moved.")
        # Always attest actual ref, rather than trusting the candidate in memory.
        if git.oid(ref) != tip:
            raise MigrationError("diverged ref after publication")
        snapshot = Snapshot(git, tip, args.kind)
        compare(baseline, snapshot, args.kind, complete=True)
    if args.verify:
        compare(baseline, snapshot, args.kind, complete=True)
        print(f"VERIFIED: {len(snapshot.logical)} logical names at unique storage paths; "
              f"blob IDs and modes equal baseline {base}; other paths unchanged.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (MigrationError, OSError, ValueError, KeyError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        sys.exit(1)
    except KeyboardInterrupt:
        print("Interrupted; completed batches are retained. Re-run --apply to resume.", file=sys.stderr)
        sys.exit(130)
