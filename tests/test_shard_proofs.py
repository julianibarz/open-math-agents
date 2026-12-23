#!/usr/bin/env python3
"""Offline integration tests; all refs/commits live in disposable repositories."""

from contextlib import contextmanager, redirect_stdout
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "shard_proofs.py"
sys.dont_write_bytecode = True
SPEC = importlib.util.spec_from_file_location("shard_proofs", SCRIPT)
shard = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = shard
SPEC.loader.exec_module(shard)


def target(name, kind="proofs"):
    return f"{kind}/{hashlib.sha256(name[:-5].encode()).hexdigest()[:2]}/{name}"


class Repo:
    def __init__(self, path, bare=True):
        self.path = path
        self.bare = bare
        self.env = dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                        GIT_AUTHOR_NAME="Offline Test", GIT_AUTHOR_EMAIL="test@example.invalid",
                        GIT_COMMITTER_NAME="Offline Test", GIT_COMMITTER_EMAIL="test@example.invalid",
                        GIT_AUTHOR_DATE="2026-12-23T00:00:00Z", GIT_COMMITTER_DATE="2026-12-23T00:00:00Z",
                        GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="", GIT_TERMINAL_PROMPT="0")
        # Do not inherit an embedding runner's Git repository/index overrides.
        for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR"):
            self.env.pop(key, None)
        self.git("init", "--quiet", "--initial-branch=main", *(["--bare"] if bare else []))
        self.git("config", "core.hooksPath", os.devnull)

    def git(self, *args, data=None):
        result = subprocess.run(["git", *args], cwd=self.path, env=self.env, input=data,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            raise AssertionError(f"git {args}: {result.stderr.decode()}")
        return result.stdout

    def blob(self, content):
        return self.git("hash-object", "-w", "--stdin", data=content).decode().strip()

    def tree(self, entries):
        nodes = {}
        for path, entry in entries.items():
            first, sep, rest = path.partition("/")
            if sep:
                nodes.setdefault(first, {})[rest] = entry
            else:
                nodes[first] = entry
        rows = []
        for name, entry in nodes.items():
            if isinstance(entry, dict):
                entry = ("040000", self.tree(entry))
            mode, oid = entry
            kind = "tree" if mode == "040000" else "blob"
            rows.append(f"{mode} {kind} {oid}\t{name}".encode() + b"\0")
        return self.git("mktree", "--missing", "-z", data=b"".join(rows)).decode().strip()

    def commit(self, entries, ref="refs/heads/main", parent=None, message="fixture\n"):
        oid = self.git("commit-tree", self.tree(entries), *(["-p", parent] if parent else []),
                       data=message.encode()).decode().strip()
        self.git("update-ref", ref, oid)
        return oid

    def tip(self, ref="HEAD"):
        return self.git("rev-parse", ref).decode().strip()

    def entries(self, ref="HEAD"):
        result = {}
        for row in self.git("ls-tree", "--full-tree", "-r", "-z", ref).split(b"\0"):
            if row:
                meta, path = row.split(b"\t", 1)
                mode, _, oid = meta.decode().split()
                result[path.decode()] = (mode, oid)
        return result

    def run(self, *args, cwd=None):
        return subprocess.run([sys.executable, "-I", str(SCRIPT), *args], cwd=cwd or self.path,
                              env=self.env, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def sparse(self):
        self.git("config", "core.sparseCheckout", "true")
        info = self.path / ".git" / "info"
        info.mkdir(exist_ok=True)
        (info / "sparse-checkout").write_text("/*\n!/proofs/\n!/statements/\n!/reductions/\n")
        self.git("read-tree", "-mu", "HEAD")

    @contextmanager
    def in_process(self):
        cwd = Path.cwd()
        try:
            os.chdir(self.path)
            with patch.dict(os.environ, self.env, clear=True), redirect_stdout(io.StringIO()):
                yield
        finally:
            os.chdir(cwd)


class ShardTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="test-shard-proofs-")
        self.path = Path(self.temp.name)
        self.repo = Repo(self.path)
        self.entries = {
            "proofs/mo-1.lean": ("100644", "1" * 40),
            "proofs/Erdos503.erdos_503.variants.R2.lean": ("100755", "2" * 40),
            "proofs/mo-2.R12.H3.R4.H5.lean": ("100644", "3" * 40),
            "proofs/README.md": ("100644", "4" * 40),
            "proofs/metadata/note.txt": ("100644", "5" * 40),
            "statements/mo-1.lean": ("100644", "6" * 40),
            "reductions/mo-1.R1.H2.lean": ("100644", "7" * 40),
            "keep.txt": ("100644", "8" * 40),
        }
        self.base = self.repo.commit(self.entries)

    def tearDown(self):
        self.temp.cleanup()

    def ok(self, *args):
        result = self.repo.run(*args)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def fails(self, *args, contains):
        tip = self.repo.tip()
        result = self.repo.run(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn(contains, result.stderr)
        self.assertEqual(self.repo.tip(), tip)
        return result.stderr

    def current_sparse(self):
        folder = self.path / "working"
        folder.mkdir()
        self.repo = Repo(folder, bare=False)
        self.entries["keep.txt"] = ("100644", self.repo.blob(b"keep\n"))
        self.base = self.repo.commit(self.entries)
        self.repo.sparse()

    def test_dry_run_reports_without_writes(self):
        before = {str(p.relative_to(self.path)): p.read_bytes()
                  for p in self.path.rglob("*") if p.is_file()}
        output = self.ok("--list-moves")
        self.assertIn("Moves planned: 3", output)
        self.assertIn("min=0; max=1", output)
        self.assertIn("Tree diff: 3 deletions, 3 additions", output)
        self.assertIn("DRY RUN", output)
        for name in ("mo-1.lean", "Erdos503.erdos_503.variants.R2.lean", "mo-2.R12.H3.R4.H5.lean"):
            self.assertIn(f"-> {target(name)}", output)
        after = {str(p.relative_to(self.path)): p.read_bytes()
                 for p in self.path.rglob("*") if p.is_file()}
        self.assertEqual(before, after)

    def test_apply_verify_idempotent_and_metadata(self):
        self.ok("--apply", "--verify", "--batch", "16")
        after = self.repo.entries()
        expected = {target(p[7:]) if p.startswith("proofs/") and p.endswith(".lean") else p: e
                    for p, e in self.entries.items()}
        self.assertEqual(after, expected)
        tip = self.repo.tip()
        self.assertIn("No-op", self.ok("--apply", "--verify"))
        self.assertEqual(self.repo.tip(), tip)
        self.assertIn("VERIFIED: 3", self.ok("--verify"))
        commits = self.repo.git("rev-list", "--reverse", f"{self.base}..HEAD").decode().splitlines()
        labels = []
        parent = self.base
        for commit in commits:
            message = self.repo.git("cat-file", "commit", commit).decode()
            self.assertIn(f"parent {parent}\n", message)
            self.assertIn(f"Shard-Base: {self.base}", message)
            labels.append(message.split("buckets ")[1].splitlines()[0])
            parent = commit
        self.assertEqual(labels, sorted(labels))
        self.assertEqual(len(commits), 3)

    def test_missing_blobs_partial_repo_no_fetch(self):
        self.repo.git("config", "extensions.partialClone", "origin")
        self.repo.git("config", "remote.origin.promisor", "true")
        self.repo.git("config", "remote.origin.partialclonefilter", "blob:none")
        self.repo.git("config", "remote.origin.url", "/nonexistent/offline-promisor")
        self.ok("--apply", "--verify")
        # Every source blob is deliberately nonexistent; only trees and commits were written.
        for _, oid in self.entries.values():
            self.assertFalse((self.path / "objects" / oid[:2] / oid[2:]).exists())

    def test_only_offline_plumbing_and_no_blob_reads(self):
        original = shard.Git.run
        seen = set()
        allowed = {"rev-parse", "symbolic-ref", "ls-tree", "mktree", "commit-tree",
                   "update-ref", "cat-file", "for-each-ref", "merge-base",
                   "diff-files", "diff-index", "ls-files", "update-index", "log",
                   "worktree", "config"}

        def audit(git, *args, **kwargs):
            self.assertIn(args[0], allowed)
            self.assertEqual(git.env["GIT_ALLOW_PROTOCOL"], "")
            self.assertEqual(git.env["GIT_NO_LAZY_FETCH"], "1")
            if args[0] == "cat-file":
                self.assertEqual(args[1], "commit")
            if args[0] == "mktree":
                self.assertIn("--missing", args)
            if args[0] == "ls-tree":
                self.assertIn("--full-tree", args)
            if args[0] == "worktree":
                self.assertEqual(args[1:], ("list", "--porcelain", "-z"))
            if args[0] == "config":
                self.assertEqual(args[1:4], ("--null", "--name-only", "--get-regexp"))
            seen.add(args[0])
            return original(git, *args, **kwargs)

        self.current_sparse()
        with self.repo.in_process(), patch.object(shard.Git, "run", audit):
            shard.main(["--apply", "--verify"])
        self.assertTrue({"mktree", "commit-tree", "update-ref", "update-index"} <= seen)

    def test_differing_blobs_collision(self):
        self.entries[target("mo-1.lean")] = ("100644", "9" * 40)
        self.repo.commit(self.entries)
        self.fails(contains="collision")
        self.fails("--apply", contains="collision")

    def test_same_blob_duplicate_deduped(self):
        self.entries[target("mo-1.lean")] = self.entries["proofs/mo-1.lean"]
        self.repo.commit(self.entries)
        self.assertIn("duplicates to dedupe: 1", self.ok())
        self.ok("--apply", "--verify")
        self.assertNotIn("proofs/mo-1.lean", self.repo.entries())
        self.assertEqual(self.repo.entries()[target("mo-1.lean")], self.entries["proofs/mo-1.lean"])

    def test_same_blob_differing_mode_rejected(self):
        self.entries[target("mo-1.lean")] = ("100755", "1" * 40)
        self.repo.commit(self.entries)
        self.fails("--apply", contains="different blobs or modes")

    def test_wrong_shard_and_nested_lean_rejected(self):
        for path in ("proofs/ff/mo-1.lean", "proofs/metadata/deep/mo-1.lean"):
            with self.subTest(path=path):
                self.repo.commit(dict(self.entries, **{path: ("100644", "1" * 40)}))
                self.fails(contains="wrong storage path")

    def test_bucket_file_and_target_directory_collisions(self):
        bucket = target("mo-1.lean").split("/")[1]
        for path in (f"proofs/{bucket}", target("mo-1.lean") + "/note.txt"):
            with self.subTest(path=path):
                self.repo.commit(dict(self.entries, **{path: ("100644", "9" * 40)}))
                self.fails(contains="collision")

    def test_two_names_mapping_to_one_target_guard(self):
        with self.repo.in_process(), patch.object(shard, "storage_path", return_value="00/same.lean"):
            snapshot = shard.Snapshot(shard.Git(), self.base, "proofs")
            with self.assertRaisesRegex(shard.MigrationError, "collision"):
                snapshot.validate()

    def test_two_names_in_one_bucket_are_not_a_collision(self):
        names = {}
        for n in range(1000):
            name = f"case{n}.lean"
            bucket = target(name).split("/")[1]
            if bucket in names:
                first, second = names[bucket], name
                break
            names[bucket] = name
        self.repo.commit({f"proofs/{first}": ("100644", "1" * 40),
                          f"proofs/{second}": ("100644", "2" * 40)})
        self.ok("--apply", "--verify", "--batch", "1")
        self.assertEqual(len(self.repo.entries()), 2)

    def test_resume_after_first_batch(self):
        self.interrupt_after_first_batch()
        self.assertIn("VERIFIED: 3", self.ok("--apply", "--batch", "1", "--verify"))
        self.assertEqual(self.repo.git("rev-list", "--count", f"{self.base}..HEAD").strip(), b"3")

    def interrupt_after_first_batch(self):
        original = shard.Git.out
        calls = 0

        def interrupt(git, *args, **kwargs):
            nonlocal calls
            if args[0] == "commit-tree":
                calls += 1
                if calls == 2:
                    raise KeyboardInterrupt()
            return original(git, *args, **kwargs)

        with self.repo.in_process(), patch.object(shard.Git, "out", interrupt):
            with self.assertRaises(KeyboardInterrupt):
                shard.main(["--apply", "--batch", "1"])
        interrupted_tip = self.repo.tip()
        self.assertNotEqual(interrupted_tip, self.base)
        self.assertEqual(len([p for p in self.repo.entries() if p.startswith("proofs/")
                              and p.count("/") == 1 and p.endswith(".lean")]), 2)

    def test_resume_and_verify_keep_baseline_across_ordinary_commits(self):
        self.interrupt_after_first_batch()
        self.repo.commit(self.repo.entries(), parent=self.repo.tip(), message="ordinary intervening commit\n")
        output = self.ok("--apply", "--verify")
        self.assertIn(f"equal baseline {self.base}", output)
        self.repo.commit(self.repo.entries(), parent=self.repo.tip(), message="ordinary final commit\n")
        self.assertIn(f"equal baseline {self.base}", self.ok("--verify"))

    def test_partial_resume_rejects_dropped_or_changed_proof_and_reset_baseline(self):
        self.interrupt_after_first_batch()
        partial = self.repo.tip()
        entries = self.repo.entries()
        migrated = next(p for p in entries if p.startswith("proofs/")
                        and p.count("/") == 2 and p.endswith(".lean"))
        for change in ("drop", "change"):
            with self.subTest(change=change):
                corrupt = dict(entries)
                if change == "drop":
                    del corrupt[migrated]
                else:
                    corrupt[migrated] = ("100644", "9" * 40)
                intervening = self.repo.commit(corrupt, parent=partial)
                self.fails("--apply", "--verify", contains="logical name/blob/mode mismatch")
                self.fails("--verify", contains="logical name/blob/mode mismatch")
                self.fails("--apply", "--base", intervening, contains="differs from")
        self.repo.commit(entries, parent=partial,
                         message=f"Shard-Migration: proofs v1\nShard-Base: {partial}\n")
        self.fails("--apply", contains="conflicting Shard-Base")

    def test_baseline_found_on_second_merge_parent(self):
        self.interrupt_after_first_batch()
        partial = self.repo.tip()
        unrelated = self.repo.commit(self.entries, ref="refs/heads/other", parent=self.base)
        tree = self.repo.git("rev-parse", partial + "^{tree}").decode().strip()
        merge = self.repo.git("commit-tree", tree, "-p", unrelated, "-p", partial,
                              data=b"merge interrupted migration\n").decode().strip()
        self.repo.git("update-ref", "refs/heads/main", merge)
        self.assertIn(f"equal baseline {self.base}", self.ok("--apply", "--verify"))

    def test_verify_detects_missing_changed_extra_names_and_metadata(self):
        self.ok("--apply")
        valid = self.repo.entries()
        mutations = []
        changed = dict(valid)
        changed[target("mo-1.lean")] = ("100644", "9" * 40)
        mutations.append(changed)
        missing = dict(valid)
        del missing[target("mo-1.lean")]
        mutations.append(missing)
        extra = dict(valid)
        extra[target("extra.lean")] = ("100644", "9" * 40)
        mutations.append(extra)
        metadata = dict(valid)
        metadata["proofs/README.md"] = ("100644", "9" * 40)
        mutations.append(metadata)
        for entries in mutations:
            with self.subTest(entries=entries):
                self.repo.commit(entries, parent=self.base)
                self.fails("--verify", "--base", self.base, contains="verification failed")

    def test_verify_requires_baseline_and_complete_layout(self):
        self.fails("--verify", contains="requires a Shard-Base")
        self.fails("--verify", "--base", self.base, contains="flat .lean entries remain")

    def test_subdirectory_dry_run_and_verify_match_root(self):
        self.current_sparse()
        subdir = self.repo.path / "nested" / "directory"
        subdir.mkdir(parents=True)

        def identical(*args):
            root = self.repo.run(*args)
            nested = self.repo.run(*args, cwd=subdir)
            self.assertEqual((root.returncode, root.stdout, root.stderr),
                             (nested.returncode, nested.stdout, nested.stderr))
            return nested

        result = identical("--dry-run")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Moves planned: 3", result.stdout)
        result = identical("--verify", "--base", self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("3 flat .lean entries remain", result.stderr)
        self.ok("--apply")
        result = identical("--verify")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("VERIFIED: 3", result.stdout)
        migrated, entries = self.repo.tip(), self.repo.entries()
        for drop_all in (False, True):
            with self.subTest(drop_all=drop_all):
                corrupt = {p: e for p, e in entries.items() if not (
                    p == target("mo-1.lean") or
                    (drop_all and p.startswith("proofs/") and p.endswith(".lean")))}
                self.repo.commit(corrupt, parent=migrated)
                result = identical("--verify")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("empty proofs/ listing" if drop_all else
                              "logical name/blob/mode mismatch", result.stderr)

    def test_kinds_are_independent(self):
        for kind in ("statements", "reductions"):
            with self.subTest(kind=kind):
                self.repo.commit(self.entries)
                self.ok("--apply", "--kind", kind, "--verify")
                expected = {target(p[len(kind) + 1:], kind) if p.startswith(kind + "/")
                            and p.endswith(".lean") else p: e for p, e in self.entries.items()}
                self.assertEqual(self.repo.entries(), expected)

    def test_sparse_current_branch_stays_clean(self):
        self.current_sparse()
        self.ok("--apply", "--verify", "--batch", "1")
        self.assertFalse((self.repo.path / "proofs").exists())
        self.assertEqual(self.repo.git("status", "--porcelain"), b"")
        self.assertEqual((self.repo.path / "keep.txt").read_bytes(), b"keep\n")
        self.assertIn("No-op", self.ok("--apply"))

    def test_sparse_index_publication_interruption_recovers(self):
        self.current_sparse()
        original = shard.os.replace

        def interrupt(src, dst):
            if Path(dst).name == "index":
                raise KeyboardInterrupt()
            return original(src, dst)

        with self.repo.in_process(), patch.object(shard.os, "replace", interrupt):
            with self.assertRaises(KeyboardInterrupt):
                shard.main(["--apply", "--batch", "1"])
        self.assertTrue((self.repo.path / ".git/shard-proofs-journal.json").exists())
        self.assertIn("Recovered interrupted", self.ok("--apply", "--verify"))
        self.assertEqual(self.repo.git("status", "--porcelain"), b"")

    def test_interruption_before_ref_publication_recovers(self):
        self.current_sparse()
        original = shard.Git.out

        def interrupt(git, *args, **kwargs):
            if args[:2] == ("update-ref", "--no-deref"):
                raise KeyboardInterrupt()
            return original(git, *args, **kwargs)

        with self.repo.in_process(), patch.object(shard.Git, "out", interrupt):
            with self.assertRaises(KeyboardInterrupt):
                shard.main(["--apply", "--batch", "1"])
        self.assertEqual(self.repo.tip(), self.base)
        self.assertIn("Recovered interrupted", self.ok("--apply", "--verify"))
        self.assertEqual(self.repo.git("status", "--porcelain"), b"")

    def test_recovery_refuses_changed_index(self):
        self.current_sparse()
        original = shard.os.replace

        def interrupt(src, dst):
            if Path(dst).name == "index":
                raise KeyboardInterrupt()
            return original(src, dst)

        with self.repo.in_process(), patch.object(shard.os, "replace", interrupt):
            with self.assertRaises(KeyboardInterrupt):
                shard.main(["--apply", "--batch", "1"])
        index = self.repo.path / ".git/index"
        index.write_bytes(index.read_bytes() + b"external edit")
        changed = index.read_bytes()
        self.fails("--apply", contains="dirty or diverged")
        self.assertEqual(index.read_bytes(), changed)

    def test_sparse_publication_interruptions_at_every_step(self):
        self.current_sparse()
        index = self.repo.path / ".git/index"
        original_index = index.read_bytes()
        visited = set()

        def trace(frame, event, arg):
            if event == "line" and frame.f_code is shard.Worktree.publish.__code__:
                visited.add(frame.f_lineno)
            return trace

        with self.repo.in_process():
            previous_trace = sys.gettrace()
            try:
                sys.settrace(trace)
                shard.main(["--apply", "--batch", "256"])
            finally:
                sys.settrace(previous_trace)

        # A fresh process stops before each executed publication line. Hard
        # exits bypass finally; partial writes also exercise interruption *in*
        # index copying and JSON serialization, not just between operations.
        probe = r'''
import contextlib, os, runpy, sys
from pathlib import Path
module = runpy.run_path(sys.argv[1])
point, mode = sys.argv[2:]
def stop():
    if mode == "kill":
        os._exit(130)
    raise KeyboardInterrupt()
original_open = Path.open
@contextlib.contextmanager
def interrupted_open(path, *args, **kwargs):
    with original_open(path, *args, **kwargs) as stream:
        selected = (path.parent.name == "shard-proofs-prepare" and
                    ((point == "copy" and path.name == "index" and args == ("xb",)) or
                     (point == "journal" and path.name == "journal.json")))
        if selected:
            class PartialWriter:
                def write(self, data):
                    stream.write(data[:max(1, len(data) // 2)])
                    stream.flush()
                    stop()
            yield PartialWriter()
        else:
            yield stream
def trace(frame, event, arg):
    if (event == "line" and frame.f_code is module["Worktree"].publish.__code__
            and str(frame.f_lineno) == point):
        stop()
    return trace
Path.open = interrupted_open
sys.settrace(trace)
try:
    module["main"](["--apply", "--batch", "256"])
except KeyboardInterrupt:
    sys.exit(130)
sys.exit("interruption point was not reached")
'''
        for mode in ("interrupt", "kill"):
            for point in [*sorted(visited), "copy", "journal"]:
                with self.subTest(mode=mode, point=point):
                    self.repo.git("update-ref", "refs/heads/main", self.base)
                    index.write_bytes(original_index)
                    result = subprocess.run([sys.executable, "-I", "-c", probe, str(SCRIPT), str(point), mode],
                                            cwd=self.repo.path, env=self.repo.env,
                                            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    self.assertEqual(result.returncode, 130, result.stdout + result.stderr)
                    self.assertIn(f"equal baseline {self.base}", self.ok("--apply", "--verify", "--batch", "256"))
                    self.assertEqual(self.repo.git("status", "--porcelain"), b"")
                    for name in ("index.lock", "shard-proofs-journal.json", "shard-proofs-prepare"):
                        self.assertFalse((self.repo.path / ".git" / name).exists(), name)

    def test_unowned_index_lock_is_preserved(self):
        self.current_sparse()
        lock = self.repo.path / ".git/index.lock"
        lock.write_bytes(b"another Git writer")
        self.fails("--apply", contains="File exists")
        self.assertEqual(lock.read_bytes(), b"another Git writer")
        self.assertFalse((self.repo.path / ".git/shard-proofs-prepare").exists())

    def test_legacy_publication_journal_recovers(self):
        self.current_sparse()
        index = self.repo.path / ".git/index"
        original_index = index.read_bytes()
        self.ok("--apply", "--batch", "256")
        new = self.repo.tip()
        prepared_index = index.read_bytes()
        index.write_bytes(original_index)
        (self.repo.path / ".git/index.lock").write_bytes(prepared_index)
        state = dict(ref="refs/heads/main", kind="proofs", old=self.base, new=new,
                     old_index=hashlib.sha256(original_index).hexdigest(),
                     new_index=hashlib.sha256(prepared_index).hexdigest())
        (self.repo.path / ".git/shard-proofs-journal.json").write_text(json.dumps(state))
        self.assertIn("Recovered interrupted", self.ok("--apply", "--verify"))
        self.assertEqual(self.repo.git("status", "--porcelain"), b"")

    def test_dirty_worktree_index_and_untracked_refused(self):
        self.current_sparse()
        keep = self.repo.path / "keep.txt"
        keep.write_bytes(b"edited\n")
        self.fails("--apply", contains="dirty worktree")
        self.repo.git("update-index", "keep.txt")
        self.fails("--apply", contains="dirty index")
        self.repo.git("read-tree", "--reset", "-u", "HEAD")
        (self.repo.path / "untracked.txt").write_text("untracked")
        self.fails("--apply", contains="untracked")

    def test_untracked_files_outside_current_directory_refused(self):
        self.current_sparse()
        subdir = self.repo.path / "subdir"
        subdir.mkdir()
        (self.repo.path / "untracked.txt").write_text("untracked")
        with self.repo.in_process():
            os.chdir(subdir)
            with self.assertRaisesRegex(shard.MigrationError, "untracked"):
                shard.main(["--apply"])
        self.assertEqual(self.repo.tip(), self.base)

    def test_apply_requires_exact_direct_branch_before_objects_or_recovery(self):
        self.current_sparse()
        self.repo.git("branch", "-M", "Main")
        self.repo.git("symbolic-ref", "refs/heads/alias", "refs/heads/Main")
        self.repo.git("update-ref", "refs/heads/head", self.base)
        original = shard.Git.out
        for ref in ("head", "Head", "main", "MAIN", "refs/heads/main", "refs/heads/MAIN",
                    "Main~1", "Main@{0}", "M*", "alias"):
            with self.subTest(ref=ref):
                with self.repo.in_process(), patch.object(shard.Worktree, "recover") as recover:
                    def no_objects(git, *args, **kwargs):
                        self.assertNotIn(args[0], ("mktree", "commit-tree", "update-ref"))
                        return original(git, *args, **kwargs)
                    with patch.object(shard.Git, "out", no_objects):
                        with self.assertRaisesRegex(shard.MigrationError, "exact|symbolic"):
                            shard.main(["--apply", "--ref", ref])
                    recover.assert_not_called()
                self.assertEqual(self.repo.tip(), self.base)
        self.ok("--apply", "--ref", "refs/heads/Main", "--verify")
        self.assertEqual(self.repo.git("status", "--porcelain"), b"")

    def test_case_variant_current_checkout_refused_before_recovery(self):
        self.current_sparse()
        self.repo.git("branch", "-M", "Main")
        self.repo.git("symbolic-ref", "HEAD", "refs/heads/main")
        index = (self.repo.path / ".git/index").read_bytes()
        # symbolic-ref reproduces the HEAD spelling accepted by checkout on
        # case-insensitive disks, so this also exercises the guard on Linux.
        for materialized in (False, True):
            with self.subTest(materialized=materialized):
                if materialized:
                    (self.repo.path / "proofs").mkdir()
                with self.repo.in_process(), patch.object(shard.Worktree, "recover") as recover:
                    with self.assertRaisesRegex(shard.MigrationError, "case-variant target branch checkout"):
                        shard.main(["--apply", "--ref", "Main"])
                    recover.assert_not_called()
                self.assertEqual(self.repo.tip("Main"), self.base)
                self.assertEqual((self.repo.path / ".git/index").read_bytes(), index)

    def test_linked_worktree_checkout_exact_or_case_variant_refused(self):
        self.current_sparse()
        self.repo.git("update-ref", "refs/heads/Move", self.base)
        linked = self.path / "linked worktree"
        self.repo.git("worktree", "add", "--no-checkout", str(linked), "Move")
        for branch in ("Move", "move"):
            with self.subTest(branch=branch):
                self.repo.git("-C", str(linked), "symbolic-ref", "HEAD", "refs/heads/" + branch)
                with self.repo.in_process(), patch.object(shard.Worktree, "recover") as recover:
                    with self.assertRaisesRegex(shard.MigrationError, "another worktree|case-variant"):
                        shard.main(["--apply", "--ref", "Move"])
                    recover.assert_not_called()
                self.assertEqual(self.repo.tip("Move"), self.base)
                self.assertEqual(self.repo.tip(), self.base)

    def test_case_variant_tracking_config_refused_before_recovery(self):
        self.repo.git("branch", "-M", "Main")
        self.repo.commit(self.entries, ref="refs/heads/upstream", parent=self.base)
        for name in ("main", "MAIN"):
            with self.subTest(name=name):
                self.repo.git("config", f"branch.{name}.remote", ".")
                self.repo.git("config", f"branch.{name}.merge", "refs/heads/upstream")
                with self.repo.in_process(), patch.object(shard.Worktree, "recover") as recover:
                    with self.assertRaisesRegex(shard.MigrationError, "case-variant branch tracking config"):
                        shard.main(["--apply", "--ref", "Main"])
                    recover.assert_not_called()
                self.assertEqual(self.repo.tip(), self.base)
                self.repo.git("config", "--remove-section", f"branch.{name}")
        self.repo.git("config", "branch.Main.remote", ".")
        self.repo.git("config", "branch.Main.merge", "refs/heads/upstream")
        self.fails("--apply", "--ref", "Main", contains="diverged or behind")

    def test_other_ref_leaves_current_branch_and_index_untouched(self):
        self.current_sparse()
        self.repo.git("update-ref", "refs/heads/move", self.base)
        index = (self.repo.path / ".git/index").read_bytes()
        self.ok("--apply", "--ref", "move", "--verify")
        self.assertEqual(self.repo.tip(), self.base)
        self.assertNotEqual(self.repo.tip("move"), self.base)
        self.assertEqual((self.repo.path / ".git/index").read_bytes(), index)

    def test_materialized_current_kind_refused_but_other_ref_allowed(self):
        self.current_sparse()
        proof_blob = self.repo.blob(b"example : True := by trivial\n")
        entries = {"proofs/a.lean": ("100644", proof_blob), "keep.txt": self.entries["keep.txt"]}
        base = self.repo.commit(entries)
        self.repo.git("config", "core.sparseCheckout", "false")
        self.repo.git("read-tree", "--reset", "-u", "HEAD")
        self.fails("--apply", contains="entirely excluded")
        self.repo.git("update-ref", "refs/heads/move", base)
        self.ok("--apply", "--ref", "move", "--verify")
        self.assertEqual((self.repo.path / "proofs/a.lean").read_bytes(), b"example : True := by trivial\n")
        self.assertEqual(self.repo.git("status", "--porcelain"), b"")

    def test_utf8_and_metadata_inside_bucket_preserved(self):
        name = "math.élan.R1.H2.lean"
        bucket = target(name).split("/")[1]
        self.entries["proofs/" + name] = ("100644", "9" * 40)
        self.entries[f"proofs/{bucket}/notes/README.md"] = ("100644", "a" * 40)
        self.repo.commit(self.entries)
        self.ok("--apply", "--verify")
        after = self.repo.entries()
        self.assertEqual(after[target(name)], ("100644", "9" * 40))
        self.assertEqual(after[f"proofs/{bucket}/notes/README.md"], ("100644", "a" * 40))

    def test_empty_kind_and_pre_sharded_tree_noops(self):
        for entries in ({"keep.txt": self.entries["keep.txt"]},
                        {target("mo-1.lean"): self.entries["proofs/mo-1.lean"]}):
            with self.subTest(entries=entries):
                tip = self.repo.commit(entries)
                self.assertIn("No-op", self.ok("--apply"))
                self.assertEqual(self.repo.tip(), tip)
        self.fails("--apply", "--verify", contains="requires a Shard-Base")

    def test_behind_or_diverged_local_upstream_refused(self):
        other = self.repo.commit(self.entries, ref="refs/heads/upstream", parent=self.base)
        self.assertNotEqual(other, self.base)
        self.repo.git("config", "branch.main.remote", ".")
        self.repo.git("config", "branch.main.merge", "refs/heads/upstream")
        self.fails("--apply", contains="diverged or behind")

    def test_ref_compare_and_swap_rejects_concurrent_change(self):
        other = self.repo.commit(self.entries, ref="refs/heads/concurrent", parent=self.base)
        original = shard.Git.out

        def race(git, *args, **kwargs):
            if args[:2] == ("update-ref", "--no-deref"):
                original(git, "update-ref", "refs/heads/main", other)
            return original(git, *args, **kwargs)

        with self.repo.in_process(), patch.object(shard.Git, "out", race):
            with self.assertRaisesRegex(shard.MigrationError, "update-ref failed"):
                shard.main(["--apply"])
        self.assertEqual(self.repo.tip(), other)

    def test_sparse_compare_and_swap_failure_releases_owned_lock(self):
        self.current_sparse()
        other = self.repo.commit(self.entries, ref="refs/heads/concurrent", parent=self.base)
        original = shard.Git.out
        index = (self.repo.path / ".git/index").read_bytes()

        def race(git, *args, **kwargs):
            if args[:2] == ("update-ref", "--no-deref"):
                original(git, "update-ref", "refs/heads/main", other)
            return original(git, *args, **kwargs)

        with self.repo.in_process(), patch.object(shard.Git, "out", race):
            with self.assertRaisesRegex(shard.MigrationError, "update-ref failed"):
                shard.main(["--apply"])
        self.assertEqual(self.repo.tip(), other)
        self.assertEqual((self.repo.path / ".git/index").read_bytes(), index)
        for name in ("index.lock", "shard-proofs-journal.json", "shard-proofs-prepare"):
            self.assertFalse((self.repo.path / ".git" / name).exists())
        self.assertIn("VERIFIED: 3", self.ok("--apply", "--verify"))

    def test_concurrent_migration_is_refused(self):
        with self.repo.in_process(), shard.apply_lock(shard.Git()):
            result = self.repo.run("--apply")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("another migration is running", result.stderr)
        self.assertEqual(self.repo.tip(), self.base)

    def test_inflight_git_child_retains_lock_after_parent_is_killed(self):
        import fcntl

        self.current_sparse()
        probe = r'''
import runpy, subprocess, sys
module = runpy.run_path(sys.argv[1])
git = module["Git"]()
with module["apply_lock"](git):
    def started(command, *, input=None, **kwargs):
        child = subprocess.Popen(command, **kwargs)
        print("ready", flush=True)
        stdout, stderr = child.communicate(input)
        return subprocess.CompletedProcess(command, child.returncode, stdout, stderr)
    subprocess.run = started
    # Block in a real Git child on inherited stdin until the test closes it.
    git.run("hash-object", "--stdin")
'''
        parent = subprocess.Popen([sys.executable, "-I", "-c", probe, str(SCRIPT)],
                                  cwd=self.repo.path, env=self.repo.env,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            self.assertEqual(parent.stdout.readline(), b"ready\n")
            parent.kill()
            parent.wait(timeout=5)
            self.fails("--apply", contains="another migration is running")
        finally:
            if parent.poll() is None:
                parent.kill()
                parent.wait(timeout=5)
            parent.stdin.close()
            parent.stdout.close()
            parent.stderr.close()
        # The Git child exits at EOF, releasing the inherited advisory lock.
        with (self.repo.path / ".git/shard-proofs.lock").open("rb") as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
        self.assertIn("VERIFIED: 3", self.ok("--apply", "--verify"))

    def test_batch_limits_and_detached_apply(self):
        for value in ("0", "257", "-1", "no"):
            self.fails("--batch", value, contains="error")
        self.repo.git("update-ref", "--no-deref", "HEAD", self.base)
        self.fails("--apply", contains="detached HEAD")
        self.ok("--dry-run", "--ref", self.base)


if __name__ == "__main__":
    unittest.main()
