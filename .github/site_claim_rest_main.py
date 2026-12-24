"""Claim-only REST import using the unmodified BUILD 6 reader as a library."""
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.parse

sys.dont_write_bytecode = True


def library():
    spec = importlib.util.spec_from_file_location(
        "claim_shared_reader", Path(__file__).with_name("batch_map_rest_main.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


shared = library()
obj, oid, save = shared.obj, shared.oid, shared.save
Reader = shared.Reader


def claim_log(message):
    print(f"site claim REST main: {message}", file=sys.stderr)


def budget_directory():
    # Match BUILD 6 exactly. A claim-only legacy override would split the
    # regular ledger/backoff from the immutable map/blocker reader.
    root = Path(os.environ.get("BATCH_MAP_REST_MAIN_BUDGET_DIR",
                              f"/tmp/oma-batch-map-rest-main-{os.getuid()}"))
    runner = os.environ.get("RUNNER_NAME") or os.uname().nodename
    path = root / urllib.parse.quote(os.environ["REPO"].lower(), safe="") / urllib.parse.quote(runner, safe="")
    path.mkdir(parents=True, exist_ok=True)
    return path


def run_key():
    return os.environ.get("GITHUB_RUN_ID", "local") + ":" + os.environ.get("GITHUB_RUN_ATTEMPT", "0")


class Transport:
    """Wrap the shared curl call with the claim deadline and quota-limit header.

    Each claim has a private library module, so this does not modify map readers
    or other claims. Tokens, HTTP handling and backoff remain shared code.
    """
    def __init__(self, reader):
        self.reader = reader

    def __getattr__(self, name):
        return getattr(subprocess, name)

    def run(self, args, **kwargs):
        kwargs["timeout"] = min(kwargs.get("timeout", 25), max(.01, self.reader.end - time.monotonic()))
        try:
            return subprocess.run(args, **kwargs)
        finally:
            if "--dump-header" in args:
                path = Path(args[args.index("--dump-header") + 1])
                raw = path.read_bytes().replace(b"\r\n", b"\n") if path.exists() else b""
                blocks = [b for b in raw.split(b"\n\n") if b.startswith(b"HTTP/")]
                head = blocks[-1] if blocks else b""
                self.reader.live_quota = {}
                for key in ("remaining", "limit"):
                    values = re.findall(rb"(?im)^x-ratelimit-" + key.encode() + rb": *([0-9]+)$", head)
                    if values:
                        self.reader.live_quota[key] = int(values[-1])
                if "limit" in self.reader.live_quota:
                    self.reader.state["limit"] = self.reader.live_quota["limit"]


class ClaimReader(Reader):
    claim = True

    def __init__(self, directory, cache, seconds, job=None):
        spec = importlib.util.spec_from_file_location(
            "site_claim_rest_objects", Path(__file__).with_name("site_claim_rest_objects.py"))
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        self.configured_floor = 500
        super().__init__(directory, cache, seconds, job)
        until = int(os.environ.get("SITE_CLAIM_REST_MAIN_UNTIL", "0"))
        if until > 0:
            self.end = min(self.end, time.monotonic() + until - time.time() - 5)
        self.obj = helper.Objects(obj, seconds)
        self.obj.end = self.end
        self.configured_floor = obj.number("SITE_CLAIM_REST_MAIN_FLOOR", 500)
        self.cap = min(60, obj.number("SITE_CLAIM_REST_MAIN_HOUR", 60))
        self.pass_cap = min(40, obj.number("SITE_CLAIM_REST_MAIN_CALLS", 40))
        self.first_cap = min(60, obj.number("SITE_CLAIM_REST_FIRST_CALLS", 60))
        # Recovery runners are site lanes plus the workflow's shard matrix;
        # LANES itself is the unrelated number of checking workers in a job.
        configured_lanes = (max(1, obj.number("SITE_LANE_COUNT", 2)) +
                            obj.number("SITE_CLAIM_REST_SHARDS", 6))
        self.recovery_lanes = max(configured_lanes,
                                  obj.number("SITE_CLAIM_REST_MAIN_LANES", configured_lanes))
        self.allowance = max(self.first_cap, self.pass_cap)
        self.admitted = False
        self.live_quota = {}
        self.first = None
        self.run_key = run_key()
        self.state_path = budget_directory() / "budget.json"
        self.first_accounting = False
        self.next_tree = 0
        self.lib = library()
        self.lib.obj = self.obj
        self.lib.subprocess = Transport(self)
        self.lib.log = claim_log

    log = staticmethod(claim_log)

    @property
    def floor(self):
        return self.rate_floor()

    @floor.setter
    def floor(self, value):
        # The base constructor sets its map floor; claim configuration is read
        # separately after initialization.
        pass

    def rate_floor(self, limit=None):
        if limit is None:
            limit = getattr(self, "state", {}).get("limit", 1000)
        return max(500, self.configured_floor, (limit + 1) // 2)

    def admit(self, discovery=False):
        """Budget one complete pass for every possible recovery runner.

        Local ledgers cannot reserve shared quota. Admit once using the worst
        case, then let the capped pass finish instead of applying the full
        multiplier again after other admitted runners have started spending.
        Cached quota can only refuse early. Admission requires both quota
        headers from a live response, after at most one discovery call.
        """
        now = time.time()
        if now < self.state.get("wait_until", 0):
            raise obj.NoAnswer("Retry-After/rate reset pending")
        if "reset" in self.state and now >= self.state["reset"]:
            self.state.pop("remaining", None)
            self.state.pop("reset", None)
        quota = self.state
        if self.made > 0 and not self.admitted:
            if not all(key in self.live_quota for key in ("remaining", "limit")):
                raise obj.NoAnswer("shared quota admission needs live rate headers")
            quota = self.live_quota
        limit = quota.get("limit", 1000)
        floor = self.rate_floor(limit)
        share = max(0, (limit - floor) // self.recovery_lanes)
        self.first_cap = min(self.first_cap, share)
        self.pass_cap = min(self.pass_cap, share)
        allowance = min(self.allowance, share)
        if quota.get("remaining", floor + 1) <= floor:
            raise obj.NoAnswer("rate floor")
        if self.admitted:
            return
        if "remaining" not in quota:
            if discovery and self.made == 0 and allowance:
                return
            raise obj.NoAnswer("shared quota admission needs rate headers")
        needed = floor + self.recovery_lanes * allowance
        if not allowance or quota["remaining"] < needed:
            raise obj.NoAnswer(f"shared quota admission needs {needed} remaining "
                               f"for {self.recovery_lanes} runners at {allowance} calls")
        if self.made > 0:
            self.admitted = True

    def load_budget(self):
        super().load_budget()
        calls = self.state.get("claim_first_calls", [])
        if not isinstance(calls, list) or any(type(at) not in (int, float) for at in calls):
            raise obj.NoAnswer("budget first calls")
        self.state["claim_first_calls"] = [at for at in calls if at > time.time() - self.window]

    def persist(self):
        # BUILD 6 sees only regular calls in its unchanged rolling ledger. First
        # calls have their own capped list, sharing remaining/reset/backoff.
        state = self.state.copy()
        if self.first_accounting:
            state["claim_first_calls"] = self.state["calls"]
            state["calls"] = self.regular_calls
            state["used"] = len(self.regular_calls)
        save(self.state_path, json.dumps(state).encode())

    def get(self, path):
        if path.startswith("git/trees/"):
            delay = max(0, self.next_tree - time.monotonic())
            if time.monotonic() + delay + 1 >= self.end:
                raise obj.NoAnswer("tree pacing time cap")
            time.sleep(delay)
            self.next_tree = time.monotonic() + 1.0
        with open(self.state_path.with_suffix(".lock"), "a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.load_budget()
            if self.first is None:
                runs = self.state.setdefault("first_runs", [])
                if not isinstance(runs, list) or any(not isinstance(run, str) for run in runs):
                    raise obj.NoAnswer("budget first runs")
                self.first = os.environ.get("SITE_CLAIM_REST_FIRST", "0") == "1" and self.run_key not in runs
                if self.first:
                    runs.append(self.run_key)
                    self.pass_cap = self.first_cap
                    self.persist()
            return self.request(path)

    def require_calls(self, count):
        with open(self.state_path.with_suffix(".lock"), "a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.load_budget()
            if count:
                self.admit()
            hourly = (self.first_cap - len(self.state["claim_first_calls"]) if self.first else
                      self.cap - self.state["used"])
            left = min(self.pass_cap - self.made, hourly,
                       self.state.get("remaining", self.floor + self.pass_cap) - self.floor)
            if count > left:
                raise obj.NoAnswer(f"import call lower bound {count} exceeds remaining budget {left}")

    def request(self, path):
        self.admit(discovery=True)
        cap = self.cap
        if self.first:
            self.regular_calls = self.state["calls"]
            self.state["calls"] = self.state["claim_first_calls"]
            self.state["used"] = len(self.state["calls"])
            self.cap = self.first_cap
            self.first_accounting = True
        try:
            return self.lib.Reader.request(self, path)
        finally:
            if self.first_accounting:
                self.state["claim_first_calls"] = self.state["calls"]
                self.state["calls"] = self.regular_calls
                self.state["used"] = len(self.regular_calls)
                self.first_accounting = False
            self.cap = cap

    def commit(self, head):
        return self.lib.Reader.commit(self, head)

    def open_store(self):
        return self.lib.Reader.open_store(self)

    def tree(self, root, recursive=False):
        """Reconstruct every returned tree bottom-up; metadata is not proof."""
        oid(root)
        if not recursive:
            try:
                data = self.obj.git(self.directory, "cat-file", "tree", root)
                if self.obj.oid_of("tree", data) != root:
                    raise self.obj.NoAnswer("tree id")
                return
            except subprocess.SubprocessError:
                pass
        said = self.get(f"git/trees/{root}" + ("?recursive=1" if recursive else ""))
        if said["sha"] != root or said.get("truncated") is not False:
            raise self.obj.NoAnswer("tree incomplete")
        trees, ids, seen = {"": []}, {"": root}, set()
        for row in said["tree"]:
            path = row["path"]
            if (not isinstance(path, str) or "\0" in path or
                    any(p in ("", ".", "..") for p in path.split("/")) or
                    (not recursive and "/" in path) or path in seen):
                raise self.obj.NoAnswer("tree path")
            seen.add(path)
            mode, kind, sha = row["mode"], row["type"], oid(row["sha"])
            if (mode, kind) not in (("040000", "tree"), ("100644", "blob"), ("100755", "blob"), ("120000", "blob"), ("160000", "commit")):
                raise self.obj.NoAnswer("tree mode")
            parent, _, name = path.rpartition("/")
            trees.setdefault(parent, []).append((mode.lstrip("0"), kind, sha, name.encode()))
            if kind == "tree" and recursive:
                ids[path] = sha
                trees.setdefault(path, [])
        if set(trees) != set(ids):
            raise self.obj.NoAnswer("tree parent missing")
        for path in sorted(trees, key=lambda p: (p.count("/"), len(p)), reverse=True):
            entries = sorted(trees[path], key=lambda e: e[3] + (b"/" if e[1] == "tree" else b""))
            data = b"".join(mode.encode() + b" " + name + b"\0" + bytes.fromhex(sha)
                            for mode, kind, sha, name in entries)
            self.obj.store(self.directory, "tree", data, ids[path])

    def controls(self, tree):
        # At most one tree read per level to find the exact opt-in switch.
        self.tree(tree)
        row = self.obj.git(self.directory, "ls-tree", tree, "--", ".github").decode().split()
        if not row or (len(row) == 4 and row[:2] != ["040000", "tree"]):
            return []  # verified absence of the switch is OFF too
        if len(row) != 4 or row[:2] != ["040000", "tree"]:
            raise self.obj.NoAnswer("control directory")
        self.tree(oid(row[2]))
        rows = self.obj.git(self.directory, "ls-tree", row[2], "--", "site-claim-rest-main").decode().splitlines()
        return [line.split() for line in rows]

    def have(self, source):
        """Use Git's complete baseline or our verified import marker, without a
        root-to-tip walk. Tree-filtered clones cannot supply historical trees.
        Staging-only refs never certify objects in the receiving clone.
        """
        try:
            filter_ = self.obj.git(source, "config", "--get", "remote.origin.partialclonefilter").strip()
        except subprocess.CalledProcessError as error:
            if error.returncode != 1:
                raise
            filter_ = b""
        if filter_ not in (b"", b"blob:none"):
            raise obj.NoAnswer("no complete local main: unsupported clone filter")
        candidates = []
        refs = ["refs/remotes/origin/main"]
        marker = self.cache / "complete"
        if marker.exists():
            certified = oid(marker.read_text().strip())
            # The marker is written only after destination verification/CAS.
            refs.insert(0, certified)
        for ref in refs:
            try:
                head = oid(self.obj.git(source, "rev-parse", "--verify", ref + "^{commit}").decode().strip())
                self.obj.git(source, "cat-file", "-e", head + "^{tree}")
            except subprocess.SubprocessError:
                continue
            if head not in candidates:
                candidates.append(head)
        if not candidates:
            raise obj.NoAnswer("no complete local main")
        newest = candidates[0]
        for head in candidates[1:]:
            try:
                self.obj.git(source, "merge-base", "--is-ancestor", newest, head)
                newest = head
            except subprocess.CalledProcessError as error:
                if error.returncode != 1:
                    raise
        for head in candidates:
            self.obj.git(source, "merge-base", "--is-ancestor", head, newest)
        return newest

    def history(self, source, head):
        """Verify the full have..head DAG, not just head's first-parent chain.

        Compare supplies admission metadata only: its commits stop at 250.
        Every non-baseline list row must resolve a pending parent; all parents
        must resolve to verified rows or locally proven baseline ancestors.
        """
        have = self.have(source)
        if have == head:
            self.history_cap = 0
            return have
        said = self.get(f"compare/{have}...{head}?per_page=1")
        total = said.get("total_commits")
        if (type(total) is not int or not 1 <= total <= 20000 or
                type(said.get("ahead_by")) is not int or said["ahead_by"] != total):
            raise obj.NoAnswer("compare count/cap")
        if (said.get("status") != "ahead" or
                said.get("merge_base_commit", {}).get("sha") != have):
            raise obj.NoAnswer("compare ancestry")
        self.history_cap = total
        self.require_calls((total + 99) // 100)
        seen, listed, roots, frontier = set(), set(), set(), {head}
        ancestors = {have: True}
        page = 0
        while frontier:
            page += 1
            rows = self.get(f"commits?sha={head}&per_page=100&page={page}")
            if not isinstance(rows, list) or not 1 <= len(rows) <= 100:
                raise obj.NoAnswer("commit list page incomplete")
            if page == 1 and rows[0]["sha"] != head:
                raise obj.NoAnswer("commit list head mismatch")
            candidates = {oid(row["sha"]) for row in rows}
            candidates.update(oid(parent["sha"]) for row in rows for parent in row["parents"])
            local = candidates - set(self.obj.missing(source, sorted(candidates)))

            def baseline(current):
                if current not in ancestors:
                    ancestors[current] = False
                    if current in local:
                        try:
                            self.obj.git(source, "--shallow-file", "", "merge-base", "--is-ancestor", current, have)
                            ancestors[current] = True
                        except subprocess.CalledProcessError as error:
                            if error.returncode != 1:
                                raise
                return ancestors[current]

            commits = []
            for row in rows:
                current = oid(row["sha"])
                if current in listed:
                    raise obj.NoAnswer("duplicate commit list entry")
                listed.add(current)
                if baseline(current):
                    continue  # have can precede an older, unmerged side branch
                if current not in frontier or len(seen) >= total:
                    raise obj.NoAnswer("commit list chain/count mismatch")
                frontier.remove(current)
                data = self.obj.commit_bytes(current, row["commit"], row["parents"])
                parents = [oid(line[7:].decode()) for line in data.partition(b"\n\n")[0].splitlines()
                           if line.startswith(b"parent ")]
                if parents != [parent["sha"] for parent in row["parents"]]:
                    raise obj.NoAnswer("commit list signed parents mismatch")
                roots.add(oid(data.splitlines()[0].decode().removeprefix("tree ")))
                commits.append((current, data))
                seen.add(current)
                for parent in parents:
                    if parent in seen:
                        raise obj.NoAnswer("commit list not topological")
                    if not baseline(parent):
                        frontier.add(parent)
                if not frontier:
                    break
            if (not frontier and len(seen) != total) or (frontier and (len(rows) < 100 or len(seen) >= total)):
                raise obj.NoAnswer("commit list graph/count incomplete")
            # Even this lower bound can reject high-churn gaps cheaply. Exact
            # blob needs follow tree reconstruction. Interleaved baseline rows
            # can require extra pages, also admitted before spending.
            pages_left = max(int(bool(frontier)), (total - len(seen) + 99) // 100)
            self.require_calls(pages_left + len(self.obj.missing(self.directory, sorted(roots))))
            self.obj.store_commits(self.directory, commits)
        actual = set(self.obj.git(self.directory, "--shallow-file", "", "rev-list", head, f"^{have}").decode().splitlines())
        if actual != seen:
            raise obj.NoAnswer("commit list graph mismatch")
        self.obj.git(self.directory, "merge-base", "--is-ancestor", have, head)
        self.log(f"history: {total} commits in 1 compare + {page} list calls; commit cap={self.history_cap}")
        return have

    def control_tip(self):
        """One bounded remote control probe; OFF latches before any history reads."""
        said = self.get("git/ref/heads/main")
        if said["object"]["type"] != "commit":
            raise self.obj.NoAnswer("main ref")
        head = oid(said["object"]["sha"])
        # Probe the tip's controls FIRST, before walking any parent history. A
        # verified OFF/absence latches for the job, even if the tip's parents
        # are unavailable. Local ON authorizes only this bounded remote probe.
        data, tree, _ = self.commit(head)
        self.obj.store(self.directory, "commit", data, head)
        controls = self.controls(tree)
        switch = next((row for row in controls if row[-1] == "site-claim-rest-main"), [])
        if (len(switch) != 4 or switch[0] not in ("100644", "100755") or
                switch[1] != "blob" or switch[2] not in (self.obj.oid_of("blob", b"on\n"), self.obj.oid_of("blob", b"on"))):
            save(self.off_path, (head + "\n").encode())
            raise self.obj.NoAnswer("main REST disabled for this job")
        try:
            data = self.obj.git(self.directory, "cat-file", "blob", oid(switch[2]))
        except subprocess.SubprocessError:
            data = self.blob(oid(switch[2]))
        if data not in (b"on\n", b"on") or self.obj.oid_of("blob", data) != switch[2]:
            raise self.obj.NoAnswer("main switch")
        self.obj.store(self.directory, "blob", data, switch[2])
        return head

    def main(self):
        source = self.open_store()
        ref = os.environ.get("BATCH_MAIN_REF", "refs/batch/main")
        if not re.fullmatch(r"refs/batch/main(?:-s[0-9])?", ref):
            raise self.obj.NoAnswer("claim ref")
        try:
            old = oid(self.obj.git(source, "rev-parse", "--verify", ref).decode().strip())
        except subprocess.CalledProcessError:
            old = "0" * 40
        head = self.control_tip()
        have = self.history(source, head)
        if old != "0" * 40:
            # An incomplete old tip is not an anchor, but still must not be
            # replaced by an older API observation. CAS alone allows rewinds.
            self.obj.git(self.directory, "--shallow-file", "", "merge-base", "--is-ancestor", old, head)
        # Every distinct missing root needs its actual entries. A compare's
        # file summary cannot reconstruct intermediate roots (add/delete pairs
        # disappear there). One recursive read verifies all descendant trees.
        roots = set(self.obj.git(self.directory, "log", "--format=%T", head, f"^{have}").decode().splitlines())
        roots.add(self.commit(head)[1])
        unread_trees = []
        for root in sorted(roots):
            try:
                self.obj.git(self.directory, "ls-tree", "-r", root)
            except subprocess.SubprocessError:
                unread_trees.append(root)
        self.require_calls(len(unread_trees))
        for root in unread_trees:
            self.tree(root, recursive=True)
        names = self.objects(head, have, trees_only=True)
        if any(name.startswith("?") for name in names):
            raise self.obj.NoAnswer("claim trees incomplete")
        names += [head]
        blobs = self.checkout_blobs(source, head)
        try:
            partial = self.obj.git(source, "config", "--bool", "remote.origin.promisor").strip() == b"true"
        except subprocess.CalledProcessError as error:
            if error.returncode != 1:
                raise
            partial = False
        if not partial:
            # Full clones stay full, including files removed before the tip.
            # Include cached historical blobs too: staging availability is not
            # destination availability, especially after an interrupted attempt.
            blobs += [name.removeprefix("?") for name in self.objects(head, have)]
        missing_blobs = self.obj.missing(self.directory, sorted(set(blobs)))
        self.require_calls(len(missing_blobs))
        for blob in missing_blobs:
            self.obj.store(self.directory, "blob", self.blob(oid(blob)), blob)
        wanted = self.obj.missing(source, sorted(set(names + blobs)))
        if wanted:
            pack = self.obj.git(self.directory, "pack-objects", "-q", "--stdout",
                           data="".join(name + "\n" for name in wanted).encode())
            self.obj.git(source, "index-pack", "--stdin", *(["--promisor"] if partial else []), data=pack)
        if self.obj.missing(source, sorted(set(names + blobs))):
            raise self.obj.NoAnswer("claim objects incomplete")
        # Check destination connectivity too, excluding only the trusted anchor.
        check = self.obj.git(source, "--shallow-file", "", "rev-list", "--objects",
                             *(["--filter=blob:none"] if partial else []),
                             "--missing=print", "--no-object-names", head, f"^{have}")
        if any(line.startswith(b"?") for line in check.splitlines()):
            raise self.obj.NoAnswer("claim destination incomplete")
        # A racing map/Git fetch wins the CAS; no partial graph was installed.
        # Other slots may negotiate these objects even if this CAS is lost.
        self.obj.git(source, "update-ref", ref, head, old)
        self.obj.git(self.directory, "update-ref", "refs/oma/site-claim-rest-main", head)
        save(self.cache / "complete", (head + "\n").encode())
        self.log(f"main {head[:12]} verified; COMPLETE; {len(roots)} distinct delta/tip trees")
        return head

    def objects(self, head, have, trees_only=False):
        if time.monotonic() >= self.end:
            raise self.obj.NoAnswer("claim object time cap")
        return self.obj.git(self.directory, "--shallow-file", "", "rev-list", "--objects",
                       *(["--filter=blob:none"] if trees_only else []),
                       "--missing=print", "--no-object-names", head, f"^{have}").decode().splitlines()

    def checkout_blobs(self, source, head):
        rows = self.obj.git(self.directory, "ls-tree", "-rz", "--full-tree", head).split(b"\0")
        blobs = {}
        for row in filter(None, rows):
            meta, path = row.split(b"\t", 1)
            _, kind, sha = meta.split()
            if kind == b"blob":
                blobs[path] = oid(sha.decode())
        try:
            sparse = self.obj.git(source, "config", "--bool", "core.sparseCheckout").strip() == b"true"
        except subprocess.CalledProcessError as error:
            if error.returncode != 1:
                raise
            sparse = False
        paths = set(blobs)
        if sparse:
            # Git interprets its own sparse patterns (including non-cone patterns).
            paths = set(self.obj.git(source, "sparse-checkout", "check-rules", "-z",
                                data=b"\0".join(blobs) + b"\0").split(b"\0"))
        return [sha for path, sha in blobs.items() if path in paths or path.startswith(b".github/") or
                path in (b"content/open_review.json", b"content/community_review.json")]


def run_claim(args):
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    os.environ["GIT_NO_LAZY_FETCH"] = "1"
    if args == ["--first"]:
        # Claimed before Git, across slots AND independent checkouts. A crash
        # or successful Git fetch consumes the opportunity, without API calls.
        claims = budget_directory() / "first_claims"
        claims.mkdir(exist_ok=True)
        try:
            (claims / urllib.parse.quote(run_key(), safe="")).mkdir()
        except FileExistsError:
            print(0)
        else:
            print(1)
        return
    directory, seconds, job = args
    cache = Path(directory) / "oma-site-claim-rest-main"
    cache.mkdir(parents=True, exist_ok=True)
    job = Path(job)
    job.mkdir(parents=True, exist_ok=True)
    api = None
    # Serialized across overlapping claims; the shell timeout also bounds locks.
    with open(cache / "lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            api = ClaimReader(directory, cache, int(seconds), job)
            print(api.main())
        finally:
            if api:
                regular = len(api.state.get("calls", []))
                first_used = len(api.state.get("claim_first_calls", []))
                claim_log(f"calls={api.made}/{api.pass_cap}; hour used={regular + first_used}; regular={regular}/{api.cap}; first={bool(api.first)}")


if __name__ == "__main__":
    try:
        run_claim(["--first"] if sys.argv[1:] == ["--claim-first"] else sys.argv[2:] if sys.argv[1:2] == ["--claim"] else sys.argv[1:])
    except obj.BAD + (RecursionError,) as error:
        why = str(error) if isinstance(error, obj.NoAnswer) else type(error).__name__
        claim_log(f"failed: {why}")
        sys.exit(1)
