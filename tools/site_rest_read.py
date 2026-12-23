"""Bounded, read-only GitHub transport for site open-batch heads after Git fails.

Uses api_objects' commit verification and binds every path to a verified
tree. No gh credentials, redirects, writes to GitHub, or unverified objects.
Rounds share a repository budget on this runner, independent of object caches.
"""
import email.utils
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse

# Also works under python -I, without adding the checkout to sys.path.
spec = importlib.util.spec_from_file_location("api_objects", Path(__file__).with_name("api_objects.py"))
obj = importlib.util.module_from_spec(spec)
spec.loader.exec_module(obj)


def log(message):
    print(f"site REST: {message}", file=sys.stderr)


def oid(value):
    if not isinstance(value, str) or not obj.OID.fullmatch(value):
        raise obj.NoAnswer("object id")
    return value


def save(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(data)
    os.replace(f.name, path)


class Reader(obj.Api):
    def __init__(self, directory, cache, round_id, seconds):
        super().__init__(os.environ["REPO"], seconds)
        self.directory, self.cache, self.round = directory, cache, round_id
        self.floor = obj.number("SITE_REST_FLOOR", 3000)
        self.cap = obj.number("SITE_REST_MAX_CALLS", 200)
        self.history_cap = min(256, obj.number("SITE_REST_HISTORY_MAX", 128))
        self.history_used = 0
        self.window = max(60, obj.number("SITE_REST_WINDOW_SECONDS", 3600))
        # TMPDIR and RUNNER_TEMP can differ between jobs on the same runner.
        # Keep this independent of both, and of each lane's object cache.
        budget = Path(os.environ.get("SITE_REST_BUDGET_DIR", f"/tmp/oma-site-rest-{os.getuid()}"))
        budget = budget / urllib.parse.quote(self.repository.lower(), safe="")
        budget.mkdir(parents=True, exist_ok=True)
        self.state_path = budget / "budget.json"
        self.state = {}
        self.token = os.environ.get("GITHUB_TOKEN", "")
        other = os.environ.get("GH_TOKEN", "")
        personal = lambda t: t.startswith(("ghp_", "github_pat_", "gho_", "ghu_"))
        if not self.token.startswith("ghs_"):
            kind = "PAT/OAuth" if personal(self.token or other) else "App/unknown"
            log(f"no lane Actions token; {kind} credential ignored, no token used")
            raise obj.NoAnswer("lane token unavailable")
        if not re.fullmatch(r"[A-Za-z0-9_.=-]+", self.token):
            raise obj.NoAnswer("token format")
        log("using lane GITHUB_TOKEN (Actions/App installation credential); GH_TOKEN ignored")

    def load_budget(self):
        try:
            self.state = json.loads(self.state_path.read_text())
        except FileNotFoundError:
            self.state = {}
        # Malformed budget state is not a fresh allowance.
        if not isinstance(self.state, dict):
            raise obj.NoAnswer("budget state")
        now = time.time()
        if "window_started" not in self.state or now >= self.state["window_started"] + self.window:
            self.state["window_started"], self.state["used"] = now, 0
        self.state.pop("rounds", None)

    def persist(self):
        save(self.state_path, json.dumps(self.state).encode())

    def get(self, path):
        # Verified commits/comparisons survive rounds; mutable pull answers are
        # reused only within this round. Keep one entry per pull, not per round.
        immutable = bool(re.fullmatch(r"(?:git/commits|commits)/[0-9a-f]{40}", path)
                         or re.fullmatch(r"compare/[0-9a-f]{40}\.\.\.[0-9a-f]{40}\?per_page=1", path))
        pull = bool(re.fullmatch(r"pulls/[1-9][0-9]*", path))
        note = self.answer_path(path)
        if immutable and note.exists():
            return json.loads(note.read_bytes())
        if pull and note.exists():
            cached = json.loads(note.read_bytes())
            if cached["round"] == self.round:
                return cached["answer"]
        # Different lanes/checkouts may use different object caches. Reserve and
        # record rate headers under ONE repo lock, including across new rounds.
        with open(self.state_path.with_suffix(".lock"), "a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.load_budget()
            return self.request(path, immutable, note)

    def answer_path(self, path):
        return self.cache / ("answer-v2-" + obj.oid_of("blob", path.encode()))

    def request(self, path, immutable, note):
        now = time.time()
        used = self.state.get("used", 0)
        if used >= self.cap or self.end - time.monotonic() < 1:
            raise obj.NoAnswer("window call/time cap")
        if now < self.state.get("wait_until", 0):
            raise obj.NoAnswer("Retry-After/rate reset pending")
        if "reset" in self.state and now >= self.state["reset"]:
            self.state.pop("remaining", None)
            self.state.pop("reset", None)
        if self.state.get("remaining", self.floor + 1) <= self.floor:
            raise obj.NoAnswer("rate floor")
        self.state["used"] = used + 1
        # Charge before curl: a lost response or killed Python process cannot
        # spend the same last call above the floor again. Headers may refresh it.
        if "remaining" in self.state:
            self.state["remaining"] -= 1
        self.persist()  # reservation survives an interrupted curl
        self.made += 1
        with tempfile.TemporaryDirectory(dir=self.cache) as tmp:
            headers, body = Path(tmp) / "headers", Path(tmp) / "body"
            config = f'header = "Authorization: Bearer {self.token}"\n'
            config += 'header = "Accept: application/vnd.github+json"\nheader = "X-GitHub-Api-Version: 2022-11-28"\n'
            # -q FIRST disables curlrc. No -L: even a same-host redirect is unread.
            result = subprocess.run(["curl", "-q", "--silent", "--show-error", "--proto", "=https",
                                     "--max-time", str(min(20, max(1, int(self.end - time.monotonic())))),
                                     "--dump-header", str(headers), "--output", str(body), "-K", "-",
                                     f"https://api.github.com/repos/{self.repository}/{path}"],
                                    input=config.encode(), capture_output=True, timeout=25)
            raw = headers.read_bytes().replace(b"\r\n", b"\n") if headers.exists() else b""
            blocks = [b for b in raw.split(b"\n\n") if b.startswith(b"HTTP/")]
            head = blocks[-1] if blocks else b""
            status = re.match(rb"HTTP/\S+ ([0-9]{3})", head)
            code = int(status[1]) if status else 0
            fields = {}
            for line in head.splitlines()[1:]:
                key, sep, value = line.partition(b":")
                if sep:
                    fields[key.lower()] = value.strip().decode("ascii", "replace")
            # Always parse headers, including curl failures and 403/429 responses.
            for header, key in (("x-ratelimit-remaining", "remaining"), ("x-ratelimit-reset", "reset")):
                value = fields.get(header.encode(), "")
                if value.isdigit():
                    self.state[key] = int(value)
            retry = fields.get(b"retry-after", "")
            delay = int(retry) if retry.isdigit() else 0
            if retry and not retry.isdigit():
                try:
                    delay = max(0, email.utils.parsedate_to_datetime(retry).timestamp() - now)
                except (ValueError, TypeError, OverflowError):
                    delay = 60
            if code in (403, 429):
                delay = max(delay, 60)  # zero/past Retry-After is still a refusal
            if code >= 500:
                delay = max(delay, 5)
            self.state["wait_until"] = max(self.state.get("wait_until", 0), time.time() + delay if delay else 0)
            self.persist()
            log(f"HTTP {code}; remaining={self.state.get('remaining', '?')} reset={self.state.get('reset', '?')} retry-after={int(delay)}s")
            if not all(fields.get(k, "").isdigit() for k in (b"x-ratelimit-remaining", b"x-ratelimit-reset")):
                # Keep the conservative remaining estimate and this call's debit,
                # rather than burning the whole window on one transient failure.
                self.state["wait_until"] = max(self.state.get("wait_until", 0), time.time() + 60)
                self.persist()
                raise obj.NoAnswer("rate headers unread")
            if self.state["remaining"] < self.floor:
                raise obj.NoAnswer("rate floor")
            if result.returncode or code != 200 or delay:
                raise obj.NoAnswer("HTTP response unread")
            answer = json.loads(body.read_bytes())
        if immutable:
            if re.fullmatch(r"(?:git/commits|commits)/[0-9a-f]{40}", path):
                head = path.rsplit("/", 1)[1]
                if answer["sha"] != head:
                    raise obj.NoAnswer("commit id")
                obj.commit_bytes(head, answer if path.startswith("git/") else answer["commit"], answer["parents"])
                save(note, json.dumps(answer).encode())
            # paths() saves comparisons only after ALL downstream validation.
        elif re.fullmatch(r"pulls/[1-9][0-9]*", path):
            if answer["number"] != int(path.split("/")[1]) or answer["state"] not in ("open", "closed"):
                raise obj.NoAnswer("pull head")
            oid(answer["head"]["sha"])
            save(note, json.dumps({"round": self.round, "answer": answer}).encode())
        return answer

    def commit(self, head):
        oid(head)
        try:
            data = obj.git(self.directory, "cat-file", "commit", head)
            if obj.oid_of("commit", data) != head:
                raise obj.NoAnswer("commit id")
        except subprocess.SubprocessError:
            said = self.get(f"git/commits/{head}")
            if said["sha"] != head:
                raise obj.NoAnswer("commit id")
            data = obj.commit_bytes(head, said, said["parents"])
        tree = oid(data.splitlines()[0].decode().removeprefix("tree "))
        parents = [oid(line[7:].decode()) for line in data.partition(b"\n\n")[0].splitlines() if line.startswith(b"parent ")]
        return data, tree, parents

    def tree(self, root):
        oid(root)
        try:
            obj.git(self.directory, "ls-tree", "-r", "-d", root)
            return
        except subprocess.SubprocessError:
            pass
        # Walk only missing subtrees. A recursive root listing of this repository
        # can exceed GitHub's 100k-entry limit; unchanged subtrees are already in
        # the lane's clone (or this cache) and cost no calls.
        said = self.get(f"git/trees/{root}")
        if said["sha"] != root or said.get("truncated") is not False:
            raise obj.NoAnswer("tree incomplete")
        entries = []
        for row in said["tree"]:
            path = row["path"]
            if not isinstance(path, str) or path in ("", ".", "..") or "/" in path or "\0" in path:
                raise obj.NoAnswer("tree path")
            mode, kind, sha = row["mode"], row["type"], oid(row["sha"])
            if (mode, kind) not in (("040000", "tree"), ("100644", "blob"), ("100755", "blob"), ("120000", "blob"), ("160000", "commit")):
                raise obj.NoAnswer("tree mode")
            entries.append(f"{mode} {kind} {sha}\t{path}\0".encode())
            if kind == "tree":
                self.tree(sha)
        rebuilt = obj.git(self.directory, "mktree", "--missing", "-z", data=b"".join(entries)).decode().strip()
        if rebuilt != root:
            raise obj.NoAnswer("tree id")

    def delta_tree(self, head, tree, comparison=None):
        """As api_objects.read_main: a comparison plus the local base rebuilds
        the exact tree without reading huge unchanged directories or old blobs.
        Mode changes/incomplete comparisons fail the root-id check and use trees.
        """
        try:
            if comparison is None:
                source = getattr(self, "source_directory", self.directory)
                try:
                    base = obj.git(source, "rev-parse", "--verify", "refs/oma/main-git^{commit}").decode().strip()
                except subprocess.SubprocessError:
                    base = obj.git(source, "rev-parse", "--verify", "refs/remotes/origin/main^{commit}").decode().strip()
                comparison = self.get(f"compare/{oid(base)}...{head}?per_page=1")
            rows = comparison["files"]
            if len(rows) >= obj.FILES:
                return False
            base = oid(comparison["merge_base_commit"]["sha"])
            # An untrusted reconstruction hint ONLY: the rebuilt root must hash
            # to the commit's tree. paths() separately proves ancestry before diff.
            with tempfile.TemporaryDirectory(dir=self.cache) as tmp:
                env = {"GIT_INDEX_FILE": str(Path(tmp) / "index")}
                obj.git(self.directory, "read-tree", base, env=env)
                modes = {}
                for line in obj.git(self.directory, "ls-files", "-s", "-z", env=env).decode().split("\0"):
                    if line:
                        meta, path = line.split("\t", 1)
                        modes[path] = meta.split()[0]
                changed, gone = {}, set()
                for row in rows:
                    path = row["filename"]
                    if row["status"] == "removed":
                        gone.add(path)
                    else:
                        changed[path] = oid(row["sha"])
                        if row["status"] == "renamed":
                            gone.add(row["previous_filename"])
                lines = [f"0 {obj.ZERO}\t{p}\0" for p in gone - changed.keys()]
                lines += [f"{modes.get(p, '100644')} {sha}\t{p}\0" for p, sha in changed.items()]
                obj.git(self.directory, "update-index", "-z", "--index-info", data="".join(lines).encode(), env=env)
                return obj.git(self.directory, "write-tree", "--missing-ok", env=env).decode().strip() == tree
        except obj.BAD:
            return False

    def materialize(self, head, history=False, comparison=None):
        data, tree, _ = self.commit(head)
        try:
            obj.git(self.directory, "ls-tree", "-r", "-d", tree)
        except subprocess.SubprocessError:
            if not self.delta_tree(head, tree, comparison):
                self.tree(tree)
        obj.store(self.directory, "commit", data, head)
        if history:
            self.commit_history(head)
        return tree

    def commit_history(self, head):
        # Every parent matters to rev-list, merge-base and --merged. Hydrate only
        # commit objects, bounded across the whole operation; old trees/blobs are
        # fetched on demand. Never publish a ref with a dangling parent, or hide
        # missing ancestry behind a shallow boundary (which could imply rewind).
        pending, seen = [head], set()
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            try:
                obj.git(self.directory, "--shallow-file", "", "rev-list", "--parents", current)
                continue  # a complete local ancestor is a safe stopping point
            except subprocess.SubprocessError:
                pass
            if self.history_used >= self.history_cap or time.monotonic() >= self.end:
                raise obj.NoAnswer("history cap")
            self.history_used += 1
            data, _, parents = self.commit(current)
            obj.store(self.directory, "commit", data, current)
            pending.extend(parents)
        obj.git(self.directory, "--shallow-file", "", "rev-list", "--parents", head)

    def main(self):
        # A shallow source cannot prove the ancestry used by these readers.
        # Leave the REST ref unchanged and the unread heads held.
        if obj.git(getattr(self, "source_directory", self.directory), "rev-parse", "--is-shallow-repository").strip() != b"false":
            raise obj.NoAnswer("shallow main ancestry")
        said = self.get("git/ref/heads/main")
        if said["object"]["type"] != "commit":
            raise obj.NoAnswer("main ref")
        head = oid(said["object"]["sha"])
        self.materialize(head, True)
        obj.git(self.directory, "update-ref", "refs/oma/main-rest", head)
        log(f"main {head[:12]} verified for readers; Git refs unchanged")
        return head

    def paths(self, main, head):
        comparison_path = f"compare/{oid(main)}...{oid(head)}?per_page=1"
        said = self.get(comparison_path)
        if said["base_commit"]["sha"] != main:
            raise obj.NoAnswer("comparison ids")
        self.materialize(main, history=True)
        self.materialize(head, history=True, comparison=said)
        # A merge-base over a shallow/missing graph cannot prove even an empty diff.
        obj.git(self.directory, "--shallow-file", "", "rev-list", "--parents", main, head)
        bases = obj.git(self.directory, "--shallow-file", "", "merge-base", "--all", main, head).decode().split()
        if len(bases) != 1 or bases[0] != oid(said["merge_base_commit"]["sha"]):
            raise obj.NoAnswer("merge base unverified")
        base = bases[0]
        # Diff verified trees: no compare 300-file or pulls/files 3000-file truncation,
        # and renamed-away paths are included just as in the existing --no-renames diff.
        self.materialize(base)
        paths = obj.git(self.directory, "diff-tree", "-r", "--no-commit-id", "--name-only", "--no-renames", "-z", base, head).decode().split("\0")
        paths = [p for p in paths if p]
        if any("\n" in p or "\t" in p for p in paths):
            raise obj.NoAnswer("map path")
        # The map and blocker checks use names only. The verified trees bind
        # these paths without downloading any of their blobs.
        save(self.answer_path(comparison_path), json.dumps(said).encode())
        return paths

    def head_store(self):
        # REST main and PR heads live only in this read store. The one-way
        # alternate borrows Git objects; a later Git fetch cannot mistake a REST
        # tip for a complete Git fetch, or negotiate using REST-only history.
        source = self.directory
        self.source_directory = source
        self.directory = str(self.cache / "heads.git")
        obj.git(self.directory, "init", "-q", "--bare", "--template=")
        save(Path(self.directory) / "objects/info/alternates", (source + "/objects\n").encode())


def fill_map(api, queue, out, need, main_ref):
    queue = [line.split() for line in Path(queue).read_text().splitlines() if line.strip()]
    rows = {r[0]: r for r in queue if re.fullmatch(r"[1-9][0-9]*", r[0])}
    missing = Path(out + ".missing")
    pending_lines = missing.read_text().splitlines()
    pending = set(pending_lines)
    heads = {}
    for line in Path(out + ".heads").read_text().splitlines():
        sha, ref = line.split()
        heads[ref.split("/")[2]] = oid(sha)
    if Path(out + ".tagged").exists():
        for line in Path(out + ".tagged").read_text().splitlines():
            heads.pop(line.split()[0], None)  # a shared head is not a fresh REST listing
    try:
        if pending - heads.keys():
            # REST's pull list gives 100 pinned heads per call. Missing/closed rows
            # are never interpreted as nohead, even after the last page.
            for page in range(1, min(10, obj.number("SITE_REST_PULL_PAGES", 4)) + 1):
                pulls = api.get(f"pulls?state=open&base=main&sort=created&direction=asc&per_page=100&page={page}")
                if not isinstance(pulls, list):
                    raise obj.NoAnswer("pull list")
                for pr in pulls:
                    n = str(pr["number"])
                    if n in pending and pr["state"] == "open":
                        heads[n] = oid(pr["head"]["sha"])
                unknown = pending - heads.keys()
                # Once the ascending list has passed the queued numbers, missing
                # rows may have closed. Leave them unread, without scanning all PRs.
                if not unknown or len(pulls) < 100 or max(int(pr["number"]) for pr in pulls) > max(map(int, unknown)):
                    break
    except obj.BAD:
        pass  # a partial page sequence can still supply verified heads
    main = obj.git(api.directory, "rev-parse", "--verify", f"{main_ref}^{{commit}}").decode().strip()
    api.head_store()
    try:
        main = api.main()
    except obj.BAD:
        pass  # the existing Git main is conservative; unknown heads still wait
    got = set()
    results = {}
    # Original queue order, with description-less/claim-relevant batches first.
    later = set(Path(out + ".later").read_text().splitlines()) if Path(out + ".later").exists() else set()
    for n in sorted(rows, key=lambda n: n in later):
        if n not in pending or n not in heads:
            continue
        head = heads[n]
        if head not in results:
            try:
                results[head] = api.paths(main, head)
            except obj.BAD:
                # Including a call/time cap: keep earlier verified batches and
                # finish writing their heads/missing results below.
                results[head] = None
        paths = results[head]
        if paths is None:
            continue
        _, author, *opened = rows[n]
        with open(out, "a") as f:
            for path in paths:
                f.write(f"{path}\t{n}\t{author}\t{' '.join(opened)}\n")
        got.add(n)
    # Preserve the verified heads as well as their paths. Never infer nohead from
    # a REST listing that omitted a queue member (closed or not reached in time).
    with open(out + ".heads", "a") as f:
        for n in rows:
            if n in got:
                f.write(f"{heads[n]}\trefs/pull/{n}/head\n")
    save(missing, "".join(n + "\n" for n in pending_lines if n not in got).encode())
    log(f"map: {len(got)} heads verified; {len(pending - got)} heads unread (held/wait)")


def run(args):
    action, directory, cache, round_id, seconds, *rest = args
    if Path(__file__).resolve().parent.parent.joinpath(".github/site-rest-fallback").read_bytes() != b"on\n":
        return 1
    cache = Path(cache) / "site-rest"
    cache.mkdir(parents=True, exist_ok=True)
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    api = None
    # Serializes reservations AND object/ref installation across overlapping claims.
    with open(cache / "lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            api = Reader(directory, cache, round_id, int(seconds))
            if action == "main":
                if rest:
                    raise obj.NoAnswer("main takes no destination ref")
                api.head_store()
                api.main()
            elif action == "map":
                fill_map(api, *rest)
            elif action == "blocker":
                n, path, ref, *paths_file = rest
                if len(paths_file) > 1:
                    raise obj.NoAnswer("blocker arguments")
                if not re.fullmatch(r"[1-9][0-9]*", n):
                    raise obj.NoAnswer("pull number")
                pr = api.get(f"pulls/{n}")
                if pr["number"] != int(n) or pr["state"] != "open":
                    raise obj.NoAnswer("pull head")
                main = obj.git(directory, "rev-parse", "--verify", f"{ref}^{{commit}}").decode().strip()
                api.head_store()
                paths = api.paths(main, oid(pr["head"]["sha"]))
                if paths_file:
                    # Publish the complete verified list atomically, including
                    # an empty diff, for every later receipt in this map.
                    save(Path(paths_file[0]), "".join(p + "\n" for p in paths).encode())
                print("has" if path in paths else "absent")
            else:
                raise obj.NoAnswer("operation")
        finally:
            if api:
                log(f"{action}: calls={api.made}; window used={api.state.get('used', 0)}/{api.cap}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(run(sys.argv[1:]))
    except obj.BAD + (RecursionError,):
        # API bodies, credentials, curl stderr and exception arguments never logged.
        log("1 requested read incomplete; unread (held/wait)")
        sys.exit(1)
