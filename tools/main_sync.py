#!/usr/bin/env python3
"""The site's index of main (lib/mainindex.ts), the batch job's side: what to send the site so its index goes from the
commit it records (BASE) to main as fetched (COMMIT). tools/site_batch.sh (main_sync) runs it after its fetch of main
and sends each chunk it writes through POST /api/queue {action: "main_sync"}, in order.

  main_sync.py WS COMMIT BASE|- OUTDIR SYNC_ID OBSERVED_AT [EXPECT|-]
      -> OUTDIR/0001.json, 0002.json, ...: the bodies (no token), in order; prints their number.
         BASE "-": a full load (the first chunk begins a new index; EXPECT, the commit the job read as recorded, "-" for
         none, is the site's precondition for it). SYNC_ID: this sync's id (every chunk carries it and its number, seq:
         the site applies a chunk only after the one before it, and answers a chunk already applied "ok" again).
         OBSERVED_AT: when the job observed COMMIT on main (its fetch), ISO UTC: the index's freshness counts from it.
  MAIN_SYNC_DEADLINE (epoch seconds): no fetch of blobs is started after it, none runs past it (the files whose bytes
  are not read by then are sent with normLen null).

The caller makes sure BASE is on COMMIT's first-parent chain (tools/site_batch.sh main_relation). From the trees and
main's first-parent history, as the job's other checks read them (tools/site_batch.sh on_tree): in the job's blob-less
clone, ls-tree and diff-tree on trees fetch nothing; no rename detection (it reads blobs).
  - the files: every regular file (mode 100644/100755, a blob: never a symlink or a submodule) statements/,
    reductions/, proofs/ <id>.lean on COMMIT (tools/site_batch.sh SUB_RE), the same predicate for a full load and a
    delta; a delta is `diff-tree -r --no-renames BASE COMMIT`: files new to the index (added, or a symlink become a
    file) and changed ones are sent (upserts), those that left it removed
  - added_at: the committer time of the first-parent commit that first added the path, oldest in first-parent order
    (as reached_main and added_index in tools/site_batch.sh). In a full load, from the whole history; the paths added
    once and no longer on COMMIT are sent too ("gone": the site keeps their first time, so a path removed and added again
    keeps it). In a delta, a path new to the index gets the first addition in BASE..COMMIT, and the site keeps any
    earlier time it knows for it (held, or removed earlier); a changed path is sent as 1970-01-01T00:00:00Z ("long
    ago"), which the site never uses for a path it holds. One where the history cannot tell (an addition at the shallow
    boundary of a shallow clone, or none found) is long ago too: a time that can only make a file look older, so
    nothing using it ever finds a file filed before its prerequisite that was not.
  - normLen: proofs/ only (the shortest-proof rule; tools/prooflen.py, the file read as batch_check.sh reads it), cached
    by blob id in the clone (oma-normlen.<prooflen.py's hash>.tsv). The blobs not in the clone (a partial clone) are
    found without fetching (rev-list --missing=print) and fetched in batches of MAIN_SYNC_FETCH_BATCH (1000) until
    MAIN_SYNC_DEADLINE; a batch that fails is skipped. A blob that cannot be read (or reads short, or is not a blob)
    is sent with normLen null: the site then refuses nothing on its length. Statements and reductions: null.
Chunks: at most MAX entries (MAIN_SYNC_MAX is 2,000) and BYTES of JSON (the site reads at most 512,000 bytes a call).
"""
import hashlib, io, json, os, re, subprocess, sys, threading, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prooflen  # noqa: E402

SUB_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
DIRS = ["statements", "reductions", "proofs"]
LONG_AGO = "1970-01-01T00:00:00Z"
MAX = int(os.environ.get("MAIN_SYNC_CHUNK", "1500"))
BYTES = int(os.environ.get("MAIN_SYNC_BYTES", "400000"))
FETCH_BATCH = max(1, int(os.environ.get("MAIN_SYNC_FETCH_BATCH", "1000")))
NO_LAZY = {"GIT_NO_LAZY_FETCH": "1"}   # (a missing object is an error, never fetched one by one)


def git(ws, *args, inp=None, env=None, timeout=None):
    return subprocess.run(["git", "-C", ws, *args], input=inp, capture_output=True, check=True, timeout=timeout,
                          env={**os.environ, **(env or {})}).stdout


def iso(epoch):
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(epoch)))


def deadline():
    try: return float(os.environ.get("MAIN_SYNC_DEADLINE", "0")) or None
    except ValueError: return None


def left(end):
    return None if end is None else end - time.time()


def shallow_commits(ws):
    p = git(ws, "rev-parse", "--git-path", "shallow").decode().strip()
    p = p if os.path.isabs(p) else os.path.join(ws, p)
    try:
        with open(p) as f: return {x.strip() for x in f if x.strip()}
    except FileNotFoundError:
        return set()


def member(mode, typ, path):
    """The one predicate of the index: a regular file (a blob, mode 100644 or 100755) at a submission path."""
    return typ == "blob" and mode.startswith("100") and bool(SUB_RE.match(path))


def first_added(ws, rng):
    """{path: (commit, epoch)}: the oldest first-parent commit in rng (a range or a commit) that added each path."""
    out, c, t = {}, None, None
    log = git(ws, "log", "--first-parent", "--diff-merges=first-parent", "--no-renames", "--diff-filter=A", "--name-only",
              "--format=@%H %ct", *rng, "--", *DIRS)
    for line in log.decode("utf-8", "replace").splitlines():
        if line.startswith("@"):
            c, t = line[1:].split(); continue
        if line and c: out[line] = (c, int(t))   # newest first: the last one seen is the oldest
    return out


def files_of(ws, commit):
    """{path: blob} of every file of the index on COMMIT."""
    out = {}
    for line in git(ws, "ls-tree", "-r", "-z", commit, "--", *DIRS).decode("utf-8", "replace").split("\0"):
        if not line: continue
        meta, path = line.split("\t", 1)
        mode, typ, oid = meta.split()
        if member(mode, typ, path): out[path] = oid
    return out


def delta(ws, base, commit):
    """({path: blob} new to the index, {path: blob} changed, [path] removed) from BASE to COMMIT."""
    new, changed, removed = {}, {}, []
    raw = git(ws, "diff-tree", "-r", "-z", "--no-renames", base, commit, "--", *DIRS).decode("utf-8", "replace").split("\0")
    i = 0
    while i + 1 < len(raw):
        meta, path = raw[i], raw[i + 1]; i += 2
        if not meta.startswith(":"): continue
        old_mode, new_mode, _, new_oid, status = meta[1:].split()
        was = member(old_mode, "blob", path) and status[0] != "A"
        now = status[0] != "D" and member(new_mode, "blob", path)
        if now: (changed if was else new)[path] = new_oid
        elif was: removed.append(path)
    return new, changed, removed


def cache_path(ws):
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "prooflen.py"), "rb") as f:
        h = hashlib.sha256(f.read()).hexdigest()[:12]
    d = git(ws, "rev-parse", "--git-dir").decode().strip()
    return os.path.join(d if os.path.isabs(d) else os.path.join(ws, d), f"oma-normlen.{h}.tsv")


def load_cache(path):
    out = {}
    try:
        with open(path) as f:
            for line in f:
                p = line.rstrip("\n").split("\t")
                if len(p) == 2 and SHA_RE.match(p[0]) and p[1].isdigit(): out[p[0]] = int(p[1])
    except OSError:
        pass
    return out


def missing_of(ws, commit):
    """The blobs under COMMIT's proofs/ that are not in the clone, found without fetching any (None: unknown)."""
    try:
        tree = git(ws, "rev-parse", "--verify", "-q", commit + ":proofs", env=NO_LAZY).decode().strip()
    except subprocess.CalledProcessError:
        return set()   # (no proofs/)
    try:
        out = git(ws, "rev-list", "--objects", "--no-object-names", "--missing=print", "--no-walk", tree, env=NO_LAZY)
    except (subprocess.CalledProcessError, OSError):
        return None
    return {x[1:] for x in out.decode().split() if x.startswith("?")}


def read_blobs(ws, want, end):
    """{blob: normLen} of these blobs (all in the clone), each read checked: its id, a blob, its whole size and the
    newline after it; at the first answer that is not that, the reading stops (the rest are left out: null)."""
    out = {}
    if not want: return out
    p = subprocess.Popen(["git", "-C", ws, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL, env={**os.environ, **NO_LAZY})
    def feed():   # (from a thread: written all at once, the two pipes would fill and wait on each other)
        try: p.stdin.write(("\n".join(want) + "\n").encode()); p.stdin.close()
        except (OSError, ValueError): pass
    threading.Thread(target=feed, daemon=True).start()
    try:
        for oid in want:
            if end is not None and time.time() > end: break
            head = p.stdout.readline().split()
            if len(head) != 3 or head[0].decode() != oid or head[1] != b"blob" or not head[2].isdigit(): break
            size = int(head[2])
            data = p.stdout.read(size)
            if len(data) != size or p.stdout.read(1) != b"\n": break
            # as tools/prooflen.py length() reads a file: UTF-8, errors replaced, universal newlines
            text = io.TextIOWrapper(io.BytesIO(data), encoding="utf-8", errors="replace").read()
            out[oid] = len(prooflen.strip(text))
    finally:
        try: p.stdout.close()
        except OSError: pass
        if p.poll() is None: p.kill()
        p.wait()
    return out


def norm_lens(ws, commit, blobs, end=None):
    """{blob: normLen} for these blobs (proofs/ on COMMIT); those that cannot be read in time are left out (null)."""
    want = sorted(set(blobs))
    if not want: return {}
    cpath = cache_path(ws)
    cache = load_cache(cpath)
    out = {b: cache[b] for b in want if b in cache}
    need = [b for b in want if b not in out]
    if not need: return out
    missing = missing_of(ws, commit)
    if missing is None: return out   # (what is in the clone is not known: nothing read, nothing fetched)
    absent = [b for b in need if b in missing]
    try:
        promisor = git(ws, "config", "--get", "remote.origin.promisor", env=None).strip() == b"true"
    except subprocess.CalledProcessError:
        promisor = False   # (unset: not a partial clone)
    if absent and promisor:
        # only the blobs not in the clone, in batches, while there is time (what git does for its own lazy fetches, in one
        # request a batch); a batch that fails is skipped, the others go on
        for i in range(0, len(absent), FETCH_BATCH):
            t = left(end)
            if t is not None and t < 5: break
            try:
                git(ws, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                    "--recurse-submodules=no", "--filter=blob:none", "--stdin", "origin",
                    inp="\n".join(absent[i:i + FETCH_BATCH]).encode() + b"\n", timeout=None if t is None else max(1, t - 2))
            except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
                continue
        missing = missing_of(ws, commit)
        if missing is None: missing = set(absent)
    got = read_blobs(ws, [b for b in need if b not in missing], end)
    out.update(got)
    if got:
        try:
            with open(cpath, "a") as f: f.write("".join(f"{b}\t{n}\n" for b, n in sorted(got.items())))
        except OSError:
            pass
    return out


def plan(ws, commit, base, end=None):
    commit = git(ws, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
    shallow = shallow_commits(ws)
    gone = []
    if base:
        base = git(ws, "rev-parse", "--verify", base + "^{commit}").decode().strip()
        new, changed, removed = delta(ws, base, commit)
        firsts = first_added(ws, [f"{base}..{commit}"]) if new else {}
        files = {**new, **changed}
    else:
        files, removed, changed = files_of(ws, commit), [], {}
        firsts = first_added(ws, [commit])
        for path in sorted(firsts):
            if path in files or not SUB_RE.match(path): continue
            c, t = firsts[path]
            gone.append({"path": path, "addedAt": LONG_AGO if c in shallow else iso(t)})
    lens = norm_lens(ws, commit, [b for p, b in files.items() if p.startswith("proofs/")], end)
    added = []
    for path in sorted(files):
        c, t = firsts.get(path, (None, None))
        if path in changed or c is None or c in shallow: at = LONG_AGO   # (see above: kept by the site / cannot tell)
        else: at = iso(t)
        b = files[path]
        added.append({"path": path, "blob": b, "normLen": lens.get(b) if path.startswith("proofs/") else None, "addedAt": at})
    return commit, base, added, sorted(removed), gone


def chunks(commit, base, added, removed, gone=(), sync_id="", observed_at="", expect=None):
    entries = [("removed", p) for p in removed] + [("added", e) for e in added] + [("gone", g) for g in gone]
    out, cur, size = [], {"removed": [], "added": [], "gone": []}, 0
    for kind, e in entries:
        n = len(json.dumps(e)) + 1
        if cur["removed"] or cur["added"] or cur["gone"]:
            if len(cur["removed"]) + len(cur["added"]) + len(cur["gone"]) >= MAX or size + n > BYTES:
                out.append(cur); cur, size = {"removed": [], "added": [], "gone": []}, 0
        cur[kind].append(e); size += n
    out.append(cur)   # (an empty delta is one empty chunk: it confirms the index as of now)
    bodies = []
    for i, c in enumerate(out):
        b = {"action": "main_sync", "commit": commit, "base": base, "syncId": sync_id, "seq": i + 1, "observedAt": observed_at,
             "added": c["added"], "removed": c["removed"], "reset": base is None and i == 0, "more": i < len(out) - 1}
        if c["gone"]: b["gone"] = c["gone"]
        if base is None and i == 0: b["expect"] = expect
        bodies.append(b)
    return bodies


def main():
    if len(sys.argv) not in (7, 8):
        sys.exit("usage: main_sync.py WS COMMIT BASE|- OUTDIR SYNC_ID OBSERVED_AT [EXPECT|-]")
    ws, commit, base, outdir, sync_id, observed = sys.argv[1:7]
    expect = sys.argv[7] if len(sys.argv) == 8 and sys.argv[7] != "-" else None
    if not re.match(r"^[A-Za-z0-9_-]{8,64}$", sync_id): sys.exit("SYNC_ID: 8 to 64 of A-Z a-z 0-9 _ -")
    if not re.match(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$", observed): sys.exit("OBSERVED_AT: YYYY-MM-DDTHH:MM:SSZ")
    if expect is not None and not SHA_RE.match(expect): sys.exit("EXPECT: 40 hex or -")
    commit, base, added, removed, gone = plan(ws, commit, None if base == "-" else base, deadline())
    bodies = chunks(commit, base, added, removed, gone, sync_id, observed, expect)
    os.makedirs(outdir, exist_ok=True)
    for i, b in enumerate(bodies, 1):
        with open(os.path.join(outdir, f"{i:04d}.json"), "w") as f: json.dump(b, f, separators=(",", ":"))
    print(len(bodies))


if __name__ == "__main__":
    main()
