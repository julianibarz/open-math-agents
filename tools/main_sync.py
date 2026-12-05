#!/usr/bin/env python3
"""The site's index of main (lib/mainindex.ts), the batch job's side: what to send the site so its index goes from the
commit it records (BASE) to main as fetched (COMMIT). tools/site_batch.sh runs it after each fetch of main and sends
each chunk it writes through POST /api/queue {action: "main_sync"} (its queue_api), in order.

  main_sync.py WS COMMIT BASE|- OUTDIR    -> OUTDIR/0001.json, 0002.json, ...: the bodies (no token), in order; prints
                                             their number. BASE "-": a full load (the first chunk empties the index)

From the trees and main's first-parent history, as the job's other checks read them (tools/site_batch.sh on_tree): in
the job's blob-less clone, ls-tree and diff-tree on trees fetch nothing; no rename detection (it reads blobs).
  - the files: every statements/, reductions/, proofs/ <id>.lean on COMMIT (tools/site_batch.sh SUB_RE); a delta is
    `diff-tree -r --no-renames BASE COMMIT`: added or changed files are sent (upserts), deleted ones removed
  - added_at: the committer time of the first-parent commit that first added the path (as reached_main and added_index
    in tools/site_batch.sh: oldest first). One where the history cannot tell (an addition at the shallow boundary of a
    shallow clone, or none found) is sent as 1970-01-01T00:00:00Z, "long ago": a time that can only make a file look
    older, so nothing using it ever finds a file filed before its prerequisite that was not. A changed file (a shorter
    proof replacing one) is sent with COMMIT's time and the site keeps the earlier added_at it holds.
  - normLen: proofs/ only (the shortest-proof rule; tools/prooflen.py, the file read as batch_check.sh reads it). Their
    blobs are fetched in ONE request first (a partial clone would otherwise fetch them one at a time); if that fails,
    or a blob cannot be read, normLen is null: the site then refuses nothing on length. Statements and reductions: null.
Chunks: at most MAX entries (MAIN_SYNC_MAX is 2,000) and BYTES of JSON (the site reads at most 512,000 bytes a call).
"""
import io, json, os, re, subprocess, sys, threading, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prooflen  # noqa: E402

SUB_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$")
DIRS = ["statements", "reductions", "proofs"]
LONG_AGO = "1970-01-01T00:00:00Z"
MAX = int(os.environ.get("MAIN_SYNC_CHUNK", "1500"))
BYTES = int(os.environ.get("MAIN_SYNC_BYTES", "400000"))


def git(ws, *args, inp=None, env=None):
    return subprocess.run(["git", "-C", ws, *args], input=inp, capture_output=True, check=True,
                          env={**os.environ, **(env or {})}).stdout


def iso(epoch):
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(epoch)))


def shallow_commits(ws):
    p = git(ws, "rev-parse", "--git-path", "shallow").decode().strip()
    p = p if os.path.isabs(p) else os.path.join(ws, p)
    try:
        with open(p) as f: return {x.strip() for x in f if x.strip()}
    except FileNotFoundError:
        return set()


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
    """{path: blob} of every submission path on COMMIT."""
    out = {}
    for line in git(ws, "ls-tree", "-r", "-z", commit, "--", *DIRS).decode("utf-8", "replace").split("\0"):
        if not line: continue
        meta, path = line.split("\t", 1)
        _, typ, oid = meta.split()
        if typ == "blob" and SUB_RE.match(path): out[path] = oid
    return out


def delta(ws, base, commit):
    """({path: blob} added or changed, [path] removed) from BASE to COMMIT."""
    added, removed = {}, []
    raw = git(ws, "diff-tree", "-r", "-z", "--no-renames", base, commit, "--", *DIRS).decode("utf-8", "replace").split("\0")
    i = 0
    while i + 1 < len(raw):
        meta, path = raw[i], raw[i + 1]; i += 2
        if not meta.startswith(":"): continue
        _, new_mode, _, new_oid, status = meta[1:].split()
        if not SUB_RE.match(path): continue
        if status == "D" or new_mode == "000000" or not new_mode.startswith("100"): removed.append(path)
        else: added[path] = new_oid
    return added, removed


def norm_lens(ws, blobs):
    """{blob: normLen} for these blobs; those that cannot be read are left out (null)."""
    if not blobs: return {}
    want = sorted(set(blobs))
    try:   # one request for all of them in a partial clone (what git does for its own lazy fetches)
        if git(ws, "config", "--get", "remote.origin.promisor").strip() == b"true":
            git(ws, "-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                "--recurse-submodules=no", "--filter=blob:none", "--stdin", "origin", inp="\n".join(want).encode() + b"\n")
    except (subprocess.CalledProcessError, OSError):
        return {}
    out = {}
    # (GIT_NO_LAZY_FETCH: a blob still missing is "missing", never fetched one by one; older git ignores it)
    p = subprocess.Popen(["git", "-C", ws, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL, env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
    def feed():   # (from a thread: written all at once, the two pipes would fill and wait on each other)
        try: p.stdin.write(("\n".join(want) + "\n").encode()); p.stdin.close()
        except OSError: pass
    threading.Thread(target=feed, daemon=True).start()
    for oid in want:
        head = p.stdout.readline().split()
        if len(head) != 3 or head[1] != b"blob":
            if len(head) < 2: break
            continue   # "<oid> missing"
        data = p.stdout.read(int(head[2])); p.stdout.read(1)
        # as tools/prooflen.py length() reads a file: UTF-8, errors replaced, universal newlines
        text = io.TextIOWrapper(io.BytesIO(data), encoding="utf-8", errors="replace").read()
        out[oid] = len(prooflen.strip(text))
    p.wait()
    return out


def plan(ws, commit, base):
    commit = git(ws, "rev-parse", "--verify", commit + "^{commit}").decode().strip()
    ctime = int(git(ws, "log", "-1", "--format=%ct", commit).decode().strip())
    shallow = shallow_commits(ws)
    if base:
        base = git(ws, "rev-parse", "--verify", base + "^{commit}").decode().strip()
        files, removed = delta(ws, base, commit)
        firsts = first_added(ws, [f"{base}..{commit}"]) if files else {}
    else:
        files, removed = files_of(ws, commit), []
        firsts = first_added(ws, [commit])
    lens = norm_lens(ws, [b for p, b in files.items() if p.startswith("proofs/")])
    added = []
    for path in sorted(files):
        c, t = firsts.get(path, (None, None))
        if base and c is None: at = iso(ctime)               # changed, not added: the site keeps its earlier time
        elif c is None or c in shallow: at = LONG_AGO        # the history cannot tell: long ago (see above)
        else: at = iso(t)
        b = files[path]
        added.append({"path": path, "blob": b, "normLen": lens.get(b) if path.startswith("proofs/") else None, "addedAt": at})
    return commit, base, added, sorted(removed)


def chunks(commit, base, added, removed):
    entries = [("removed", p) for p in removed] + [("added", e) for e in added]
    out, cur, size = [], {"removed": [], "added": []}, 0
    for kind, e in entries:
        n = len(json.dumps(e)) + 1
        if cur["removed"] or cur["added"]:
            if len(cur["removed"]) + len(cur["added"]) >= MAX or size + n > BYTES:
                out.append(cur); cur, size = {"removed": [], "added": []}, 0
        cur[kind].append(e); size += n
    out.append(cur)   # (an empty delta is one empty chunk: it confirms the index as of now)
    bodies = []
    for i, c in enumerate(out):
        bodies.append({"action": "main_sync", "commit": commit, "base": base, "added": c["added"], "removed": c["removed"],
                       "reset": base is None and i == 0, "more": i < len(out) - 1})
    return bodies


def main():
    if len(sys.argv) != 5:
        sys.exit("usage: main_sync.py WS COMMIT BASE|- OUTDIR")
    ws, commit, base, outdir = sys.argv[1:]
    commit, base, added, removed = plan(ws, commit, None if base == "-" else base)
    bodies = chunks(commit, base, added, removed)
    os.makedirs(outdir, exist_ok=True)
    for i, b in enumerate(bodies, 1):
        with open(os.path.join(outdir, f"{i:04d}.json"), "w") as f: json.dump(b, f, separators=(",", ":"))
    print(len(bodies))


if __name__ == "__main__":
    main()
