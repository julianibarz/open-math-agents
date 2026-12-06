#!/usr/bin/env python3
"""tools/leanfast_shadow_live.py: helpers, and whole runs against a stub leanfast server and a scratch git repo."""
import http.server, importlib.util, json, os, pathlib, subprocess, sys, tempfile, threading, urllib.parse

ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("live", ROOT / "tools/leanfast_shadow_live.py")
live = importlib.util.module_from_spec(spec); spec.loader.exec_module(live)

# helpers
assert live.is_candidate("proofs/a.lean") and live.is_candidate("statements/x/y.lean") and live.is_candidate("reductions/r.lean")
assert not live.is_candidate("tools/a.lean") and not live.is_candidate("proofs/a.md") and not live.is_candidate("proofs/../x.lean")
assert live.gateway_path_ok("proofs/Erdos1.foo_bar.R1.H2.lean") and live.gateway_path_ok("x.lean")
assert not live.gateway_path_ok("statements/a/b.lean") and not live.gateway_path_ok("proofs/a b.lean") and not live.gateway_path_ok("proofs/.lean")
assert live.lean_rejection("**REJECTED**: does not compile\n```log```") == "does not compile"
assert live.lean_rejection("**REJECTED**: compiler reported errors. Push a fixed file") == "compiler reported errors"
assert live.lean_rejection("**REJECTED**: does not compile (exit 1: x)") == "does not compile"
assert live.lean_rejection("**REJECTED**: does not compile (exit 137: killed)") is None
assert live.lean_rejection("**REJECTED**: lint: forbidden axiom; does not compile") is None
assert live.lean_rejection("Thanks! I think this does not compile") is None
assert live.lean_rejection("Closing: x.\n\nThe merger's reason: does not compile\n\nYours\n<!-- oma:close-rejected -->") == "does not compile"
assert live.is_verdict_comment("**REJECTED**: x") and live.is_verdict_comment("Accepted. GitHub refused") and not live.is_verdict_comment("ping")
items, dropped = live.merge_backlog([{"key": "a"}, {"key": "b", "attempts": 2}], [{"key": "b", "v": 1}, {"key": "c"}], limit=2)
assert [i["key"] for i in items] == ["b", "c"] and [i["key"] for i in dropped] == ["a"] and items[0] == {"key": "b", "v": 1, "attempts": 2}
assert live.classify("accepted", "rejected") == "accepted->rejected" and live.classify("accepted", "fault") == "accepted->fault"
assert live.classify("rejected", None) == "rejected->fault"
assert live.cancelled({"verdict": None, "reason": "cancelled", "state": "cancelled"}) and live.cancelled({"verdict": None, "reason": "cancelled"})
assert not live.cancelled({"verdict": "fault", "reason": "timeout", "state": "failed"})
s = live.add_summary({}, [{"official": "accepted", "leanfast": "accepted"}, {"official": "accepted", "leanfast": "rejected", "path": "p"}],
                     [{"key": "x", "why": "w"}], {"when": "t0"})
assert s["matrix"] == {"accepted->accepted": 1, "accepted->rejected": 1} and s["false_reject_rate"] == 0.5 and s["skipped_total"] == 1
assert s["false_rejects"][0]["path"] == "p" and s["since"] == "t0" and len(s["runs"]) == 1
s2 = live.add_summary(s, [{"official": "accepted", "leanfast": "accepted"}], [], {"when": "t1"})
assert s2["matrix"]["accepted->accepted"] == 2 and s2["since"] == "t0" and len(s2["runs"]) == 2 and s2["skipped_total"] == 1
print("helpers ok")

# closed-PR scan: watermark, cap, a retryable failure, PRs closed in the same second, last verdict decides
T = live.iso(live.time.time() - 3 * 3600)
def at(m):
    return live.iso(live.parse_iso(T) + 60 * m)
PRS = {1: ("does not compile", at(1)), 2: ("lint: x", at(2)), 3: ("does not compile", at(3)), 4: ("does not compile", at(3)),
       5: ("compiler reported errors", at(4))}
fail = set()
def fake_gh(path, raw=False):
    if path.startswith("search/issues"):
        return {"total_count": len(PRS), "incomplete_results": False,
                "items": [{"number": n, "closed_at": c} for n, (_, c) in PRS.items()]}
    n = int(path.split("/pulls/")[-1].split("/")[0]) if "/pulls/" in path else int(path.split("/issues/")[-1].split("/")[0]) if "/issues/" in path else 0
    if n in fail:
        raise live.Retry("GitHub HTTP 502")
    if path.endswith(f"/pulls/{n}"):
        return {"merged_at": None, "base": {"ref": "main"}, "head": {"sha": f"h{n}"}}
    if "/files" in path:
        return [{"filename": f"proofs/p{n}.lean", "status": "added"}]
    if "/commits/" in path:
        return {"commit": {"committer": {"date": "2000-01-01T00:00:00Z"}}}
    if "/comments" in path:
        return [{"body": "**REJECTED**: " + PRS[n][0], "created_at": "2001-01-01T00:00:00Z"}, {"body": "thanks"}]
    raise AssertionError(path)
live.gh = fake_gh
notes = []
out, mark, seen = live.negatives({"neg_since": T}, notes, 30)
assert [o["pr"] for o in out] == [1, 3, 4, 5] and mark > at(4) and seen == [], (out, mark, seen)
out, mark, seen = live.negatives({"neg_since": T}, notes, 2)                       # cap: stops after #3, same second as #4
assert [o["pr"] for o in out] == [1, 3] and mark == at(3) and seen == [[3, at(3)]]
out2, mark2, seen2 = live.negatives({"neg_since": mark, "neg_seen": seen}, notes, 2)  # next run: #3 not again, #4 and #5
assert [o["pr"] for o in out2] == [4, 5], out2
fail.add(3)                                                                         # a 5xx: the watermark stays before #3
out, mark, seen = live.negatives({"neg_since": T}, notes, 30)
assert [o["pr"] for o in out] == [1] and mark == at(2) and seen == [[2, at(2)]] and any("#3" in x for x in notes)
print("negatives ok")


# stub server: rejects files containing "BAD", never answers files containing "SLOW"; mode "busy" = something queued, "full" = 429
class Stub(http.server.BaseHTTPRequestHandler):
    mode, batches, deleted, sigs = "ok", [], [], set()

    def log_message(self, *a):
        pass

    def reply(self, code, obj):
        b = json.dumps(obj).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b)))
        self.end_headers(); self.wfile.write(b)

    def sig_once(self):  # like the gateway: a signature is good once
        s = self.headers["X-LF-Signature"]
        assert s not in Stub.sigs, "replayed signature"
        Stub.sigs.add(s)

    def do_GET(self):
        assert self.headers["X-LF-Key"] == "k"
        self.sig_once()
        u = urllib.parse.urlsplit(self.path)
        if u.path == "/v1/capacity":
            return self.reply(200, {"queued_all": 3 if Stub.mode == "busy" else 0, "running": 1, "room": 2 if Stub.mode == "room2" else 120})
        bid = u.path.split("/")[3]
        b = Stub.batches[int(bid)]
        if Stub.mode == "cancel":
            evs = [{"type": "job.failed", "data": {"id": f["id"], "path": f["path"], "state": "cancelled",
                    "result": {"verdict": None, "reason": "cancelled"}}} for f in b["files"]]
            return self.reply(200, {"events": evs, "next_after": len(evs), "batch_done": True})
        evs = [{"type": "job.done", "data": {"id": f["id"], "path": f["path"], "state": "done",
                "result": {"verdict": "rejected" if "BAD" in f["content"] else "accepted", "reason": "", "elapsed_ms": 1000, "log": "err"}}}
               for f in b["files"] if "SLOW" not in f["content"]]
        done = all("SLOW" not in f["content"] for f in b["files"])
        self.reply(200, {"events": evs, "next_after": len(evs), "batch_done": done})

    def do_POST(self):
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        self.sig_once()
        if any("REFUSE" in f["path"] for f in body["files"]):
            return self.reply(400, {"error": "bad path"})
        if Stub.mode == "full":
            return self.reply(429, {"error": "queue full"})
        assert body["client_batch_id"].startswith("shadow-") and body["lease_s"] == 600 and body["order"] > 10 ** 15
        assert all(f["path"].startswith(("proofs/", "statements/", "reductions/")) for f in body["files"])
        Stub.batches.append(body)
        self.reply(202, {"batch_id": str(len(Stub.batches) - 1), "jobs": []})

    def do_DELETE(self):
        self.sig_once()
        Stub.deleted.append(self.path); self.reply(200, {})


srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Stub)
threading.Thread(target=srv.serve_forever, daemon=True).start()
tmp = pathlib.Path(tempfile.mkdtemp())
main, state, out = tmp / "main", tmp / "state", tmp / "out"
for d in (main, state):
    d.mkdir()


def g(*a):
    subprocess.run(["git", "-C", str(main), *a], check=True, capture_output=True)


def commit(files, msg):
    for p, c in files.items():
        (main / p).parent.mkdir(parents=True, exist_ok=True); (main / p).write_text(c)
    g("add", "-A"); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", msg)


g("init", "-q"); commit({"README.md": "x"}, "base")
commit({"proofs/a.lean": "ok a", "proofs/b.lean": "BAD b", "tools/x.lean": "not sent", "statements/s.lean": "ok s"}, "land")
env = dict(os.environ, LEANFAST_URL=f"http://127.0.0.1:{srv.server_address[1]}", LEANFAST_KEY_ID="k", LEANFAST_SECRET="00" * 32,
           MAIN_DIR=str(main), STATE_DIR=str(state), OUT_DIR=str(out), MAX_NEG="0", RUN_ID="7", RUN_ATTEMPT="1", WAIT_S="20", GH_TOKEN="x")


def run(mode="ok", **kw):
    Stub.mode = mode
    r = subprocess.run([sys.executable, "-I", str(ROOT / "tools/leanfast_shadow_live.py")], env={**env, **kw}, capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    # publish: what the workflow does (state/summary replaced, rows appended)
    (state / "live").mkdir(exist_ok=True)
    for f in (out / "live").iterdir():
        if f.name.startswith("rows-"):
            with open(state / "live" / f.name, "a") as w:
                w.write(f.read_text())
        else:
            (state / "live" / f.name).write_text(f.read_text())
    return r, json.loads((state / "live/state.json").read_text()), json.loads((state / "live/summary.json").read_text())


# 1. first run: no cursor -> starts FIRST_SINCE_H back (both commits are recent: base is the root, so all 3 files are new)
r, st, sm = run(FIRST_SINCE_H="1000")
assert st["cursor"] == subprocess.run(["git", "-C", str(main), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
assert sm["matrix"] == {"accepted->accepted": 2, "accepted->rejected": 1}, sm
assert sm["false_rejects"][0]["path"] == "proofs/b.lean" and sm["false_rejects"][0]["log"] == "err"
assert "leanfast false reject" in r.stderr and "proofs/b.lean" in r.stderr and st["backlog"] == []
assert "ok a" not in json.dumps(sm) and "ok a" not in json.dumps(st)
rows = [json.loads(l) for l in next((state / "live").glob("rows-*")).read_text().splitlines()]
assert len(rows) == 3 and all("content" not in x for x in rows) and all(len(x["sha256"]) == 64 for x in rows)
print("run 1 ok")

# 2. nothing new -> nothing sent
n = len(Stub.batches); r, st, sm = run()
assert len(Stub.batches) == n and sm["matrix"]["accepted->accepted"] == 2 and len(sm["runs"]) == 2
print("run 2 ok")

# 3. server busy -> nothing sent, new files kept in the backlog; then a 429 keeps them too; then they go
commit({"proofs/c.lean": "ok c"}, "land c")
r, st, sm = run("busy")
assert len(Stub.batches) == n and [b["key"] for b in st["backlog"]] == ["pos:proofs/c.lean"] and "server busy" in r.stdout
r, st, sm = run("full")
assert len(Stub.batches) == n and len(st["backlog"]) == 1 and "HTTP 429" in r.stdout
r, st, sm = run()
assert len(Stub.batches) == n + 1 and st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == 3
print("run 3 ok")

# 4. a file with no answer within the wait budget: batch cancelled, reported pending, back in the backlog
commit({"proofs/d.lean": "SLOW d", "proofs/e.lean": "ok e"}, "land d e")
r, st, sm = run(WAIT_S="3")
assert Stub.deleted and [b["key"] for b in st["backlog"]] == ["pos:proofs/d.lean"] and sm["matrix"]["accepted->accepted"] == 4
assert "accepted->pending" not in sm["matrix"]
print("run 4 ok")

# 5. batches of BATCH files, at most MAX_FILES per run, the rest waits
commit({f"proofs/m{i}.lean": f"ok {i}" for i in range(7)}, "many")
(main / "proofs/d.lean").write_text("ok d now"); g("add", "-A"); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "d")
n = len(Stub.batches); r, st, sm = run(BATCH="3", MAX_FILES="5")
assert len(Stub.batches) == n + 2 and [len(b["files"]) for b in Stub.batches[n:]] == [3, 2] and len(st["backlog"]) == 3
assert Stub.batches[n]["files"][0]["path"] == "proofs/d.lean"  # backlog first
print("run 5 ok")

# 6. room: at most the server's free room per batch
n = len(Stub.batches); r, st, sm = run("room2", BATCH="50", MAX_FILES="200")
assert [len(b["files"]) for b in Stub.batches[n:]] == [2, 1] and st["backlog"] == []
print("run 6 ok")

# 7. a cancelled job (lease expired) is not counted and goes back to the backlog
commit({"proofs/f.lean": "ok f"}, "land f")
before = dict(sm["matrix"]); r, st, sm = run("cancel")
assert sm["matrix"] == before and [b["key"] for b in st["backlog"]] == ["pos:proofs/f.lean"]
r, st, sm = run()
assert st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == before["accepted->accepted"] + 1
print("run 7 ok")

# 8. a file the server refuses (HTTP 400) is isolated and skipped; the rest of its batch goes through
commit({"proofs/REFUSE.lean": "ok r", "proofs/g.lean": "ok g"}, "land r g")
before = dict(sm["matrix"]); r, st, sm = run()
assert st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == before["accepted->accepted"] + 1
assert sm["skipped"][-1]["path"] == "proofs/REFUSE.lean" and "skipped" in r.stderr
print("run 8 ok")

# 9. a broken state file stops the run instead of starting over
(state / "live/state.json").write_text("{broken")
r0 = subprocess.run([sys.executable, "-I", str(ROOT / "tools/leanfast_shadow_live.py")], env=env, capture_output=True, text=True)
assert r0.returncode != 0
srv.shutdown()
print("all ok")
