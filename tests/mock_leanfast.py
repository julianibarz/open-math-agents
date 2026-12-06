#!/usr/bin/env python3
"""A stand-in for the checking server's API (lts-api: /v1/capacity, POST /v1/batches, GET /v1/batches/{id}/events,
POST /v1/batches/{id}/renew, DELETE /v1/batches/{id}) for testing tools/site_batch.sh's remote path. Requests must carry
a valid signature (tools/leanfast.py: HMAC-SHA256 with the hex-decoded MOCK_LF_SECRET). State in $MOCK_LF: room (the
capacity's room, default 120), full (429 for every POST while it exists; "n" in it: only the next n POSTs), env (the
env_commit to answer with, default the oma_commit sent), delay (seconds before a "straggler" file's result, default 6).
Verdicts by content: rejectme -> rejected (a Lean error line in the log), slowpoke -> fault timed_out, flaky -> fault,
lintbad -> fault "lint: ...", anything else accepted. Logs (JSON lines): posts.log (each POST's fields, files without
content), calls.log (method and path of every request)."""
import hashlib, hmac, json, os, sys, threading, time, urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

D = os.environ["MOCK_LF"]
KEY = bytes.fromhex(os.environ["MOCK_LF_SECRET"])
LOCK = threading.Lock()
BATCHES, BY_CLIENT = {}, {}
SEQ = [0]


def read(name, default=""):
    try:
        with open(os.path.join(D, name), encoding="utf-8") as f:
            return f.read().strip()
    except FileNotFoundError:
        return default


def log(name, obj):
    with open(os.path.join(D, name), "a", encoding="utf-8") as f:
        f.write(json.dumps(obj) + "\n")


def result(content, commit):
    env = read("env") or commit
    if "rejectme" in content:
        return {"verdict": "rejected", "reason": "Lean error", "log": "Main.lean:3:1: error: unknown identifier 'foo'\n", "env_commit": env}
    if "slowpoke" in content:
        return {"verdict": "fault", "reason": "timeout: Lean over 1780 s", "timed_out": True, "timeout_s": 1780, "timeout_phase": "lean", "env_commit": env}
    if "flaky" in content:
        return {"verdict": "fault", "reason": "leanfast: server crash", "env_commit": env}
    if "lintbad" in content:
        return {"verdict": "fault", "reason": "lint: banned token", "env_commit": env}
    return {"verdict": "accepted", "reason": "compiles", "env_commit": env}


class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send(self, code, body, headers=None):
        b = json.dumps(body).encode()
        self.send_response(code)
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b)))
        self.end_headers()
        self.wfile.write(b)

    def auth(self, body):
        ts, sig = self.headers.get("X-LF-Timestamp", ""), self.headers.get("X-LF-Signature", "")
        msg = f"{ts}.{self.command}.{self.path}.{hashlib.sha256(body).hexdigest()}".encode()
        ok = self.headers.get("X-LF-Key") == "test-key" and hmac.compare_digest(hmac.new(KEY, msg, hashlib.sha256).hexdigest(), sig)
        log("calls.log", {"method": self.command, "path": self.path, "auth": ok})
        if not ok:
            self.send(401, {"error": "bad signature"})
        return ok

    def body(self):
        n = int(self.headers.get("Content-Length") or 0)
        return self.rfile.read(n) if n else b""

    def do_GET(self):
        if not self.auth(b""):
            return
        u = urllib.parse.urlparse(self.path)
        q = dict(urllib.parse.parse_qsl(u.query))
        if u.path == "/v1/capacity":
            room = int(read("room", "120"))
            return self.send(200, {"workers": 10, "running": 0, "queued": 0, "queued_all": 120 - room, "free_slots": 10,
                                   "room": room, "limit_queued_all": 120, "oldest_queued_order": None, "recent": {"n": 0}})
        parts = u.path.split("/")
        if len(parts) == 5 and parts[1:3] == ["v1", "batches"] and parts[4] == "events":
            bid, after, wait = parts[3], int(q.get("after", 0)), min(int(q.get("wait", 0)), 2)
            end = time.time() + wait
            while True:
                with LOCK:
                    b = BATCHES.get(bid)
                    if not b:
                        return self.send(404, {"error": "no such batch"})
                    now = time.time()
                    for j in b["jobs"]:
                        if j["seq"] is None and j["ready"] <= now:
                            SEQ[0] += 1
                            j["seq"] = SEQ[0]
                    evs = [{"event_id": j["seq"], "type": "job.done" if j["result"]["verdict"] in ("accepted", "rejected") else "job.failed",
                            "batch_id": bid, "data": {"job_id": j["job_id"], "id": j["id"], "path": j["path"],
                                                      "result": dict(j["result"], attempt=1)}}
                           for j in sorted(b["jobs"], key=lambda j: j["seq"] or 0) if j["seq"] is not None and j["seq"] > after]
                    done = all(j["seq"] is not None for j in b["jobs"])
                if evs or done or time.time() >= end:
                    nxt = evs[-1]["event_id"] if evs else after
                    return self.send(200, {"events": evs, "next_after": nxt, "batch_done": done})
                time.sleep(0.1)
        return self.send(404, {"error": "mock: unknown path"})

    def do_POST(self):
        raw = self.body()
        if not self.auth(raw):
            return
        u = urllib.parse.urlparse(self.path)
        if u.path.endswith("/renew"):
            return self.send(200, {"batch_id": u.path.split("/")[3], "lease_until": int(time.time()) + 900})
        if u.path != "/v1/batches":
            return self.send(404, {"error": "mock: unknown path"})
        b = json.loads(raw)
        log("posts.log", {k: v for k, v in b.items() if k != "files"} | {"files": [{k: v for k, v in f.items() if k != "content"} for f in b["files"]]})
        full = read("full", None)
        if full is not None:
            if full.isdigit():
                n = int(full)
                if n <= 1:
                    os.remove(os.path.join(D, "full"))
                else:
                    open(os.path.join(D, "full"), "w").write(str(n - 1))
            return self.send(429, {"error": "queue full", "queued_all": 120, "limit": 120, "retry_after_s": 1}, {"Retry-After": "1"})
        with LOCK:
            cb = b.get("client_batch_id")
            if cb and cb in BY_CLIENT:
                old = BATCHES[BY_CLIENT[cb]]
                return self.send(200, {"batch_id": old["id"], "jobs": [], "duplicate": True})
            bid = "b_%d" % (len(BATCHES) + 1)
            delay = float(read("delay", "6"))
            jobs = [{"job_id": "j_%s_%d" % (bid, n), "id": f.get("id"), "path": f["path"], "seq": None,
                     "ready": time.time() + (delay if "straggler" in f["content"] else 0.2),
                     "result": result(f["content"], b.get("oma_commit", ""))} for n, f in enumerate(b["files"])]
            BATCHES[bid] = {"id": bid, "jobs": jobs}
            if cb:
                BY_CLIENT[cb] = bid
        return self.send(202, {"batch_id": bid, "jobs": [{"id": j["id"], "job_id": j["job_id"], "path": j["path"]} for j in jobs]})

    def do_DELETE(self):
        if not self.auth(b""):
            return
        return self.send(202, {"cancelled": True})


ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
