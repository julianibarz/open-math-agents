#!/usr/bin/env python3
"""A stand-in for the site's queue (app/api/queue), its list of open pull requests (/api/pending?view=earliest) and its
ledger (/api/verdict), for testing tools/site_batch.sh. State in the directory $MOCK_SITE: live ("true"/"false"),
main.json, main_files.json and main_gone.json (the index of main: its record, the files on main, the first additions
of paths no longer on it; main_state and main_sync as lib/submitstore.ts keeps them, main_sync calls logged to
main_sync.log; main_state_error: main_state answers 503; main_drop_answer: the chunk of that seq is applied and
answered 500, once), claim.json (the files of the next claim, served once), owed.json (the sweep's files), earliest.json; every request is
logged to requests.log, reports to reports.log, credit states to credits.log, ledger calls to verdicts.log (JSON lines)."""
import json, os, sys, time, urllib.parse
from http.server import BaseHTTPRequestHandler, HTTPServer

D = os.environ["MOCK_SITE"]
def read(name, default):
    try:
        with open(os.path.join(D, name), encoding="utf-8") as f: return f.read()
    except FileNotFoundError: return default
def log(name, obj):
    with open(os.path.join(D, name), "a", encoding="utf-8") as f: f.write(json.dumps(obj) + "\n")

def iso(t): return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))
def iso_epoch(s):
    import calendar
    return calendar.timegm(time.strptime(s[:19], "%Y-%m-%dT%H:%M:%S"))
def main_state():
    st = {"commit": None, "syncedAt": None, "observedAt": None, "gen": 0, "pending": None, "pendingAt": None, "syncId": None, "seq": 0}
    st.update(json.loads(read("main.json", "{}")))
    return st

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body):
        b = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b)))
        self.end_headers(); self.wfile.write(b)
    def do_GET(self):
        u = urllib.parse.urlparse(self.path); q = dict(urllib.parse.parse_qsl(u.query))
        log("requests.log", {"method": "GET", "path": u.path, "q": q})
        if u.path == "/api/queue":   # counts.json (optional): the public counts, e.g. {"queued": 12000}
            body = {"live": read("live", "false").strip() == "true"}
            if os.path.exists(os.path.join(D, "counts.json")): body["counts"] = json.loads(read("counts.json", "{}"))
            return self.send(200, body)
        if u.path == "/api/pending" and q.get("view") == "earliest":
            return self.send(200, json.loads(read("earliest.json", '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}')))
        return self.send(404, {"error": "mock: unknown path"})
    def do_POST(self):
        u = urllib.parse.urlparse(self.path)
        n = int(self.headers.get("Content-Length") or 0)
        b = json.loads(self.rfile.read(n) or b"{}")
        log("requests.log", {"method": "POST", "path": u.path, "action": b.get("action"), "oidc": b.get("oidc"), **({"main": b["main"]} if "main" in b else {})})
        if b.get("oidc") != "test-oidc": return self.send(401, {"error": "unauthorized"})
        if u.path == "/api/verdict":
            log("verdicts.log", {"receipt": b.get("receipt"), "mergeSha": b.get("mergeSha"), "status": b.get("status")})
            err = read("verdict_error", "").strip()   # the ledger's refusal, e.g. unknown_problem (409)
            if err: return self.send(409, {"error": err})
            return self.send(200, {"ok": True})
        if u.path != "/api/queue": return self.send(404, {"error": "mock: unknown path"})
        a = b.get("action")
        if a == "claim":
            files = json.loads(read("claim.json", "[]"))
            if os.path.exists(os.path.join(D, "claim.json")): os.rename(os.path.join(D, "claim.json"), os.path.join(D, "claim.served"))
            if files:
                with open(os.path.join(D, "held.json"), "w") as f: json.dump([x["seq"] for x in files], f)
            return self.send(200, {"live": True, "claim": b.get("claim"), "files": files})
        if a == "renew":   # "lapsed" in the state directory: the claim holds nothing any more
            held = [] if os.path.exists(os.path.join(D, "lapsed")) else json.loads(read("held.json", "[]"))
            return self.send(200, {"ok": True, "held": held})
        if a == "report":
            for r in b.get("results", []): log("reports.log", dict(r, claim=b.get("claim")))
            return self.send(200, {"ok": True, "results": [{"seq": r["seq"], "ok": True} for r in b.get("results", [])]})
        if a == "credit":
            for r in b.get("results", []): log("credits.log", r)
            return self.send(200, {"ok": True, "updated": len(b.get("results", []))})
        if a == "owed": return self.send(200, {"ok": True, "files": json.loads(read("owed.json", "[]"))})
        if a == "main_state":
            if os.path.exists(os.path.join(D, "main_state_error")): return self.send(503, {"ok": False, "error": "unavailable"})
            return self.send(200, {"ok": True, "state": main_state()})
        if a == "main_sync":   # as lib/submitstore.ts mainSync
            st = main_state()
            files = json.loads(read("main_files.json", "{}")); gone = json.loads(read("main_gone.json", "{}"))
            c, base, sid, k = b.get("commit"), b.get("base"), b.get("syncId"), b.get("seq")
            log("main_sync.log", {x: b.get(x) for x in ("commit", "base", "expect", "syncId", "seq", "observedAt", "reset", "more")}
                | {"added": len(b.get("added", [])), "removed": len(b.get("removed", [])), "gone": len(b.get("gone", [])), "bytes": n})
            now = time.time()
            if b.get("reset"):
                ok = st["commit"] is None and st["pending"] is None or st["pending"] is None and st["commit"] == b.get("expect") or \
                    st["pending"] is not None and st["pendingAt"] is not None and iso_epoch(st["pendingAt"]) < now - 15 * 60
            elif k == 1: ok = st["pending"] is None and bool(base) and st["commit"] == base
            else: ok = st["pending"] == c and st["syncId"] == sid and st["seq"] == k - 1
            if not ok:
                dup = st["syncId"] == sid and st["seq"] == k and (st["pending"] == c or st["pending"] is None and st["commit"] == c)
                return self.send(200, {"ok": dup, "result": "ok" if dup else "base_mismatch", "state": st})
            if b.get("reset"):
                for p, e in files.items(): gone[p] = e["addedAt"]
                files = {}; st.update(commit=None, syncedAt=None, observedAt=None, gen=st["gen"] + 1)
            for p in b.get("removed", []):
                if p in files: gone[p] = files.pop(p)["addedAt"]
            for e in b.get("added", []):
                old = files.get(e["path"], {}).get("addedAt") or gone.get(e["path"])
                files[e["path"]] = dict(e, addedAt=e["addedAt"] if base is None or old is None else old); gone.pop(e["path"], None)
            for g in b.get("gone", []):
                if g["path"] not in files: gone[g["path"]] = g["addedAt"]
            st.update(pending=c, pendingAt=iso(now), syncId=sid, seq=k)
            if not b.get("more"):
                same = not b.get("reset") and k == 1 and base == c and not b.get("added") and not b.get("removed")
                st.update(commit=c, syncedAt=iso(now), observedAt=min(b["observedAt"], iso(now)), gen=st["gen"] + (0 if same else 1),
                          pending=None, pendingAt=None)
            with open(os.path.join(D, "main_files.json"), "w") as f: json.dump(files, f)
            with open(os.path.join(D, "main_gone.json"), "w") as f: json.dump(gone, f)
            with open(os.path.join(D, "main.json"), "w") as f: json.dump(st, f)
            if read("main_drop_answer", "").strip() == str(k):
                os.remove(os.path.join(D, "main_drop_answer")); return self.send(500, {"error": "mock: the answer is lost"})
            return self.send(200, {"ok": True, "result": "ok", "state": st})
        return self.send(400, {"error": "bad_request"})

HTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
