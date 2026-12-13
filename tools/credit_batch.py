"""Opt-in verdict batch transport. JSONL input: {id, item}; output: {id, status, body, state}.

Only a valid indexed item answer can acknowledge credit. Transport/envelope errors,
missing indexes and malformed answers remain owed. No third-party dependencies.
"""
import json
import os
from pathlib import Path
import subprocess
import sys

FINAL = frozenset(("unknown_problem", "unknown_step", "unknown_target", "bad_reduction",
                   "too_many_reductions", "not_a_single_new_file", "not_a_proof", "hyps_out_of_range", "bad_request"))
# Keep lib/creditbatch.ts MAX_CREDIT_BATCH_ITEMS in sync (subrequest budget in CHANGES.md).
MAX_ITEMS = 30


def state(status, body):
    if 200 <= status < 300 and body.get("ok") is True:
        return "ok"
    if status < 500 and status not in (401, 403, 408, 429) and body.get("error") in FINAL:
        return "refused"
    return "owed"


def token():
    existing = os.environ.get("CREDIT_BATCH_OIDC") or os.environ.get("SITE_OIDC")
    if existing:
        return existing
    url = os.environ.get("ACTIONS_ID_TOKEN_REQUEST_URL")
    if not url:
        return ""
    result = subprocess.run(["curl", "-fsS", "-m", "30", "-H",
                             "Authorization: bearer " + os.environ.get("ACTIONS_ID_TOKEN_REQUEST_TOKEN", ""),
                             url + "&audience=lefttosolve.com"], capture_output=True, check=True, timeout=35)
    return json.loads(result.stdout).get("value", "")


def post(items):
    # A new token for every HTTP chunk; a long drain must not reuse an expired Actions token.
    payload = json.dumps({"oidc": token(), "items": items}).encode()
    site = os.environ.get("OMA_SITE", "https://lefttosolve.com").rstrip("/")
    seconds = 15 if len(items) == 1 else min(420, 60 + len(items))
    # Keep HTTP error bodies: batch_disabled is the only envelope authorizing a single-call fallback.
    result = subprocess.run(["curl", "-sS", "-m", str(seconds), "-X", "POST", site + "/api/verdict/batch",
                             "-H", "Content-Type: application/json", "--data-binary", "@-",
                             "--write-out", "\n%{http_code}"],
                            input=payload, capture_output=True, check=True, timeout=seconds + 5)
    raw, status = result.stdout.rsplit(b"\n", 1)
    response = json.loads(raw)
    if int(status) != 200 and not (int(status) == 503 and response.get("error") == "batch_disabled"
                                  and "results" not in response):
        raise ValueError("unconfirmed batch HTTP response")
    return response


def post_single(item):
    payload = json.dumps({**item, "oidc": token()}).encode()
    site = os.environ.get("OMA_SITE", "https://lefttosolve.com").rstrip("/")
    result = subprocess.run(["curl", "-sS", "-m", "15", "-X", "POST", site + "/api/verdict",
                             "-H", "Content-Type: application/json", "--data-binary", "@-",
                             "--write-out", "\n%{http_code}"], input=payload, capture_output=True,
                            check=True, timeout=20)
    body, status = result.stdout.rsplit(b"\n", 1)
    return int(status), json.loads(body)


def iter_submit(entries, send=post, single=post_single):
    """Yield per-item answers while retaining the server switch for this run."""
    disabled = False
    for start in range(0, len(entries), MAX_ITEMS):
        chunk = entries[start:start + MAX_ITEMS]
        indexed = {}
        try:
            response = ({"error": "batch_disabled"} if disabled else
                        send([{k: v for k, v in entry["item"].items() if k != "oidc"} for entry in chunk]))
            if response.get("error") == "batch_disabled" and "results" not in response:
                disabled = True
                rows = []
                for index, entry in enumerate(chunk):
                    try:
                        status, body = single(entry["item"])
                        rows.append({"index": index, "status": status, "body": body})
                    except (OSError, ValueError, TypeError, AttributeError, subprocess.SubprocessError):
                        pass  # An unacknowledged single remains owed too.
                response = {"results": rows}
            rows = response.get("results")
            if not isinstance(rows, list):
                raise ValueError("missing results")
            seen = set()
            for row in rows:
                if not isinstance(row, dict):
                    raise ValueError("invalid result")
                index = row.get("index")
                if type(index) is not int or not 0 <= index < len(chunk) or index in seen:
                    raise ValueError("invalid or duplicate index")
                seen.add(index)
                status, body = row.get("status"), row.get("body")
                if type(status) is not int or not 200 <= status <= 599 or not isinstance(body, dict):
                    continue
                indexed[index] = (status, body)
        except (OSError, ValueError, TypeError, AttributeError, subprocess.SubprocessError):
            indexed = {}
        for index, entry in enumerate(chunk):
            status, body = indexed.get(index, (503, {"error": "batch_unconfirmed"}))
            # The opt-in fallback may send a child before its parent is registered.
            # Keep missing dependencies owed without changing the ordinary single path.
            result_state = ("owed" if disabled and body.get("error") in ("unknown_step", "unknown_target")
                            else state(status, body))
            yield {"id": entry["id"], "status": status, "body": body, "state": result_state}


def submit(entries, send=post, single=post_single):
    return list(iter_submit(entries, send, single))


def main():
    if os.environ.get("OMA_CREDIT_BATCH") != "1":
        raise SystemExit("batch credit requires OMA_CREDIT_BATCH=1")
    mode = sys.argv[1]
    if mode == "single":
        answers = submit([{"id": "0", "item": json.loads(Path(sys.argv[2]).read_text())}])
        print(json.dumps(answers[0]["body"], separators=(",", ":")))
        return int(answers[0]["state"] == "owed")
    if mode != "send":
        raise SystemExit("expected send INPUT.jsonl OUTPUT.jsonl or single PAYLOAD.json")
    entries = [json.loads(line) for line in Path(sys.argv[2]).read_text().splitlines() if line.strip()]
    # Flush each confirmed chunk to disk. An interrupted later chunk cannot erase earlier answers.
    with Path(sys.argv[3]).open("w") as output:
        for result in iter_submit(entries):
            print(json.dumps(result, separators=(",", ":")), file=output, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
