"""Opt-in batch-pr setup overlap: two dispatch slots, one ordered work chain.

Concurrency admits at most three running non-lane runs (slots a/b and batch-pr).
The checkout switch controls handover and successor dispatch; it stays off by
default. Historical reruns cannot re-enter an already released work chain.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

WORKFLOW = ".github/workflows/batch-pr.yml"
SWITCH = Path(".github/batch-loop-overlap")
POLL_SECONDS = 30
DISCOVERY_SECONDS = 300
SHARD_SECONDS = 600
TOTAL_SECONDS = 4500
GATE_NAME = "Wait for the previous loop's shard"
WORK_NAME = "Check and land the batch"
UNKNOWN = (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError)


def enabled(path=SWITCH):
    try:
        # Exactly one 'on' line; no whitespace, comments, CRLF or extra lines.
        return path.read_bytes() in (b"on", b"on\n")
    except (FileNotFoundError, IsADirectoryError):
        return False


def positive(value):
    if type(value) is not int or value <= 0:
        raise ValueError("missing positive integer")
    return value


def run_meta(data, repo, run=None):
    positive(data["id"])
    positive(data["run_number"])
    positive(data["run_attempt"])
    if (data["path"] != WORKFLOW or data["head_branch"] != "main"
            or data["event"] not in ("schedule", "push", "workflow_dispatch")
            or data["repository"]["full_name"] != repo
            or data["head_repository"]["full_name"] != repo
            or not isinstance(data["status"], str)
            or (run is not None and data["id"] != run)):
        raise ValueError("unrecognized loop run")
    return data


def run_pages(read, repo):
    """Validate newest-first pages; a partial or changing listing is unknown."""
    last_number = float("inf")
    seen = set()
    total = None
    for page in range(1, 11):
        data = read(f"workflows/batch-pr.yml/runs?branch=main&per_page=100&page={page}")
        rows = data["workflow_runs"]
        if not isinstance(rows, list) or len(rows) > 100:
            raise ValueError("invalid run page")
        count = data["total_count"]
        if (type(count) is not int or count < len(seen) + len(rows)
                or (total is not None and count != total)
                or (len(rows) < 100 and count != len(seen) + len(rows))):
            raise ValueError("incomplete or changing run listing")
        total = count
        for row in rows:
            run_meta(row, repo)
            n, rid = row["run_number"], row["id"]
            if n >= last_number or rid in seen:
                raise ValueError("run listing changed during discovery")
            last_number = n
            seen.add(rid)
            if not isinstance(row["display_title"], str):
                raise ValueError("missing run title")
            yield row
        if len(rows) < 100:
            return
    raise ValueError("loop history exceeds ten pages")


def is_loop(row):
    # Slot runs deliberately have the SAME title as unslotted batch-pr runs.
    # Maintainer runs are included too: none may punch a hole in the chain.
    return not row["display_title"].startswith("batch-pr site lane ")


def previous_loop(read, repo, current, number):
    seen_current = False
    for row in run_pages(read, repo):
        if row["id"] == current:
            if row["run_number"] != number:
                raise ValueError("current run number differs")
            seen_current = True
        elif row["run_number"] < number:
            if not seen_current:
                raise ValueError("current run missing from listing")
            if is_loop(row):
                return row["id"]
    if not seen_current:
        raise ValueError("current run missing from listing")
    return None


def newer_loop(read, repo, current, number):
    newer = False
    for row in run_pages(read, repo):
        if row["id"] == current:
            if row["run_number"] != number:
                raise ValueError("current run number differs")
            return newer
        if row["run_number"] <= number:
            break
        # Even a completed/cancelled newer run owns the successor position;
        # never create a second branch of the chain from an older run.
        newer |= is_loop(row)
    raise ValueError("current run missing from listing")


def shard_job(read, run, attempt, shard):
    """Only a unique job of this exact index and attempt is evidence."""
    jobs = {}
    total = None
    for page in range(1, 11):
        data = read(f"runs/{run}/attempts/{attempt}/jobs?per_page=100&page={page}")
        count = data["total_count"]
        if type(count) is not int or not 0 <= count <= 1000 or (total is not None and count != total):
            raise ValueError("changing or oversized jobs listing")
        total = count
        rows = data["jobs"]
        if not isinstance(rows, list) or len(rows) > 100:
            raise ValueError("invalid jobs page")
        for job in rows:
            jid = positive(job["id"])
            if jid in jobs or job["run_id"] != run or job["run_attempt"] != attempt:
                raise ValueError("ambiguous job identity")
            jobs[jid] = job
        if len(jobs) == total:
            matches = [j for j in jobs.values() if j["name"] == f"batch ({shard})"]
            if len(matches) > 1:
                raise ValueError("duplicate same-index jobs")
            return matches[0] if matches else None
        if len(rows) != 100 or len(jobs) > total:
            raise ValueError("incomplete jobs listing")
    raise ValueError("jobs listing too large")


def ended(job):
    return job is not None and job["status"] == "completed" and bool(job["completed_at"])


def shard_ended(read, run, attempt, shard):
    return ended(shard_job(read, run, attempt, shard))


def certifies_chain(job, run_completed):
    """A skipped/failed gate cannot certify its own predecessor's handover.

    A completed pre-feature run with actual work is the serialized rollout
    boundary. A missing index (e.g. maintainer run) must walk back further.
    """
    if job is None:
        return False
    steps = job["steps"]  # omitted steps are unknown, not a legacy run
    if not isinstance(steps, list):
        raise ValueError("missing job steps")
    gates = [s for s in steps if s["name"] == GATE_NAME]
    if len(gates) > 1:
        raise ValueError("duplicate handover steps")
    if gates:
        return gates[0]["status"] == "completed" and gates[0]["conclusion"] == "success"
    work = [s for s in steps if s["name"] == WORK_NAME]
    return (run_completed and len(work) == 1 and work[0]["status"] == "completed"
            and work[0]["conclusion"] in ("success", "failure", "cancelled", "timed_out"))


def handover(read, repo, current, number, shard, *, now=time.monotonic, sleep=time.sleep, log=print,
             discovery_seconds=DISCOVERY_SECONDS, shard_seconds=SHARD_SECONDS, total_seconds=TOTAL_SECONDS):
    """Wait for the immediate predecessor; carry unfulfilled gates backwards.

    Never skip an unfinished same-index job, including one waiting in its gate.
    Cancelled/failed setup jobs and absent indices cannot break the chain: after
    they terminate, walk back to their predecessor under the SAME total budget.
    read(endpoint, deadline) must bound its own I/O by the given deadline.
    """
    start = now()
    end = start + total_seconds

    def pause(deadline):
        sleep(max(0, min(POLL_SECONDS, deadline - now())))

    def discover(rid, n):
        deadline = min(end, now() + discovery_seconds)
        while now() < deadline:
            try:
                return previous_loop(lambda route: read(route, deadline), repo, rid, n)
            except UNKNOWN:
                log("loop handover: previous run unknown; waiting")
                pause(deadline)
        raise TimeoutError("previous loop unknown after discovery bound; no work authorized")

    previous = discover(current, number)
    shard_end = min(end, now() + shard_seconds)
    fallback_logged = False
    while previous is not None and now() < end:
        fallback = now() >= shard_end
        if fallback and not fallback_logged:
            log("loop handover: shard wait bound reached; waiting for the old run to complete")
            fallback_logged = True
        deadline = end if fallback else shard_end
        try:
            meta = run_meta(read(f"runs/{previous}", deadline), repo, previous)
            complete = meta["status"] == "completed"
            if not fallback or complete:
                job = shard_job(lambda route: read(route, deadline), previous, meta["run_attempt"], shard)
                if complete and job is not None and not ended(job):
                    raise ValueError("completed run has an unfinished shard")
                if complete or ended(job):
                    latest = run_meta(read(f"runs/{previous}", deadline), repo, previous)
                    if (latest["run_attempt"] == meta["run_attempt"]
                            and (not complete or latest["status"] == "completed")):
                        if certifies_chain(job, complete):
                            log(f"loop handover: old shard {shard} ended in run {previous}; chain confirmed")
                            return
                        log(f"loop handover: run {previous} ended without a handover for shard {shard}; carry its gate")
                        previous = discover(previous, meta["run_number"])
                        continue
        except UNKNOWN:
            log("loop handover: old run or shard unreadable; waiting")
        pause(deadline)
    if previous is None:
        log("loop handover: no previous loop")
        return
    raise TimeoutError("old run completion unconfirmed at total wait bound; no work authorized")


def next_slot(slot):
    return "b" if slot == "a" else "a"


def successor(read, dispatch, repo, current, number, slot, shard, attempt, temp,
              *, pr="", now=time.monotonic, wall=time.time, log=print):
    """Shard 0 at its existing drain step, one attempt even on ambiguous failure.

    No shared cross-shard reservation is needed: all other indices and reruns
    decline. An exclusive local marker also prevents a repeated invocation on
    this runner. Newer runs suppress dispatch; an older draining run does not.
    """
    if shard != 0 or attempt != 1:
        return
    try:
        start = int((temp / "work-start").read_text())
        job_start = int((temp / "job-start").read_text())
        if (not pr and wall() - start < 1800) or wall() >= job_start + 293 * 60:
            log("loop overlap: short work or job deadline; successor left to schedule")
            return
        deadline = now() + min(120, job_start + 293 * 60 - wall())
        if newer_loop(lambda route: read(route, deadline), repo, current, number):
            log("loop overlap: a newer loop already exists; no successor dispatched")
            return
        # Write BEFORE the single mutation: a timeout may mean GitHub accepted it.
        with (temp / "batch-loop-successor").open("x") as marker:
            marker.write(next_slot(slot) + "\n")
        dispatch(next_slot(slot), deadline)
        log(f"loop overlap: started the next loop in slot {next_slot(slot)}")
    except UNKNOWN as error:
        log(f"loop overlap: successor unconfirmed ({type(error).__name__}); not dispatched again")


def main(command=""):
    if command == "mode":
        print("enabled=1" if enabled() else "enabled=0")
        return
    if command not in ("", "gate", "successor"):
        raise ValueError("unknown overlap command")
    # The workflow snapshots mode before work. Do not manufacture a successful
    # gate if the checkout switch disappears afterwards, or dispatch while off.
    if not enabled():
        if command == "gate":
            raise ValueError("overlap switch changed before the gate")
        return
    repo = os.environ["GITHUB_REPOSITORY"]
    current = positive(int(os.environ["GITHUB_RUN_ID"]))
    number = positive(int(os.environ["GITHUB_RUN_NUMBER"]))
    shard = int(os.environ["SHARD"])
    if not 0 <= shard <= 5:
        raise ValueError("loop shard must be 0 through 5")

    def read(route, deadline):
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("read deadline reached")
        # GH_TOKEN is the job's existing installation token. No new credential,
        # mutations, shell interpolation, or token in argv/logs.
        response = subprocess.run(["gh", "api", f"repos/{repo}/actions/{route}"],
                                  capture_output=True, timeout=min(20, left), check=True)
        return json.loads(response.stdout)

    attempt = positive(int(os.environ["GITHUB_RUN_ATTEMPT"]))
    if command == "successor":
        def dispatch(slot, deadline):
            left = deadline - time.monotonic()
            if left <= 0:
                raise TimeoutError("dispatch deadline reached")
            subprocess.run(["gh", "workflow", "run", "batch-pr.yml", "-R", repo,
                            "--ref", "main", "-f", f"overlap_slot={slot}"],
                           timeout=min(60, left), check=True)
        successor(read, dispatch, repo, current, number, os.environ.get("OVERLAP_SLOT", ""),
                  shard, attempt, Path(os.environ["RUNNER_TEMP"]), pr=os.environ.get("PR", ""))
    else:
        if attempt != 1:
            raise ValueError("historical reruns cannot re-enter the overlap chain; dispatch a new run")
        handover(read, repo, current, number, shard)


if __name__ == "__main__":
    try:
        main(sys.argv[1] if len(sys.argv) == 2 else "")
    except UNKNOWN as error:
        print(f"::error title=batch loop handover::handover unconfirmed ({type(error).__name__}); no work authorized",
              file=sys.stderr)
        sys.exit(1)
