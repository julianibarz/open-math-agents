"""Opt-in batch-pr setup overlap: two dispatch slots and shard handover.

Concurrency admits at most three running non-lane runs (slots a/b and batch-pr).
Only slotted runs take the handover gate, even after the switch is disabled.
The switch controls successor slots. Historical slotted reruns cannot re-enter work.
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
ACTIVE = ("requested", "waiting", "pending", "queued", "in_progress")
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


def run_pages(read, repo, status=None):
    """Validate newest-first pages; a partial or changing listing is unknown."""
    last_number = float("inf")
    seen = set()
    total = None
    for page in range(1, 11):
        query = f"&status={status}" if status else ""
        data = read(f"workflows/batch-pr.yml/runs?branch=main{query}&per_page=100&page={page}")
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
    # Active requests are conservatively included: the runs API omits inputs.
    return not row["display_title"].startswith("batch-pr site lane ")


def newer_loop(read, repo, current, number):
    newer = False
    for row in run_pages(read, repo):
        if row["id"] == current:
            if row["run_number"] != number:
                raise ValueError("current run number differs")
            return newer
        if row["run_number"] <= number:
            break
        if not is_loop(row):
            continue
        if row["status"] in ACTIVE:
            newer = True
        elif row["status"] == "completed" and row.get("conclusion") == "success":
            # Six shards with actual work distinguish a loop from pr/dry_run/
            # credit_only/site_release (one job) and an early admission exit.
            jobs = run_jobs(read, row["id"], row["run_attempt"])
            batch = [j for j in jobs if j["name"] in {f"batch ({i})" for i in range(6)}]
            if (len(batch) == 6 and len({j["name"] for j in batch}) == 6
                    and all(ended(j) for j in batch)
                    and any(work_ran(j) for j in batch)):
                latest = run_meta(read(f"runs/{row['id']}"), repo, row["id"])
                newer |= (latest["status"] in ACTIVE or (
                    latest["run_attempt"] == row["run_attempt"]
                    and latest["status"] == "completed" and latest.get("conclusion") == "success"))
    raise ValueError("current run missing from listing")


def run_jobs(read, run, attempt):
    """Read complete, attempt-specific job evidence."""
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
            return list(jobs.values())
        if len(rows) != 100 or len(jobs) > total:
            raise ValueError("incomplete jobs listing")
    raise ValueError("jobs listing too large")


def shard_job(read, run, attempt, shard):
    matches = [j for j in run_jobs(read, run, attempt) if j["name"] == f"batch ({shard})"]
    if len(matches) > 1:
        raise ValueError("duplicate same-index jobs")
    return matches[0] if matches else None


def ended(job):
    return job is not None and job["status"] == "completed" and bool(job["completed_at"])


def shard_ended(read, run, attempt, shard):
    return ended(shard_job(read, run, attempt, shard))


def work_ran(job):
    if job is None:
        return False
    steps = job["steps"]  # omitted steps are unknown, not a legacy run
    if not isinstance(steps, list):
        raise ValueError("missing job steps")
    work = [s for s in steps if s["name"] == WORK_NAME]
    return (len(work) == 1 and work[0]["status"] == "completed"
            and work[0]["conclusion"] in ("success", "failure", "cancelled", "timed_out"))


def active_predecessors(read, repo, current, number):
    """All older active owners, including skipped/failed intermediates' parents.

    Query active states instead of walking completed history: a switch-off run
    with a skipped gate is not a barrier to enabling overlap again.
    """
    found_current = False
    older = {}
    # Scan waiting states before in_progress: a queued run that starts between
    # queries must not disappear between the two lists.
    for status in ACTIVE:
        for row in run_pages(read, repo, status):
            if row["id"] == current:
                if row["run_number"] != number:
                    raise ValueError("current run number differs")
                found_current = True
            elif row["run_number"] < number and is_loop(row):
                older[row["id"]] = row
    if not found_current:
        raise ValueError("current run missing from active listing")
    return sorted(older, key=lambda rid: older[rid]["run_number"], reverse=True)


def handover(read, repo, current, number, shard, *, now=time.monotonic, sleep=time.sleep, log=print,
             discovery_seconds=DISCOVERY_SECONDS, shard_seconds=SHARD_SECONDS, total_seconds=TOTAL_SECONDS):
    """Wait for this index in EVERY older active loop, under one total bound.

    An ended intermediate (including a timed-out gate) never hides an older
    owner. Completion of a whole run needs no historical gate certificate.
    read(endpoint, deadline) must bound its own I/O by the given deadline.
    """
    start = now()
    end = start + total_seconds

    def pause(deadline):
        sleep(max(0, min(POLL_SECONDS, deadline - now())))

    deadline = min(end, start + discovery_seconds)
    while now() < deadline:
        try:
            previous = active_predecessors(lambda route: read(route, deadline), repo, current, number)
            break
        except UNKNOWN:
            log("loop handover: previous runs unknown; waiting")
            pause(deadline)
    else:
        raise TimeoutError("previous loop unknown after discovery bound; no work authorized")

    shard_end = min(end, now() + shard_seconds)
    fallback_logged = False
    while previous and now() < end:
        fallback = now() >= shard_end
        if fallback and not fallback_logged:
            log("loop handover: shard wait bound reached; waiting for the old run to complete")
            fallback_logged = True
        deadline = end if fallback else shard_end
        for rid in list(previous):
            try:
                meta = run_meta(read(f"runs/{rid}", deadline), repo, rid)
                complete = meta["status"] == "completed"
                if complete or (not fallback and shard_ended(
                        lambda route: read(route, deadline), rid, meta["run_attempt"], shard)):
                    latest = run_meta(read(f"runs/{rid}", deadline), repo, rid)
                    if (latest["run_attempt"] == meta["run_attempt"]
                            and (not complete or latest["status"] == "completed")):
                        log(f"loop handover: old shard {shard} ended in run {rid}")
                        previous.remove(rid)
            except UNKNOWN:
                log("loop handover: old run or shard unreadable; waiting")
        if previous:
            pause(deadline)
    if previous:
        raise TimeoutError("old run completion unconfirmed at total wait bound; no work authorized")
    log("loop handover: all older active owners released")


def next_slot(slot):
    return "b" if slot == "a" else "a"


def work_budget(temp, *, wall=time.time, tail=""):
    """Start the work/drain clock AFTER the gate; reserve cleanup before job end.

    Slotted jobs use the hosted six-hour limit. Cap unusually slow setup/long
    gate waits against that real limit without consuming the claim tail.
    """
    start = int(wall())
    job_start = int((temp / "job-start").read_text())
    deadline = min(start + 280 * 60, job_start + 353 * 60)
    after = int(tail) if tail.isascii() and tail.isdecimal() and len(tail) <= 6 else 4200
    minutes = min(200, (deadline - start - after - 600) // 60)
    (temp / "loop-deadline").write_text(str(deadline))
    return minutes, after


def successor(read, dispatch, repo, current, number, slot, shard, attempt, temp,
              *, switched_on=True, gate_stopped=False, now=time.monotonic, wall=time.time,
              sleep=time.sleep, log=print):
    """Any finished shard may dispatch; the Actions run is the shared marker.

    Re-read immediately before dispatch, with a short shard-spaced pause for
    visibility. Read errors retry within the bound. Never retry an ambiguous
    dispatch. Actions listing/dispatch is not an atomic compare-and-set.
    """
    if attempt != 1:
        return
    try:
        start = int((temp / "work-start").read_text()) if not gate_stopped else int(wall())
        deadline_file = temp / "loop-deadline"
        job_deadline = (int(deadline_file.read_text()) if deadline_file.exists()
                        else int((temp / "job-start").read_text()) + 293 * 60)
        if (not gate_stopped and wall() - start < 1800) or wall() >= job_deadline:
            log("loop overlap: short work or job deadline; successor left to schedule")
            return
        deadline = now() + min(120, job_deadline - wall())
        while now() < deadline:
            try:
                if newer_loop(lambda route: read(route, deadline), repo, current, number):
                    log("loop overlap: a newer loop already exists; no successor dispatched")
                    return
                sleep(min(2 + shard, max(0, deadline - now())))
                if now() >= deadline:
                    return
                if newer_loop(lambda route: read(route, deadline), repo, current, number):
                    log("loop overlap: a newer loop appeared at re-check; no successor dispatched")
                    return
                break
            except UNKNOWN:
                log("loop overlap: successor discovery unknown; retrying")
                sleep(min(10, max(0, deadline - now())))
        else:
            return
        target = next_slot(slot) if switched_on else ""
        dispatch(target, deadline)
        log(f"loop overlap: started the next loop ({target or 'batch-pr'})")
    except UNKNOWN as error:
        log(f"loop overlap: successor unconfirmed ({type(error).__name__}); not dispatched again")


def output(name, value):
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        print(f"{name}={value}", file=stream)


def main(command=""):
    if command == "mode":
        print("enabled=1" if enabled() else "enabled=0")
        return
    if command not in ("", "gate", "successor"):
        raise ValueError("unknown overlap command")
    slot = os.environ.get("OVERLAP_SLOT", "")
    slotted = slot in ("a", "b")
    switched_on = enabled()
    if command in ("", "gate") and not slotted:
        return
    if command == "successor" and not (switched_on or slotted):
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
        # Existing installation token; no credential or shell interpolation.
        response = subprocess.run(["gh", "api", f"repos/{repo}/actions/{route}"],
                                  capture_output=True, timeout=min(20, left), check=True)
        return json.loads(response.stdout)

    attempt = positive(int(os.environ["GITHUB_RUN_ATTEMPT"]))
    temp = Path(os.environ["RUNNER_TEMP"])
    if command == "successor":
        def dispatch(target, deadline):
            left = deadline - time.monotonic()
            if left <= 0:
                raise TimeoutError("dispatch deadline reached")
            argv = ["gh", "workflow", "run", "batch-pr.yml", "-R", repo, "--ref", "main"]
            if target:
                argv += ["-f", f"overlap_slot={target}"]
            subprocess.run(argv, timeout=min(60, left), check=True)
        successor(read, dispatch, repo, current, number, slot, shard, attempt, temp,
                  switched_on=switched_on, gate_stopped=os.environ.get("GATE_READY") == "0")
    else:
        ready = False
        try:
            if attempt != 1:
                raise ValueError("historical reruns cannot re-enter work; dispatch a fresh run")
            handover(read, repo, current, number, shard)
            ready = True
        except UNKNOWN as error:
            print(f"loop handover: {type(error).__name__}; ending without work")
        minutes, after = work_budget(temp, tail=os.environ.get("SHARD_SITE_AFTER", ""))
        ready = ready and minutes > 0
        if ready:
            with Path(os.environ["GITHUB_ENV"]).open("a") as stream:
                print(f"BATCH_OVERLAP_MINUTES={minutes}\nBATCH_OVERLAP_SITE_AFTER={after}", file=stream)
        output("ready", int(ready))


if __name__ == "__main__":
    try:
        main(sys.argv[1] if len(sys.argv) == 2 else "")
    except UNKNOWN as error:
        print(f"::error title=batch loop handover::handover unconfirmed ({type(error).__name__}); no work authorized",
              file=sys.stderr)
        sys.exit(1)
