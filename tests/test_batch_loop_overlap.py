"""Offline workflow contract and fake-clock Actions API handover tests."""
import base64
import hashlib
import json
import io
from contextlib import redirect_stdout
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("overlap", ROOT / "tools/batch_loop_overlap.py")
overlap = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(overlap)
TEXT = (ROOT / ".github/workflows/batch-pr.yml").read_text()
MODE_START = "      - name: Read the loop overlap switch\n"
GATE_START = "      - name: Wait for the previous loop's shard\n"
WORK_START = "      - name: Check and land the batch\n"
MODE = TEXT.split(MODE_START, 1)[1].split(GATE_START, 1)[0]
GATE = TEXT.split(GATE_START, 1)[1].split(WORK_START, 1)[0]


def run(n, **changes):
    return {"id": n, "run_number": n, "run_attempt": 1, "status": "in_progress",
            "path": overlap.WORKFLOW, "head_branch": "main", "event": "workflow_dispatch",
            "repository": {"full_name": "o/r"}, "head_repository": {"full_name": "o/r"},
            "display_title": "batch-pr", "conclusion": None, **changes}


def job(shard, status="in_progress", **changes):
    return {"id": shard + 100, "run_id": 19, "run_attempt": 1, "name": f"batch ({shard})",
            "status": status, "completed_at": "2026-12-24T14:00:00Z" if status == "completed" else None,
            "steps": [{"name": overlap.GATE_NAME, "status": "completed", "conclusion": "success"},
                      {"name": overlap.WORK_NAME, "status": status, "conclusion": "success"}],
            **changes}


class Clock:
    def __init__(self):
        self.t = 0

    def now(self):
        return self.t

    def sleep(self, seconds):
        self.t += seconds


class HandoverTest(unittest.TestCase):
    def exercise(self, response, *, shard=3):
        clock, calls, logs = Clock(), [], []

        def read(route, deadline):
            self.assertGreater(deadline, clock.t)
            calls.append((clock.t, route))
            if route.startswith("workflows/"):
                return {"total_count": 2, "workflow_runs": [run(20), run(19)]}
            return response(route, clock.t)

        overlap.handover(read, "o/r", 20, 20, shard, now=clock.now, sleep=clock.sleep, log=logs.append,
                         discovery_seconds=30, shard_seconds=60, total_seconds=150)
        return clock.t, calls, logs

    def test_same_index_waits_while_other_shards_end(self):
        for shard in range(6):
            with self.subTest(shard=shard):
                def response(route, now):
                    if route == "runs/19":
                        return run(19)
                    self.assertEqual(route, "runs/19/attempts/1/jobs?per_page=100&page=1")
                    return {"total_count": 6, "jobs": [job(i, "completed" if i != shard or now >= 30
                                                          else "in_progress") for i in range(6)]}
                elapsed, calls, logs = self.exercise(response, shard=shard)
                self.assertEqual(elapsed, 30)
                self.assertEqual(sum("/jobs?" in route for _, route in calls), 2)
                self.assertTrue(any(f"old shard {shard} ended" in line for line in logs))

    def test_shard_completion_does_not_wait_for_other_shards(self):
        def response(route, now):
            if route == "runs/19":
                return run(19)
            return {"total_count": 6, "jobs": [job(i, "completed" if i == 3 else "in_progress") for i in range(6)]}
        self.assertEqual(self.exercise(response)[0], 0)

    def test_unknown_or_unfinished_shard_falls_back_to_run_completion(self):
        unknowns = [[], [job(2, "completed")], [job(3)],
                    [job(3, "completed", completed_at=None)],
                    [job(3, "completed", name="batch (site-3)")],
                    [job(3, "completed"), job(3, "completed", id=900)],
                    [job(3, "completed", run_attempt=2)],
                    [job(3, "completed", run_id=18)], "api-error", "bad-json"]
        for jobs in unknowns:
            with self.subTest(jobs=jobs):
                def response(route, now):
                    if route == "runs/19":
                        return {**run(19), "status": "completed" if now >= 120 else "in_progress"}
                    if now >= 120:
                        return {"total_count": 1, "jobs": [job(3, "completed")]}
                    if jobs == "api-error":
                        raise subprocess.TimeoutExpired("gh", 20)
                    if jobs == "bad-json":
                        raise ValueError("invalid JSON")
                    return {"total_count": len(jobs), "jobs": jobs}
                elapsed, calls, logs = self.exercise(response)
                self.assertEqual(elapsed, 120)
                self.assertTrue(all(t < 60 or t >= 120 for t, route in calls if "/jobs?" in route))
                self.assertTrue(any("waiting for the old run to complete" in line for line in logs))

    def test_completed_run_needs_no_gate_certificate_or_historical_jobs(self):
        def response(route, now):
            if route == "runs/19":
                return run(19, status="completed", conclusion="cancelled")
            raise AssertionError("completed history must not be inspected")
        self.assertEqual(self.exercise(response)[0], 0)

    def test_total_bound_and_unreadable_run_never_release(self):
        for unavailable in (False, True):
            with self.subTest(unavailable=unavailable):
                def response(route, now):
                    if unavailable:
                        raise OSError("API unavailable")
                    return run(19) if route == "runs/19" else {"total_count": 0, "jobs": []}
                with self.assertRaisesRegex(TimeoutError, "no work authorized"):
                    self.exercise(response)

    def test_attempt_change_after_job_read_does_not_release_old_attempt(self):
        meta_reads = 0

        def response(route, now):
            nonlocal meta_reads
            if route == "runs/19":
                meta_reads += 1
                return {**run(19), "run_attempt": 1 if meta_reads == 1 else 2,
                        "status": "completed" if now >= 90 else "in_progress"}
            attempt = int(route.split("/")[3])
            return {"total_count": 1, "jobs": [job(3, "completed" if attempt == 1 or now >= 90 else "in_progress",
                                                   run_attempt=attempt)]}
        self.assertEqual(self.exercise(response)[0], 90)

    def test_discovery_unknown_stops_before_any_work(self):
        clock = Clock()

        def unread(route, deadline):
            raise ValueError("missing run")

        with self.assertRaisesRegex(TimeoutError, "previous loop unknown"):
            overlap.handover(unread, "o/r", 20, 20, 3, now=clock.now, sleep=clock.sleep, log=lambda _: None,
                             discovery_seconds=30, total_seconds=150)
        self.assertEqual(clock.t, 30)


class ListingTest(unittest.TestCase):
    def test_run_discovery_paginates_past_a_page_of_lanes(self):
        rows = [{**run(n), "display_title": "batch-pr site lane site-0"}
                for n in range(202, 102, -1)]
        rows[0] = {**run(202), "status": "pending"}
        rows[1] = run(201)
        calls = []

        def read(route):
            calls.append(route)
            return {"total_count": 101, "workflow_runs": rows if route.endswith("page=1") else [run(102)]}

        self.assertEqual(list(overlap.run_pages(read, "o/r"))[-1]["id"], 102)
        self.assertEqual(len(calls), 2)

    def test_first_loop_requires_complete_listing(self):
        self.assertEqual(overlap.active_predecessors(lambda _: {"total_count": 1, "workflow_runs": [run(20)]},
                                                    "o/r", 20, 20), [])
        for data in ({"total_count": 2, "workflow_runs": [run(20)]},
                     {"total_count": 1, "workflow_runs": [run(19)]},
                     {"total_count": 1000, "workflow_runs": [run(20), run(19)]},
                     {"total_count": 2, "workflow_runs": [run(20), run(19, display_title=None)]},
                     {"total_count": 3, "workflow_runs": [run(20), run(20), run(19)]}):
            with self.subTest(data=data), self.assertRaises(ValueError):
                overlap.active_predecessors(lambda _: data, "o/r", 20, 20)

    def test_jobs_on_later_page_and_truncation(self):
        rows = [job(3, "completed", id=n, name=f"other {n}") for n in range(1, 101)]

        def read(route):
            return {"total_count": 101, "jobs": rows if route.endswith("page=1") else [job(3, "completed")]}

        self.assertTrue(overlap.shard_ended(read, 19, 1, 3))
        with self.assertRaises(ValueError):
            overlap.shard_ended(lambda _: {"total_count": 2, "jobs": [job(3, "completed")]}, 19, 1, 3)


class ChainTest(unittest.TestCase):
    def test_all_older_active_owners_checked_despite_terminated_intermediate(self):
        for shard in range(6):
            for intermediate in ("cancelled", "failure", "success"):
                clock = Clock()
                def read(route, deadline):
                    if route.startswith("workflows/"):
                        # Completed run 21 (failed/timed-out gate, or redundant
                        # schedule) is absent from the active-state listing.
                        rows = [run(22), run(20)] if "status=in_progress" in route else []
                        return {"total_count": len(rows), "workflow_runs": rows}
                    rid = int(route.split("/")[1])
                    self.assertEqual(rid, 20)
                    if "/jobs?" not in route:
                        return run(rid)
                    return {"total_count": 1, "jobs": [job(shard,
                        "completed" if clock.t >= 90 else "in_progress", run_id=20)]}
                overlap.handover(read, "o/r", 22, 22, shard, now=clock.now, sleep=clock.sleep,
                                 log=lambda _: None, shard_seconds=120, total_seconds=210)
                self.assertEqual(clock.t, 90)

    def test_ended_immediate_shard_does_not_hide_older_owner(self):
        clock, calls = Clock(), []
        def read(route, deadline):
            calls.append(route)
            if route.startswith("workflows/"):
                rows = [run(22), run(21), run(20)] if "status=in_progress" in route else []
                return {"total_count": len(rows), "workflow_runs": rows}
            rid = int(route.split("/")[1])
            if "/jobs?" not in route:
                return run(rid)
            return {"total_count": 1, "jobs": [job(3,
                "completed" if rid == 21 or clock.t >= 30 else "in_progress", run_id=rid)]}
        overlap.handover(read, "o/r", 22, 22, 3, now=clock.now, sleep=clock.sleep, log=lambda _: None)
        self.assertEqual(clock.t, 30)
        self.assertTrue(any("runs/20/" in c for c in calls))

    def test_queued_to_running_transition_during_discovery_is_not_missed(self):
        calls = []
        def read(route):
            calls.append(route)
            # Run 19 leaves queued just before its page is read, then appears
            # in the later in_progress read. The old reverse order missed it.
            rows = [run(20), run(19)] if "status=in_progress" in route else []
            return {"total_count": len(rows), "workflow_runs": rows}
        self.assertEqual(overlap.active_predecessors(read, "o/r", 20, 20), [19])
        self.assertLess(next(i for i, c in enumerate(calls) if "status=queued" in c),
                        next(i for i, c in enumerate(calls) if "status=in_progress" in c))

    def test_reenable_does_not_scan_completed_switch_off_history(self):
        calls = []
        def read(route, deadline):
            self.assertIn("&status=", route)
            calls.append(route)
            rows = [run(5000)] if "status=in_progress" in route else []
            return {"total_count": len(rows), "workflow_runs": rows}
        overlap.handover(read, "o/r", 5000, 5000, 2, log=lambda _: None)
        self.assertEqual(len(calls), 5)


class SuccessorTest(unittest.TestCase):
    def exercise(self, slot="", *, rows=None, shards=(0,), attempts=(1,), fail=False,
                 times=(0, 0, 3600), switched_on=True, gate_stopped=False,
                 extra_jobs=None, on_read=None):
        dispatched, reads, clock = [], [], Clock()
        rows = list(rows if rows is not None else [run(20), run(19)])
        def read(route, deadline):
            reads.append(route)
            if on_read:
                on_read(rows, len(reads))
            if route.startswith("workflows/"):
                return {"total_count": len(rows), "workflow_runs": list(rows)}
            rid = int(route.split("/")[1])
            if "/jobs?" not in route:
                return next(r for r in rows if r["id"] == rid)
            jobs = extra_jobs if extra_jobs is not None else [job(i, "completed", run_id=rid) for i in range(6)]
            return {"total_count": len(jobs), "jobs": jobs}
        def dispatch(new_slot, deadline):
            dispatched.append(new_slot)
            # The Actions run, shared by all independent runners, is the marker.
            rows.insert(0, run(max(r["id"] for r in rows) + 1, status="queued"))
            if fail:
                raise subprocess.TimeoutExpired("gh", 60)
        with tempfile.TemporaryDirectory() as directory:
            for shard in shards:
                temp = Path(directory) / str(shard)
                temp.mkdir(exist_ok=True)
                if not gate_stopped:
                    (temp / "work-start").write_text(str(times[0]))
                (temp / "job-start").write_text(str(times[1]))
                for attempt in attempts:
                    overlap.successor(read, dispatch, "o/r", 20, 20, slot, shard, attempt, temp,
                                      switched_on=switched_on, gate_stopped=gate_stopped,
                                      now=clock.now, sleep=clock.sleep, wall=lambda: times[2], log=lambda _: None)
                self.assertFalse((temp / "batch-loop-successor").exists())
        return dispatched, reads

    def test_any_first_finished_shard_dispatches_once_shared_across_runners(self):
        for first in range(6):
            for slot, expected in (("", "a"), ("a", "b"), ("b", "a")):
                shards = (first, *[i for i in range(6) if i != first], first)
                self.assertEqual(self.exercise(slot, shards=shards, attempts=(1, 1, 2))[0], [expected])
        # Shard 0 need not ever reach this step (e.g. its setup failed).
        self.assertEqual(self.exercise(shards=(5, 1, 4, 2, 3))[0], ["a"])
        step = step_block(TEXT, "Start the next loop")
        self.assertNotIn("[[ $SHARD == 0 ]]", step)
        self.assertNotIn("needs:", step)
        self.assertLess(TEXT.index("id: work\n"), TEXT.index("id: outbox_up3\n"))
        self.assertLess(TEXT.index("id: outbox_up3\n"), TEXT.index("      - name: Start the next loop\n"))

    def test_ambiguous_dispatch_is_not_retried_and_reruns_do_not_dispatch(self):
        self.assertEqual(self.exercise(fail=True, shards=(5, 3, 0), attempts=(1, 1, 2))[0], ["a"])
        self.assertEqual(self.exercise(attempts=(2,))[0:2], ([], []))

    def test_only_active_or_successful_ordinary_loops_suppress(self):
        for event in ("schedule", "push", "workflow_dispatch"):
            for status in ("queued", "pending", "in_progress", "waiting", "requested"):
                rows = [run(21, event=event, status=status), run(20), run(19)]
                self.assertEqual(self.exercise(rows=rows)[0], [])
        for conclusion in ("failure", "cancelled", "timed_out", "skipped", "startup_failure", None):
            rows = [run(21, status="completed", conclusion=conclusion), run(20), run(19)]
            self.assertEqual(self.exercise(rows=rows)[0], ["a"])
        rows = [run(21, status="completed", conclusion="success"), run(20)]
        self.assertEqual(self.exercise(rows=rows)[0], [])
        # pr/dry_run/credit_only/site_release all use one batch (0), never six.
        for request in ("pr", "dry_run", "credit_only", "site_release"):
            self.assertEqual(self.exercise(rows=rows, extra_jobs=[job(0, "completed", run_id=21)])[0], ["a"])
        skipped = [job(i, "completed", run_id=21, steps=[{
            "name": overlap.WORK_NAME, "status": "completed", "conclusion": "skipped"}]) for i in range(6)]
        self.assertEqual(self.exercise(rows=rows, extra_jobs=skipped)[0], ["a"])
        rows = [run(21, display_title="batch-pr site lane gate"), run(20)]
        self.assertEqual(self.exercise(rows=rows)[0], ["a"])
        self.assertEqual(self.exercise(rows=[run(19)])[0], [])

    def test_recheck_sees_siblings_dispatch_and_read_errors_retry(self):
        def appear(rows, count):
            if count == 2:
                rows.insert(0, run(21, status="queued"))
        self.assertEqual(self.exercise(on_read=appear)[0], [])
        def unavailable(rows, count):
            if count == 1:
                raise OSError("temporary API failure")
        dispatched, reads = self.exercise(on_read=unavailable)
        self.assertEqual(dispatched, ["a"])
        self.assertEqual(len(reads), 3)
        def rerun(rows, count):
            if count == 3:  # completed-success job evidence was just read
                rows[0].update(status="in_progress", run_attempt=2, conclusion=None)
        self.assertEqual(self.exercise(rows=[run(21, status="completed", conclusion="success"), run(20)],
                                       on_read=rerun)[0], [])

    def test_switch_off_drops_slot_and_timeout_may_continue_chain_without_work(self):
        for slot in ("a", "b"):
            self.assertEqual(self.exercise(slot, switched_on=False)[0], [""])
        self.assertEqual(self.exercise(times=(0, 0, 1799))[0:2], ([], []))
        self.assertEqual(self.exercise(times=(0, 0, 293 * 60))[0:2], ([], []))
        self.assertEqual(self.exercise(times=(0, 0, 1800))[0], ["a"])
        self.assertEqual(self.exercise(gate_stopped=True, times=(0, 0, 90))[0], ["a"])

    def test_dispatch_argv_with_and_without_slot(self):
        for slot in ("b", ""):
            def invoke(read, dispatch, *args, **kwargs):
                dispatch(slot, overlap.time.monotonic() + 90)
            with patch.object(overlap, "enabled", return_value=bool(slot)), \
                    patch.dict(os.environ, metadata(OVERLAP_SLOT="a")), \
                    patch.object(overlap, "successor", side_effect=invoke), \
                    patch.object(overlap.subprocess, "run") as call:
                overlap.main("successor")
            expected = ["gh", "workflow", "run", "batch-pr.yml", "-R", "o/r", "--ref", "main"]
            if slot:
                expected += ["-f", "overlap_slot=b"]
            self.assertEqual(call.call_args.args[0], expected)
            self.assertEqual(call.call_args.kwargs, {"timeout": 60, "check": True})


def metadata(**changes):
    return {"GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "20", "GITHUB_RUN_NUMBER": "20",
            "GITHUB_RUN_ATTEMPT": "1", "SHARD": "3", "RUNNER_TEMP": "/tmp", **changes}


def step_block(text, name):
    return text.split(f"      - name: {name}\n", 1)[1].split("      - ", 1)[0]


def script(text, name):
    return "\n".join(line[10:] for line in step_block(text, name).split("        run: |\n")[1].splitlines()) + "\n"


def expression(block, **changes):
    expr = re.search(r"^        if: \$\{\{ (.*) \}\}$", block, re.M)[1]
    values = {"github.ref": "refs/heads/main", "github.event_name": "workflow_dispatch",
              "inputs.lane": "", "inputs.pr": "", "inputs.dry_run": False,
              "inputs.credit_only": False, "inputs.site_release": "", "inputs.overlap_slot": "",
              "hashFiles('.github/batch-loop-overlap')": "", "steps.loop_admission.outputs.skip": "",
              "steps.loop_handover.outputs.ready": "", "steps.stagger.outputs.past": "",
              "steps.work.outcome": "success", "cancelled()": False,
              "startsWith(format('{0}', matrix.shard), 'site-')": False}
    for key, value in {**values, **changes}.items():
        expr = expr.replace(key, repr(value))
    expr = re.sub(r"!(?!=)", " not ", expr.replace("&&", " and ").replace("||", " or "))
    return eval(expr.strip(), {"__builtins__": {}}, {})


def legacy_workflow():
    """Reverse the enumerated additions; keep the ORIGINAL fixed baseline SHA."""
    legacy = TEXT
    a = legacy.index("      - name: Skip a redundant scheduled or pushed loop\n")
    b = legacy.index("      # A runner that is not GitHub-hosted", a)
    legacy = legacy[:a] + legacy[b:]
    legacy = re.sub(r"^        if: \$\{\{ steps.loop_admission.outputs.skip != '1' && \((.*)\) \}\}$",
                    r"        if: ${{ \1 }}", legacy, flags=re.M)
    legacy = legacy.replace("        if: ${{ steps.loop_admission.outputs.skip != '1' }}\n", "")
    legacy = legacy.replace("        if: ${{ steps.pinned_cache.outputs.cache-hit == 'true' }}",
                            "        if: steps.pinned_cache.outputs.cache-hit == 'true'", 1)
    before, after = legacy.split(MODE_START)
    legacy = before + WORK_START + after.split(WORK_START, 1)[1]
    def replace(old, new=""):
        nonlocal legacy
        if legacy.count(old) != 1:
            raise AssertionError(f"expected exactly one declared edit: {old!r}")
        legacy = legacy.replace(old, new, 1)
    replace('      overlap_slot: { description: \'Optional "a" or "b"; set only by "Start the next loop"\', required: false }\n')
    ordinary = "!inputs.lane && !inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release"
    valid = "(inputs.overlap_slot == 'a' || inputs.overlap_slot == 'b')"
    replace(f"({ordinary} && {valid}) && format('batch-pr-slot-{{0}}', inputs.overlap_slot) || ")
    replace(f"    # Slot jobs use the hosted six-hour limit; the gate reserves work/drain time.\n"
            f"    timeout-minutes: ${{{{ {ordinary} && {valid} && 360 || 300 }}}}\n", "    timeout-minutes: 300\n")
    replace(" && steps.loop_handover.outputs.ready != '0'")
    replace("(steps.work.outcome != 'skipped' || steps.loop_handover.outputs.ready == '0')", "steps.work.outcome != 'skipped'")
    replace("${BATCH_OVERLAP_MINUTES:-$(( 200 - (${LOOP_START_DELAY:-0} + 59) / 60 ))}", "$(( 200 - (${LOOP_START_DELAY:-0} + 59) / 60 ))")
    replace("${BATCH_OVERLAP_SITE_AFTER:-${SHARD_SITE_AFTER:-4200}}", "${SHARD_SITE_AFTER:-4200}")
    replace("          LOOP_OVERLAP: ${{ steps.loop_overlap.outputs.enabled }}\n"
            "          GATE_READY: ${{ steps.loop_handover.outputs.ready }}\n"
            "          OVERLAP_SLOT: ${{ inputs.overlap_slot || '' }}\n"
            "          SHARD: ${{ matrix.shard }}\n")
    start = legacy.index("          # Any ordinary shard at its existing post-work/outbox point")
    end = legacy.index('          start=$(cat "$RUNNER_TEMP/work-start"', start)
    legacy = legacy[:start] + legacy[end:]
    replace("          OVERLAP_SLOT: ${{ inputs.overlap_slot || '' }}\n")
    start = legacy.index("          # A replacement keeps its slot only while main still enables overlap.")
    end = legacy.index("          # One dispatch even if its response is ambiguous;", start)
    legacy = legacy[:start] + legacy[end:]
    replace('--ref main -f after_failure=1 "${extra[@]}"; then\n', '--ref main -f after_failure=1; then\n')
    return legacy


class GateCommandTest(unittest.TestCase):
    def invoke(self, *, enabled=False, slot="a", error=None, attempt="1", now=4200):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "job-start").write_text("0")
            env = metadata(OVERLAP_SLOT=slot, GITHUB_RUN_ATTEMPT=attempt, RUNNER_TEMP=str(root),
                           GITHUB_OUTPUT=str(root / "output"), GITHUB_ENV=str(root / "env"))
            budget = overlap.work_budget
            with patch.object(overlap, "enabled", return_value=enabled), patch.dict(os.environ, env), \
                    patch.object(overlap, "handover", side_effect=error) as gate, \
                    patch.object(overlap, "work_budget", side_effect=lambda temp, **kw: budget(temp, wall=lambda: now, **kw)), \
                    redirect_stdout(io.StringIO()):
                overlap.main("gate")
            read = lambda name: (root / name).read_text() if (root / name).exists() else ""
            return gate.call_count, read("output"), read("env"), read("loop-deadline")

    def test_only_slots_gate_even_with_switch_off(self):
        for enabled in (False, True):
            for slot in ("", "invalid"):
                self.assertEqual(self.invoke(enabled=enabled, slot=slot), (0, "", "", ""))
            for slot in ("a", "b"):
                calls, output, env, deadline = self.invoke(enabled=enabled, slot=slot)
                self.assertEqual((calls, output), (1, "ready=1\n"))
                self.assertIn("BATCH_OVERLAP_MINUTES=200", env)
                self.assertIn("BATCH_OVERLAP_SITE_AFTER=4200", env)
                self.assertEqual(int(deadline), 4200 + 280 * 60)

    def test_timeout_or_rerun_ends_successfully_without_work(self):
        for error in (TimeoutError("gate bound"), OSError("API unavailable")):
            self.assertEqual(self.invoke(error=error)[1:3], ("ready=0\n", ""))
        self.assertEqual(self.invoke(attempt="2")[:3], (0, "ready=0\n", ""))

    def test_post_gate_budget_reserves_tail_and_real_job_limit(self):
        with tempfile.TemporaryDirectory() as directory:
            temp = Path(directory)
            (temp / "job-start").write_text("0")
            for start in (600, 4500, 5400, 7200, 18000, 22400):
                for tail in ("", "bad", "004200", "999999", "0"):
                    minutes, after = overlap.work_budget(temp, wall=lambda: start, tail=tail)
                    deadline = int((temp / "loop-deadline").read_text())
                    self.assertLessEqual(deadline, 353 * 60)
                    self.assertEqual(after, int(tail) if tail.isdecimal() else 4200)
                    if minutes > 0:
                        self.assertLessEqual(start + minutes * 60 + after + 600, deadline)
                    if start <= 4200 and after <= 4200:
                        self.assertEqual(minutes, 200)

    def test_api_existing_token_read_only_and_bounded_calls(self):
        def gate(read, *args):
            self.assertEqual(read("runs/19", overlap.time.monotonic() + 60), {"id": 19})
        with tempfile.TemporaryDirectory() as directory:
            with patch.object(overlap, "enabled", return_value=False), patch.dict(os.environ,
                    metadata(OVERLAP_SLOT="a", GITHUB_OUTPUT=f"{directory}/output", GITHUB_ENV=f"{directory}/env")), \
                    patch.object(overlap, "handover", side_effect=gate), \
                    patch.object(overlap, "work_budget", return_value=(200, 4200)), \
                    patch.object(overlap.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b'{"id":19}')) as call:
                overlap.main("gate")
        self.assertEqual(call.call_args.args[0], ["gh", "api", "repos/o/r/actions/runs/19"])
        self.assertEqual(call.call_args.kwargs, {"capture_output": True, "timeout": 20, "check": True})


class WorkflowTest(unittest.TestCase):
    def test_off_path_yaml_matches_original_fixed_baseline(self):
        self.assertEqual(hashlib.sha256(legacy_workflow().encode()).hexdigest(),
                         "f4f9a70cf9bb1d886c9ceee08fb2b4c5db2c7b236b38bd433d6416bda6797807")

    def test_mode_excludes_requests_and_only_slot_runs_gate(self):
        switch = {"hashFiles('.github/batch-loop-overlap')": "hash"}
        self.assertFalse(expression(MODE))
        self.assertTrue(expression(MODE, **switch))
        for slot in ("", "invalid", "a", "b"):
            args = {**switch, "inputs.overlap_slot": slot}
            self.assertEqual(expression(GATE, **args), slot in ("a", "b"))
            for key, value in (("inputs.pr", "123"), ("inputs.dry_run", True), ("inputs.credit_only", True),
                               ("inputs.site_release", "123"), ("inputs.lane", "site-0"), ("github.ref", "other")):
                self.assertFalse(expression(MODE, **{**args, key: value}))
                self.assertFalse(expression(GATE, **{**args, key: value}))
        self.assertTrue(expression(GATE, **{"inputs.overlap_slot": "a"}))  # switch absent

    def test_admission_groups_maintainers_no_slots_and_unslotted_legacy_timeout(self):
        block = TEXT.split("\nconcurrency:\n", 1)[1].split("\njobs:", 1)[0]
        self.assertIn("cancel-in-progress: false", block)
        expr = block.split("${{ ")[1].split(" }}")[0]
        def evaluate(expr, **changes):
            values = {"inputs.lane": "", "inputs.overlap_slot": "", "inputs.pr": "", "inputs.dry_run": False,
                      "inputs.credit_only": False, "inputs.site_release": ""}
            for k, v in {**values, **changes}.items():
                expr = expr.replace(k, repr(v))
            expr = re.sub(r"!(?!=)", " not ", expr.replace("&&", " and ").replace("||", " or "))
            return eval(expr, {"__builtins__": {}, "format": str.format}, {})
        timeout = re.search(r"^    timeout-minutes: \$\{\{ (.*) \}\}$", TEXT, re.M)[1]
        for slot in ("", "a", "b", "invalid"):
            args = {"inputs.overlap_slot": slot}
            self.assertEqual(evaluate(expr, **args), f"batch-pr-slot-{slot}" if slot in ("a", "b") else "batch-pr")
            self.assertEqual(evaluate(timeout, **args), 360 if slot in ("a", "b") else 300)
            for key, value in (("inputs.pr", "123"), ("inputs.dry_run", True), ("inputs.credit_only", True), ("inputs.site_release", "123")):
                self.assertEqual(evaluate(expr, **{**args, key: value}), "batch-pr")
                self.assertEqual(evaluate(timeout, **{**args, key: value}), 300)
            for lane in ("site-0", "site-6", "gate", "mirror"):
                self.assertEqual(evaluate(expr, **{**args, "inputs.lane": lane}), f"batch-pr-{lane}")

    def test_generated_mirror_setup_keeps_admission_guard(self):
        result = subprocess.run([sys.executable, "-IB", str(ROOT / "tools/mirror_workflow.py"), "--check"],
                                capture_output=True, timeout=5)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_work_command_off_path_identical_and_slot_clock_excludes_stagger(self):
        old = next(line.strip() for line in legacy_workflow().splitlines() if "BATCH_LOOP_MINUTES=" in line)
        new = next(line.strip() for line in TEXT.splitlines() if "BATCH_LOOP_MINUTES=" in line)
        def invoke(line, **changes):
            assignments = line.rstrip(" \\").replace("${{ matrix.shard }}", "3")
            body = assignments + " python3 -Ic 'import os; print(os.environ[\"BATCH_LOOP_MINUTES\"], os.environ[\"SITE_DEADLINE_AFTER_LOOP\"])'"
            env = {**os.environ, "LOOP_START_DELAY": "3600", "SHARD_SITE_CLAIMS": "1", "SHARD_SITE_MAX": "10", "SHARD_SITE_AFTER": "",
                   "BATCH_OVERLAP_MINUTES": "", "BATCH_OVERLAP_SITE_AFTER": "", **changes}
            result = subprocess.run(["bash", "-ec", body], env=env, capture_output=True, timeout=5)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout
        self.assertEqual(invoke(old), b"140 4200\n")
        self.assertEqual(invoke(old), invoke(new))
        self.assertEqual(invoke(new, BATCH_OVERLAP_MINUTES="200", BATCH_OVERLAP_SITE_AFTER="4200"), b"200 4200\n")

    def test_admission_exit_skips_every_setup_cleanup_and_work_step(self):
        batch = TEXT.split("  batch:\n", 1)[1].split("  setup_retry:\n", 1)[0]
        steps = re.split(r"^      - (?:name:|uses:)", batch, flags=re.M)[1:]
        self.assertIn("Skip a redundant scheduled or pushed loop", steps[0])
        for step in steps[1:]:
            self.assertIn("if: ${{ steps.loop_admission.outputs.skip != '1'", step)
        retry = TEXT.split("  setup_retry:\n", 1)[1].split("    runs-on:", 1)[0]
        self.assertIn("needs.batch.result == 'failure'", retry)
        admission = step_block(TEXT, "Skip a redundant scheduled or pushed loop")
        for event in ("schedule", "push"):
            self.assertTrue(expression(admission, **{"github.event_name": event}))
        self.assertFalse(expression(admission))

    def test_gate_after_setup_timeout_skips_work_but_dispatch_stays_eligible(self):
        self.assertLess(TEXT.index("name: Heads of the restored open-batch map"), TEXT.index(GATE_START))
        self.assertIn("timeout-minutes: 80", GATE)
        work = step_block(TEXT, "Check and land the batch")
        successor = step_block(TEXT, "Start the next loop")
        self.assertTrue(expression(work))
        self.assertFalse(expression(work, **{"steps.loop_handover.outputs.ready": "0"}))
        self.assertTrue(expression(successor, **{"steps.loop_handover.outputs.ready": "0", "steps.work.outcome": "skipped"}))
        self.assertFalse(expression(successor, **{"steps.work.outcome": "skipped"}))

    def test_disabled_successor_script_executes_byte_identical_legacy_behavior(self):
        old, new = [script(t, "Start the next loop") for t in (legacy_workflow(), TEXT)]
        self.assertTrue(new.endswith(old))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "work-start").write_text("0")
            (root / "job-start").write_text("0")
            stubs = {"date": "echo 3600", "timeout": 'shift; exec "$@"',
                     "gh": 'echo "$*" >> "$RUNNER_TEMP/calls"; if [[ $1 == run ]]; then echo 0; fi',
                     "python3": 'echo unexpected-python >&2; exit 99'}
            for name, body in stubs.items():
                file = root / name
                file.write_text("#!/bin/bash\n" + body + "\n")
                file.chmod(0o755)
            results = []
            for body, mode, pr in ((old, "", ""), (new, "", ""), (new, "0", ""), (new, "1", "123")):
                (root / "calls").write_text("")
                env = {**os.environ, "PATH": f"{root}:" + os.environ["PATH"], "RUNNER_TEMP": str(root),
                       "PR": pr, "SHARD": "5", "LOOP_OVERLAP": mode, "GATE_READY": ""}
                body = body.replace("${{ github.repository }}", "o/r").replace("${{ github.run_id }}", "20")
                result = subprocess.run(["bash", "-e", "-c", body], env=env, capture_output=True, timeout=5)
                results.append((result.returncode, result.stdout, result.stderr, (root / "calls").read_text()))
            for result in results[1:]:
                self.assertEqual(results[0], result)
            self.assertEqual(results[0][0], 0)
            self.assertTrue(results[0][3].endswith("workflow run batch-pr.yml -R o/r --ref main\n"))

    def test_exact_switch_and_disabled_cli_has_no_effect(self):
        self.assertFalse((ROOT / overlap.SWITCH).exists())
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".github").mkdir()
            switch = root / overlap.SWITCH
            for value in (None, b"", b"off", b" on", b"on ", b"on\n\n", b"on\r\n", b"ON", b"on # yes"):
                if value is not None:
                    switch.write_bytes(value)
                self.assertFalse(overlap.enabled(switch))
                for command, expected in (("gate", b""), ("successor", b""), ("mode", b"enabled=0\n")):
                    result = subprocess.run([sys.executable, "-I", str(ROOT / "tools/batch_loop_overlap.py"), command],
                                            cwd=root, env={}, capture_output=True, timeout=5)
                    self.assertEqual((result.returncode, result.stdout, result.stderr), (0, expected, b""))
            for value in (b"on", b"on\n"):
                switch.write_bytes(value)
                self.assertTrue(overlap.enabled(switch))


class AdmissionTest(unittest.TestCase):
    def exercise(self, flag=b"on", rows=None, error=None):
        body = script(TEXT, "Skip a redundant scheduled or pushed loop")
        code = body.split("<<'PY_ADMISSION'\n", 1)[1].split("\nPY_ADMISSION", 1)[0]
        calls = []
        def api(argv, **kwargs):
            calls.append(argv[-1])
            self.assertLessEqual(kwargs["timeout"], 20)
            if "contents/" in argv[-1]:
                if flag is None:
                    raise subprocess.CalledProcessError(1, argv, stderr=b'gh: Not Found (HTTP 404)')
                if error:
                    raise error
                data = {"content": base64.b64encode(flag).decode()}
            else:
                status = argv[-1].split("status=")[1].split("&")[0]
                selected = [r for r in (rows or [run(20)]) if r['status'] == status]
                page = int(argv[-1].split("&page=")[1])
                data = {"total_count": len(selected), "workflow_runs": selected[(page-1)*100:page*100]}
            return subprocess.CompletedProcess(argv, 0, json.dumps(data).encode())
        with tempfile.TemporaryDirectory() as directory, patch.dict(os.environ, metadata(GITHUB_OUTPUT=f"{directory}/out")), \
                patch.object(subprocess, "run", side_effect=api), redirect_stdout(io.StringIO()):
            exec(compile(code, "workflow-admission", "exec"), {})
            file = Path(directory) / "out"
            return file.read_text() if file.exists() else "", calls

    def test_absent_or_invalid_switch_only_reads_flag_and_preserves_legacy_setup(self):
        for flag in (None, b"", b"off", b"on\n\n", b"on\r\n", b" on"):
            output, calls = self.exercise(flag)
            self.assertEqual(output, "")
            self.assertEqual(len(calls), 1)

    def test_other_active_loop_any_age_slot_or_order_exits_successfully_before_setup(self):
        for status in ("queued", "in_progress", "pending", "waiting", "requested"):
            for rid in (19, 21):
                for slot in ("", "a", "b"):
                    rows = [run(20), run(rid, status=status, overlap_slot=slot, created_at="2020-01-01T00:00:00Z")]
                    self.assertEqual(self.exercise(rows=rows)[0], "skip=1\n")
        rows = [run(20), run(19, display_title="batch-pr site lane gate"), run(18, status="completed")]
        self.assertEqual(self.exercise(rows=rows)[0], "")

    def test_active_loop_on_second_page_and_unknown_admission(self):
        rows = [run(200-i, display_title="batch-pr site lane site-0") for i in range(100)] + [run(20), run(19)]
        self.assertEqual(self.exercise(rows=rows)[0], "skip=1\n")
        self.assertEqual(self.exercise(error=OSError("API unavailable"))[0], "skip=1\n")
        self.assertEqual(self.exercise(rows=[run(20), run(19, display_title=None)])[0], "skip=1\n")


if __name__ == "__main__":
    unittest.main()
