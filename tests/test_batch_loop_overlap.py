"""Offline workflow contract and fake-clock Actions API handover tests."""
import hashlib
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
            "display_title": "batch-pr", **changes}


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
                self.assertIn(f"old shard {shard} ended", logs[-1])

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

    def test_completed_run_with_unreadable_jobs_does_not_certify_chain(self):
        def response(route, now):
            if route == "runs/19":
                return run(19, status="completed", conclusion="cancelled")
            raise OSError("jobs unavailable")
        with self.assertRaisesRegex(TimeoutError, "no work authorized"):
            self.exercise(response)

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
    def test_previous_loop_behind_a_page_of_lanes_and_newer_pending_run(self):
        rows = [{**run(n), "display_title": "batch-pr site lane site-0"}
                for n in range(202, 102, -1)]
        rows[0] = {**run(202), "status": "pending"}
        rows[1] = run(201)
        calls = []

        def read(route):
            calls.append(route)
            return {"total_count": 101, "workflow_runs": rows if route.endswith("page=1") else [run(102)]}

        self.assertEqual(overlap.previous_loop(read, "o/r", 201, 201), 102)
        self.assertEqual(len(calls), 2)

    def test_first_loop_requires_complete_listing(self):
        self.assertIsNone(overlap.previous_loop(lambda _: {"total_count": 1, "workflow_runs": [run(20)]},
                                               "o/r", 20, 20))
        for data in ({"total_count": 2, "workflow_runs": [run(20)]},
                     {"total_count": 1, "workflow_runs": [run(19)]},
                     {"total_count": 1000, "workflow_runs": [run(20), run(19)]},
                     {"total_count": 2, "workflow_runs": [run(20), run(19, display_title=None)]},
                     {"total_count": 3, "workflow_runs": [run(20), run(20), run(19)]}):
            with self.subTest(data=data), self.assertRaises(ValueError):
                overlap.previous_loop(lambda _: data, "o/r", 20, 20)

    def test_jobs_on_later_page_and_truncation(self):
        rows = [job(3, "completed", id=n, name=f"other {n}") for n in range(1, 101)]

        def read(route):
            return {"total_count": 101, "jobs": rows if route.endswith("page=1") else [job(3, "completed")]}

        self.assertTrue(overlap.shard_ended(read, 19, 1, 3))
        with self.assertRaises(ValueError):
            overlap.shard_ended(lambda _: {"total_count": 2, "jobs": [job(3, "completed")]}, 19, 1, 3)


class ChainTest(unittest.TestCase):
    def wait(self, current, response, *, shard=3, rows=None):
        clock, calls = Clock(), []
        rows = rows or [run(22, overlap_slot="b"), run(21, event="schedule"), run(20, overlap_slot="a")]
        def read(route, deadline):
            self.assertGreater(deadline, clock.t)
            calls.append((clock.t, route))
            if route.startswith("workflows/"):
                return {"total_count": len(rows), "workflow_runs": rows}
            return response(route, clock.t)
        overlap.handover(read, "o/r", current, current, shard, now=clock.now, sleep=clock.sleep,
                         log=lambda _: None, discovery_seconds=30, shard_seconds=120, total_seconds=210)
        return clock.t, calls

    def test_scheduled_run_between_slots_waits_and_successor_cannot_skip_its_gate(self):
        for shard in range(6):
            with self.subTest(shard=shard):
                def response(route, t):
                    rid = int(route.split("/")[1])
                    if "/jobs?" not in route:
                        return run(rid)
                    finish = 60 if rid == 20 else 90
                    # At t < 60 the scheduled run is in its OWN gate. Afterwards
                    # it works until t=90. Both intervals must block slot b.
                    steps = [{"name": overlap.GATE_NAME,
                              "status": "in_progress" if rid == 21 and t < 60 else "completed",
                              "conclusion": None if rid == 21 and t < 60 else "success"}]
                    return {"total_count": 1, "jobs": [job(shard, "completed" if t >= finish else "in_progress",
                                                           run_id=rid, steps=steps)]}
                self.assertEqual(self.wait(21, response, shard=shard)[0], 60)
                elapsed, calls = self.wait(22, response, shard=shard)
                self.assertEqual(elapsed, 90)
                self.assertFalse(any(route.startswith("runs/20") for _, route in calls))

    def test_cancelled_or_failed_predecessor_carries_its_gate_instead_of_releasing(self):
        for gate in ("cancelled", "failure", "skipped", "missing-index"):
            with self.subTest(gate=gate):
                def response(route, t):
                    rid = int(route.split("/")[1])
                    if "/jobs?" not in route:
                        return run(rid, status="completed" if rid == 21 else "in_progress")
                    if rid == 21:
                        jobs = [] if gate == "missing-index" else [job(3, "completed", run_id=21,
                            steps=[{"name": overlap.GATE_NAME, "status": "completed", "conclusion": gate}])]
                    else:
                        jobs = [job(3, "completed" if t >= 90 else "in_progress", run_id=20)]
                    return {"total_count": len(jobs), "jobs": jobs}
                elapsed, calls = self.wait(22, response)
                self.assertEqual(elapsed, 90)
                self.assertTrue(any(route.startswith("runs/20/") for _, route in calls))

    def test_legacy_completed_work_is_rollout_boundary_but_missing_steps_are_unknown(self):
        legacy = job(3, "completed", steps=[{"name": overlap.WORK_NAME,
                                           "status": "completed", "conclusion": "success"}])
        self.assertFalse(overlap.certifies_chain(legacy, False))
        self.assertTrue(overlap.certifies_chain(legacy, True))
        del legacy["steps"]
        with self.assertRaises(KeyError):
            overlap.certifies_chain(legacy, True)
        self.assertFalse(overlap.certifies_chain(None, True))

    def test_rerun_cannot_reenter_an_already_released_chain(self):
        with patch.object(overlap, "enabled", return_value=True), \
                patch.dict(os.environ, {"GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "20",
                                     "GITHUB_RUN_NUMBER": "20", "GITHUB_RUN_ATTEMPT": "2", "SHARD": "3"}), \
                patch.object(overlap, "handover") as gate:
            with self.assertRaisesRegex(ValueError, "historical reruns"):
                overlap.main("gate")
            gate.assert_not_called()


class SuccessorTest(unittest.TestCase):
    def exercise(self, slot="", *, rows=None, shards=(0,), attempts=(1,), fail=False, times=(0, 0, 3600), pr=""):
        dispatched, reads = [], []
        rows = rows or [run(20), run(19)]  # the older run is STILL DRAINING
        def read(route, deadline):
            reads.append(route)
            return {"total_count": len(rows), "workflow_runs": rows}
        def dispatch(new_slot, deadline):
            dispatched.append(new_slot)
            if fail:
                raise subprocess.TimeoutExpired("gh", 60)
        with tempfile.TemporaryDirectory() as directory:
            for shard in shards:
                # Shards have separate hosted runners: no shared filesystem.
                temp = Path(directory) / str(shard)
                temp.mkdir(exist_ok=True)
                (temp / "work-start").write_text(str(times[0]))
                (temp / "job-start").write_text(str(times[1]))
                for attempt in attempts:
                    overlap.successor(read, dispatch, "o/r", 20, 20, slot, shard, attempt, temp,
                                      pr=pr, now=lambda: 0, wall=lambda: times[2], log=lambda _: None)
        return dispatched, reads

    def test_alternation_and_only_shard_zero_once_per_run_at_its_drain_step(self):
        for slot, expected in (("", "a"), ("a", "b"), ("b", "a")):
            with self.subTest(slot=slot):
                dispatched, reads = self.exercise(slot, shards=(3, 1, 5, 0, 2, 4, 0), attempts=(1, 1, 2))
                self.assertEqual(dispatched, [expected])
        step = TEXT.split("      - name: Start the next loop\n")[1].split("      - name: Start this lane again")[0]
        self.assertIn("steps.work.outcome != 'skipped'", step)
        self.assertIn("!cancelled()", step)
        self.assertIn("[[ $SHARD == 0 ]] || exit 0", step)
        self.assertLess(TEXT.index("id: work\n"), TEXT.index("id: outbox_up3\n"))
        self.assertLess(TEXT.index("id: outbox_up3\n"), TEXT.index("      - name: Start the next loop\n"))
        self.assertLess(TEXT.index("      - name: Start the next loop\n"), TEXT.index("  setup_retry:\n"))
        self.assertNotIn("needs:", step)  # still per-shard, never waits for the matrix

    def test_ambiguous_dispatch_is_not_retried_and_old_attempt_never_dispatches(self):
        self.assertEqual(self.exercise(fail=True, attempts=(1, 1, 2))[0], ["a"])
        self.assertEqual(self.exercise(attempts=(2,))[0:2], ([], []))

    def test_newer_scheduled_or_slot_run_suppresses_duplicate_successor(self):
        for event in ("schedule", "push", "workflow_dispatch"):
            for status in ("queued", "pending", "in_progress", "completed"):
                rows = [run(21, event=event, status=status), run(20), run(19)]
                self.assertEqual(self.exercise(rows=rows)[0], [])
        rows = [run(21, display_title="batch-pr site lane gate"), run(20), run(19)]
        self.assertEqual(self.exercise(rows=rows)[0], ["a"])
        self.assertEqual(self.exercise(rows=[run(19)])[0], [])  # incomplete discovery

    def test_existing_short_work_and_job_deadline_limits(self):
        for times in ((0, 0, 1799), (0, 0, 293 * 60)):
            self.assertEqual(self.exercise(times=times)[0:2], ([], []))
        self.assertEqual(self.exercise(times=(0, 0, 1800))[0], ["a"])
        self.assertEqual(self.exercise(times=(0, 0, 1799), pr="123")[0], ["a"])

    def test_dispatch_argv_uses_alternated_slot_and_existing_token(self):
        def invoke(read, dispatch, *args, **kwargs):
            dispatch("b", overlap.time.monotonic() + 90)
        with patch.object(overlap, "enabled", return_value=True), \
                patch.dict(os.environ, {"GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "20",
                    "GITHUB_RUN_NUMBER": "20", "GITHUB_RUN_ATTEMPT": "1", "SHARD": "0", "RUNNER_TEMP": "/tmp"}), \
                patch.object(overlap, "successor", side_effect=invoke), \
                patch.object(overlap.subprocess, "run") as call:
            overlap.main("successor")
        self.assertEqual(call.call_args.args[0], ["gh", "workflow", "run", "batch-pr.yml", "-R", "o/r",
                                               "--ref", "main", "-f", "overlap_slot=b"])
        self.assertEqual(call.call_args.kwargs, {"timeout": 60, "check": True})


def legacy_workflow():
    """Reverse only the reviewed YAML edits, retaining the original fixed SHA."""
    before, after = TEXT.split(MODE_START)
    legacy = before + WORK_START + after.split(WORK_START, 1)[1]
    def remove(text):
        nonlocal legacy
        if legacy.count(text) != 1:
            raise AssertionError(f"expected exactly one declared edit: {text!r}")
        legacy = legacy.replace(text, "", 1)
    remove('      overlap_slot: { description: \'Optional "a" or "b"; set only by "Start the next loop"\', required: false }\n')
    remove("(inputs.overlap_slot == 'a' || inputs.overlap_slot == 'b') && format('batch-pr-slot-{0}', inputs.overlap_slot) || ")
    remove("          LOOP_OVERLAP: ${{ steps.loop_overlap.outputs.enabled }}\n"
           "          OVERLAP_SLOT: ${{ inputs.overlap_slot || '' }}\n"
           "          SHARD: ${{ matrix.shard }}\n")
    remove(OVERLAP_DISPATCH)
    remove("          OVERLAP_SLOT: ${{ inputs.overlap_slot || '' }}\n")
    remove(RETRY_SLOT)
    # Match the complete unique command suffix, never a site-lane array.
    retry = '--ref main -f after_failure=1 "${extra[@]}"; then\n'
    if legacy.count(retry) != 1:
        raise AssertionError("expected exactly one retry slot edit")
    legacy = legacy.replace(retry, '--ref main -f after_failure=1; then\n', 1)
    return legacy


OVERLAP_DISPATCH = '''          # Already a per-shard drain step, after work and outbox uploads, not a
          # run-end job. Keep that point: shard 0 alone starts an overlap successor,
          # once on attempt 1, even while the other indices are still draining.
          if [[ ${LOOP_OVERLAP:-} == 1 ]]; then
            [[ $SHARD == 0 ]] || exit 0
            python3 -I -u tools/batch_loop_overlap.py successor
            exit 0
          fi
'''
RETRY_SLOT = '''          # A replacement keeps its admission group, even without a checkout.
          # Empty/invalid slot: the old dispatch argv is unchanged.
          extra=()
          case ${OVERLAP_SLOT:-} in a|b) extra=(-f "overlap_slot=$OVERLAP_SLOT");; esac
'''


class WorkflowTest(unittest.TestCase):
    def test_off_path_yaml_matches_fixed_baseline_after_only_declared_edits(self):
        legacy = legacy_workflow()
        # Fixed original SHA, not HEAD and not a newly blessed snapshot. Only
        # explicitly enumerated Round 1/2 additions are reversed; the entire
        # remaining workflow, lane logic, work budgets and dispatches must match.
        self.assertEqual(hashlib.sha256(legacy.encode()).hexdigest(),
                         "f4f9a70cf9bb1d886c9ceee08fb2b4c5db2c7b236b38bd433d6416bda6797807")

    def test_absent_switch_skips_mode_and_every_nonlane_main_run_can_gate(self):
        expr = re.search(r"^        if: \$\{\{ (.*) \}\}$", MODE, re.M)[1]
        def eligible(**changes):
            values = {"github.ref": "refs/heads/main", "inputs.lane": "",
                      "hashFiles('.github/batch-loop-overlap')": ""}
            expression = expr
            for key, value in {**values, **changes}.items():
                expression = expression.replace(key, repr(value))
            expression = re.sub(r"!(?!=)", " not ", expression.replace("&&", " and "))
            return bool(eval(expression.strip(), {"__builtins__": {}}, {}))
        self.assertFalse(eligible())
        switch = {"hashFiles('.github/batch-loop-overlap')": "file-hash"}
        self.assertTrue(eligible(**switch))
        for key, value in (("inputs.lane", "site-0"), ("inputs.lane", "gate"), ("inputs.lane", "mirror"),
                           ("github.ref", "refs/heads/other")):
            self.assertFalse(eligible(**{**switch, key: value}))
        self.assertIn("if: ${{ steps.loop_overlap.outputs.enabled == '1' }}", GATE)
        self.assertNotIn("inputs.overlap_slot", MODE + GATE)
        self.assertNotIn("inputs.pr", MODE + GATE)  # maintainer runs cannot break the chain

    def test_only_three_nonlane_admission_groups_and_unchanged_existing_triggers(self):
        block = TEXT.split("\nconcurrency:\n", 1)[1].split("\njobs:", 1)[0]
        self.assertIn("cancel-in-progress: false", block)
        expr = block.split("${{ ")[1].split(" }}")[0]
        def group(lane="", slot=""):
            expression = expr.replace("inputs.lane", repr(lane)).replace("inputs.overlap_slot", repr(slot))
            expression = expression.replace("&&", " and ").replace("||", " or ")
            return eval(expression, {"__builtins__": {}, "format": str.format}, {})
        for event in ("schedule", "push", "workflow_dispatch", "normal successor", "setup retry"):
            with self.subTest(event=event):
                self.assertEqual(group(), "batch-pr")
        for slot in ("", "a", "b", "invalid"):
            for lane in ("site-0", "site-6", "gate", "mirror"):
                self.assertEqual(group(lane, slot), f"batch-pr-{lane}")
        self.assertEqual({group(slot=s) for s in ("", "a", "b", "invalid")},
                         {"batch-pr", "batch-pr-slot-a", "batch-pr-slot-b"})
        self.assertEqual(group(slot="a"), "batch-pr-slot-a")
        self.assertEqual(group(slot="b"), "batch-pr-slot-b")
        # Concurrency is one RUNNING plus one pending per group, not three total
        # run records. The gate tests below cover safety across these groups.

    def test_gate_after_all_setup_and_failure_blocks_work(self):
        self.assertLess(TEXT.index("name: Heads of the restored open-batch map"), TEXT.index(GATE_START))
        self.assertIn("GH_TOKEN: ${{ github.token }}", GATE)
        self.assertIn("timeout-minutes: 80", GATE)
        self.assertNotIn("continue-on-error", GATE)
        work = TEXT.split(WORK_START, 1)[1].split("        env:", 1)[0]
        self.assertIn("if: ${{ steps.stagger.outputs.past != '1' }}", work)  # implicit success()
        self.assertNotRegex(work, r"always\(|cancelled\(|failure\(")

    def test_disabled_successor_script_is_identical_and_executes_original_dispatch(self):
        def script(text):
            block = text.split("      - name: Start the next loop\n")[1].split("      - name: Start this lane again")[0]
            body = block.split("        run: |\n")[1]
            return "\n".join(line[10:] for line in body.splitlines()) + "\n"
        old = script(legacy_workflow())
        new = script(TEXT)
        prefix = "\n".join(line[10:] for line in OVERLAP_DISPATCH.splitlines()) + "\n"
        self.assertEqual(new.removeprefix(prefix), old)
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
            for body, mode in ((old, ""), (new, ""), (new, "0")):
                (root / "calls").write_text("")
                env = {**os.environ, "PATH": f"{root}:" + os.environ["PATH"], "RUNNER_TEMP": str(root),
                       "PR": "", "SHARD": "0", "LOOP_OVERLAP": mode}
                body = body.replace("${{ github.repository }}", "o/r").replace("${{ github.run_id }}", "20")
                result = subprocess.run(["bash", "-e", "-c", body], env=env, capture_output=True, timeout=5)
                results.append((result.returncode, result.stdout, result.stderr, (root / "calls").read_text()))
            self.assertEqual(results[0], results[1])
            self.assertEqual(results[0], results[2])
            self.assertEqual(results[0][0], 0)
            self.assertTrue(results[0][3].endswith("workflow run batch-pr.yml -R o/r --ref main\n"))

    def test_exact_switch_and_disabled_cli_has_no_effect(self):
        self.assertFalse((ROOT / overlap.SWITCH).exists())  # rollout remains OFF
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".github").mkdir()
            switch = root / overlap.SWITCH
            for value in (None, b"", b"off", b" on", b"on ", b"on\n\n", b"on\r\n", b"ON", b"on # yes"):
                if value is not None:
                    switch.write_bytes(value)
                self.assertFalse(overlap.enabled(switch))
                # No env, gh, token or metadata available: disabled must be silent
                # and exit successfully without touching the directory.
                result = subprocess.run([sys.executable, "-I", str(ROOT / "tools/batch_loop_overlap.py")],
                                        cwd=root, env={}, capture_output=True, timeout=5)
                self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b"", b""))
                result = subprocess.run([sys.executable, "-I", str(ROOT / "tools/batch_loop_overlap.py"), "mode"],
                                        cwd=root, env={}, capture_output=True, timeout=5)
                self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b"enabled=0\n", b""))
                result = subprocess.run([sys.executable, "-I", str(ROOT / "tools/batch_loop_overlap.py"), "successor"],
                                        cwd=root, env={}, capture_output=True, timeout=5)
                self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b"", b""))
            for value in (b"on", b"on\n"):
                switch.write_bytes(value)
                self.assertTrue(overlap.enabled(switch))
                result = subprocess.run([sys.executable, "-I", str(ROOT / "tools/batch_loop_overlap.py"), "mode"],
                                        cwd=root, env={}, capture_output=True, timeout=5)
                self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b"enabled=1\n", b""))
            result = subprocess.run([sys.executable, "-I", str(ROOT / "tools/batch_loop_overlap.py")],
                                    cwd=root, env={}, capture_output=True, timeout=5)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b"no work authorized", result.stderr)

    def test_api_uses_existing_token_read_only_and_bounded_calls(self):
        def handover(read, *args):
            self.assertEqual(read("runs/19", overlap.time.monotonic() + 60), {"id": 19})

        with patch.object(overlap, "enabled", return_value=True), patch.dict(os.environ, {
                "GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "20", "GITHUB_RUN_NUMBER": "20", "GITHUB_RUN_ATTEMPT": "1", "SHARD": "3"}), \
                patch.object(overlap, "handover", side_effect=handover), \
                patch.object(overlap.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b'{"id":19}')) as call:
            overlap.main()
        self.assertEqual(call.call_args.args[0], ["gh", "api", "repos/o/r/actions/runs/19"])
        self.assertEqual(call.call_args.kwargs, {"capture_output": True, "timeout": 20, "check": True})

if __name__ == "__main__":
    unittest.main()
