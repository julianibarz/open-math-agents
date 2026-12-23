"""Offline regressions for REST call reservations and round-scoped pull reuse."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "site_rest_read", Path(__file__).resolve().parents[1] / "tools/site_rest_read.py")
rest = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rest)


class BudgetTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.cache = Path(self.tmp.name)
        env = patch.dict(os.environ, {
            "REPO": "o/r", "GITHUB_TOKEN": "ghs_job_fixture",
            "SITE_REST_BUDGET_DIR": str(self.cache / "budgets"),
            "SITE_REST_FLOOR": "3000", "SITE_REST_MAX_CALLS": "200"})
        env.start()
        self.addCleanup(env.stop)

    def reader(self, remaining=None, round_id="round"):
        api = rest.Reader("unused", self.cache, round_id, 30)
        if remaining is not None:
            api.state = {"remaining": remaining, "reset": time.time() + 3600,
                         "window_started": time.time(), "used": 0}
            api.persist()
        return api

    def test_interrupted_call_cannot_spend_last_allowance_twice(self):
        for error in (subprocess.TimeoutExpired("curl", 25), KeyboardInterrupt()):
            with self.subTest(error=type(error).__name__):
                api = self.reader(3001)
                with patch.object(rest.subprocess, "run", side_effect=error) as curl:
                    with self.assertRaises(type(error)):
                        api.get("git/ref/heads/main")
                    next_round = self.reader()
                    with self.assertRaises(rest.obj.NoAnswer):
                        next_round.get("git/ref/heads/main")
                    self.assertEqual(curl.call_count, 1)
                state = json.loads(api.state_path.read_text())
                self.assertEqual((state["used"], state["remaining"]), (1, 3000))

    @staticmethod
    def headerless(args, **kwargs):
        Path(args[args.index("--dump-header") + 1]).write_text("HTTP/2 503\n\n")
        Path(args[args.index("--output") + 1]).write_text("{}")
        return subprocess.CompletedProcess(args, 0)

    def test_headerless_failure_keeps_debit_and_backs_off_without_burning_cap(self):
        api = self.reader(4500)
        with patch.object(rest.subprocess, "run", side_effect=self.headerless) as curl:
            with self.assertRaises(rest.obj.NoAnswer):
                api.get("git/ref/heads/main")
            with self.assertRaises(rest.obj.NoAnswer):
                self.reader().get("git/ref/heads/main")
            self.assertEqual(curl.call_count, 1)
        state = json.loads(api.state_path.read_text())
        self.assertEqual((state["used"], state["remaining"]), (1, 4499))
        self.assertGreater(state["wait_until"], time.time() + 50)
        state["wait_until"] = 0
        rest.save(api.state_path, json.dumps(state).encode())
        with patch.object(rest.subprocess, "run", side_effect=self.headerless) as curl:
            with self.assertRaises(rest.obj.NoAnswer):
                self.reader().get("git/ref/heads/main")
            self.assertEqual(curl.call_count, 1)
        self.assertEqual(json.loads(api.state_path.read_text())["used"], 2)

    def test_unknown_response_near_floor_stays_blocked_after_backoff(self):
        api = self.reader(3001)
        with patch.object(rest.subprocess, "run", side_effect=self.headerless):
            with self.assertRaises(rest.obj.NoAnswer):
                api.get("git/ref/heads/main")
        state = json.loads(api.state_path.read_text())
        state["wait_until"] = 0
        rest.save(api.state_path, json.dumps(state).encode())
        with patch.object(rest.subprocess, "run") as curl:
            with self.assertRaises(rest.obj.NoAnswer):
                self.reader().get("git/ref/heads/main")
            curl.assert_not_called()

    @staticmethod
    def pull_response(number=1, head="a" * 40, state="open"):
        def respond(args, **kwargs):
            Path(args[args.index("--dump-header") + 1]).write_text(
                f"HTTP/2 200\nX-RateLimit-Remaining: 4999\nX-RateLimit-Reset: {int(time.time()) + 3600}\n\n")
            Path(args[args.index("--output") + 1]).write_text(json.dumps(
                {"number": number, "state": state, "head": {"sha": head}}))
            return subprocess.CompletedProcess(args, 0)
        return respond

    def test_200_pull_reads_share_one_call_only_within_the_round(self):
        # Separate Readers model separate blocker processes using one disk cache.
        with patch.object(rest, "log"), patch.object(
                rest.subprocess, "run", side_effect=self.pull_response()) as curl:
            for _ in range(200):
                self.assertEqual(self.reader().get("pulls/1")["head"]["sha"], "a" * 40)
            self.assertEqual(curl.call_count, 1)
            curl.side_effect = self.pull_response(head="b" * 40, state="closed")
            for _ in range(200):
                answer = self.reader(round_id="next").get("pulls/1")
                self.assertEqual((answer["head"]["sha"], answer["state"]), ("b" * 40, "closed"))
            self.assertEqual(curl.call_count, 2)
            curl.side_effect = self.pull_response(number=2)
            self.assertEqual(self.reader(round_id="next").get("pulls/2")["number"], 2)
            self.assertEqual(curl.call_count, 3)
        self.assertEqual(json.loads(self.reader().state_path.read_text())["used"], 3)

    def test_invalid_pull_answer_is_not_cached(self):
        with patch.object(rest.subprocess, "run", side_effect=self.pull_response(number=2)) as curl:
            with self.assertRaises(rest.obj.NoAnswer):
                self.reader().get("pulls/1")
            curl.side_effect = self.pull_response()
            self.assertEqual(self.reader().get("pulls/1")["number"], 1)
            self.assertEqual(self.reader().get("pulls/1")["number"], 1)
            self.assertEqual(curl.call_count, 2)


if __name__ == "__main__":
    unittest.main()
