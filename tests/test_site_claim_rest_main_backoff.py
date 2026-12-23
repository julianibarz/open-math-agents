"""Offline retry tests: fake curl and clocks, real shared budget files."""
import email.utils
import importlib.util
import json
import os
import random
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location(
    "reader", Path(__file__).resolve().parents[1] / ".github/site_claim_rest_main.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


class BackoffTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.now = 1800000000.0
        self.response = {}
        self.quota_remaining = None
        self.readers = 0
        for target, kwargs in (
            ("time.time", {"side_effect": lambda: self.now}),
            ("time.monotonic", {"side_effect": lambda: self.now}),
            ("random.uniform", {"return_value": 0.75}),
            ("time.sleep", {"side_effect": lambda seconds: setattr(self, "now", self.now + seconds)}),
            ("subprocess.run", {"side_effect": self.curl}),
            ("shared.log", {}),
            ("claim_log", {}),
        ):
            owner, _, name = target.rpartition(".")
            obj = random if owner == "random" else getattr(mod, owner) if owner else mod
            patcher = patch.object(obj, name, **kwargs)
            setattr(self, "mock_" + name, patcher.start())
            self.addCleanup(patcher.stop)
        env = patch.dict(os.environ, {
            "REPO": "o/r", "GITHUB_TOKEN": "ghs_job_fixture", "SHARD": "backoff",
            "SITE_CLAIM_REST_MAIN_BUDGET_DIR": str(self.root / "claim-alias"),
            "BATCH_MAP_REST_MAIN_BUDGET_DIR": str(self.root / "budget"),
            "SITE_CLAIM_REST_MAIN_FLOOR": "500", "SITE_CLAIM_REST_MAIN_HOUR": "60",
            "SITE_CLAIM_REST_MAIN_CALLS": "40", "SITE_CLAIM_REST_FIRST_CALLS": "60",
            "SITE_CLAIM_REST_FIRST": "0", "SITE_LANE_COUNT": "2",
            "SITE_CLAIM_REST_SHARDS": "6", "SITE_CLAIM_REST_MAIN_LANES": "8",
        })
        env.start()
        self.addCleanup(env.stop)

    def reader(self, claim=True):
        # New Reader and cache each time: only the runner budget carries state.
        self.readers += 1
        cache = self.root / str(self.readers)
        cache.mkdir()
        reader = mod.ClaimReader if claim else mod.Reader
        return reader(str(self.root), cache, 30)

    def curl(self, args, **kwargs):
        reply = self.response
        self.now += reply.get("elapsed", 0)
        if not reply.get("headerless"):
            headers = {"X-RateLimit-Limit": "5000", "X-RateLimit-Remaining": "4999",
                       "X-RateLimit-Reset": str(int(self.now + 3600)), **reply.get("headers", {})}
            if self.quota_remaining is not None:
                self.quota_remaining -= 1
                headers.update({"X-RateLimit-Limit": "1000",
                                "X-RateLimit-Remaining": str(self.quota_remaining)})
                self.assertGreaterEqual(self.quota_remaining, 500)
            for key in reply.get("omit_headers", ()):
                headers.pop(key, None)
            data = f"HTTP/2 {reply.get('status', 200)}\r\n"
            data += "".join(f"{k}: {v}\r\n" for k, v in headers.items()) + "\r\n"
            Path(args[args.index("--dump-header") + 1]).write_text(data)
        if "error" in reply:
            raise reply["error"]
        Path(args[args.index("--output") + 1]).write_text('{"ok": true}')
        return subprocess.CompletedProcess(args, reply.get("exit", 0))

    def fail_request(self):
        reader = self.reader()
        with self.assertRaises(mod.obj.NoAnswer):
            reader.get("fixture")
        self.assertEqual(reader.made, 1)
        return json.loads(reader.state_path.read_text())

    def test_actions_quota_floor_persists_across_readers(self):
        self.response = {"headers": {"X-RateLimit-Limit": "1000", "X-RateLimit-Remaining": "999"}}
        for _ in range(2):
            reader = self.reader()
            self.assertEqual(reader.get("fixture"), {"ok": True})
            self.assertEqual(reader.rate_floor(), 500)
        self.response["headers"]["X-RateLimit-Remaining"] = "499"
        with self.assertRaisesRegex(mod.obj.NoAnswer, "rate floor"):
            self.reader().get("fixture")
        calls = self.mock_run.call_count
        with self.assertRaisesRegex(mod.obj.NoAnswer, "rate floor"):
            self.reader().get("fixture")
        self.assertEqual(self.mock_run.call_count, calls)

    def test_map_and_claim_share_regular_budget_and_canonical_directory(self):
        with patch.dict(os.environ, {
                "BATCH_MAP_REST_MAIN_BUDGET_DIR": str(self.root / "shared"),
                "SITE_CLAIM_REST_FIRST": "1"}):
            # A map cannot consume the claim's first opportunity, even if that
            # environment flag is inherited. All regular calls count once.
            maps = self.reader(claim=False)
            claim = self.reader()
            self.assertEqual(maps.state_path, claim.state_path)
            for _ in range(40):
                maps.get("fixture")
            with patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "0"}):
                for _ in range(20):
                    claim.get("fixture")
                for kind in (True, False):
                    with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                        self.reader(claim=kind).get("fixture")
            state = json.loads(maps.state_path.read_text())
            self.assertEqual((state["used"], len(state["calls"])), (60, 60))
            self.assertFalse(state.get("first_runs"))
            self.assertEqual(self.mock_run.call_count, 60)

    def test_legacy_budget_alias_cannot_split_map_and_claim(self):
        with patch.dict(os.environ, {"RUNNER_NAME": "claim-test-" + self.root.name}):
            os.environ.pop("BATCH_MAP_REST_MAIN_BUDGET_DIR", None)
            maps = self.reader(claim=False)
            self.addCleanup(shutil.rmtree, maps.state_path.parent)
            claim = self.reader()
            self.assertEqual(maps.state_path, claim.state_path)
            self.assertNotIn("claim-alias", str(claim.state_path))
            maps.get("fixture")
            claim.get("fixture")
            self.assertEqual(claim.state["used"], 2)

    def test_first_calls_are_separate_but_regular_map_claim_pool_is_shared(self):
        with patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "1", "SITE_CLAIM_REST_FIRST_CALLS": "60"}):
            first = self.reader()
            for _ in range(60):
                first.get("fixture")
            maps, later = self.reader(claim=False), self.reader()
            self.assertEqual(first.state_path, maps.state_path)
            for _ in range(40):
                maps.get("fixture")
            for _ in range(20):
                later.get("fixture")
            for kind in (True, False):
                with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                    self.reader(claim=kind).get("fixture")
            state = json.loads(first.state_path.read_text())
            self.assertEqual((state["used"], len(state["calls"])), (60, 60))
            self.assertEqual(len(state["first_runs"]), 1)
            self.assertEqual(len(state["claim_first_calls"]), 60)
            self.assertEqual(self.mock_run.call_count, 120)

    def test_backoff_is_shared_between_map_and_claim(self):
        for failed_claim in (True, False):
            with self.subTest(claim=failed_claim):
                reader = self.reader(claim=failed_claim)
                reader.state_path.unlink(missing_ok=True)
                self.response = {"status": 429, "headers": {"Retry-After": "7200"}}
                with self.assertRaises(mod.obj.NoAnswer):
                    reader.get("fixture")
                calls = self.mock_run.call_count
                self.response = {}
                with self.assertRaisesRegex(mod.obj.NoAnswer, "Retry-After"):
                    self.reader(claim=not failed_claim).get("fixture")
                self.assertEqual(self.mock_run.call_count, calls)

    def test_rate_floor_bounds(self):
        reader = self.reader()
        for limit, expected in ((100, 500), (1000, 500), (5000, 2500), (50000, 25000)):
            reader.state["limit"] = limit
            self.assertEqual(reader.rate_floor(), expected)

    def test_hard_caps_shared_across_jobs(self):
        with patch.dict(os.environ, {"SITE_CLAIM_REST_MAIN_CALLS": "999",
                                     "SITE_CLAIM_REST_MAIN_HOUR": "999"}):
            first = self.reader()
            self.assertEqual((first.pass_cap, first.cap), (40, 60))
            for _ in range(40):
                first.get("fixture")
            with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                first.get("fixture")
            second = self.reader()
            for _ in range(20):
                second.get("fixture")
            with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                second.get("fixture")
            with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                self.reader().get("fixture")
            self.assertEqual(self.mock_run.call_count, 60)
            self.now += 3601
            self.assertEqual(self.reader().get("fixture"), {"ok": True})

    def test_first_allowance_is_once_across_slots_and_checkouts(self):
        with patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "1", "SITE_CLAIM_REST_FIRST_CALLS": "60"}):
            first, second = self.reader(), self.reader()
            for _ in range(60):
                first.get("fixture")
            with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                first.get("fixture")
            for _ in range(40):
                second.get("fixture")
            self.assertEqual((first.pass_cap, second.pass_cap), (60, 40))
            third = self.reader()
            for _ in range(20):
                third.get("fixture")
            with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                third.get("fixture")
            self.assertEqual(self.mock_run.call_count, 120)
            self.now += 3601
            later = self.reader()
            later.get("fixture")
            self.assertEqual(later.pass_cap, 40)  # rolling hour is not a new run

    def test_first_allowance_refuses_low_quota_after_discovery(self):
        with patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "1", "SITE_CLAIM_REST_FIRST_CALLS": "9999"}):
            reader = self.reader()
            self.response = {"headers": {"X-RateLimit-Limit": "1000", "X-RateLimit-Remaining": "501"}}
            reader.get("fixture")
            self.assertEqual(reader.pass_cap, 60)
            with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission"):
                reader.get("fixture")
            self.assertEqual(self.mock_run.call_count, 1)

    def test_default_first_allowance_is_60(self):
        with patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "1"}):
            os.environ.pop("SITE_CLAIM_REST_FIRST_CALLS", None)
            reader = self.reader()
            for _ in range(60):
                reader.get("fixture")
            self.assertEqual(reader.pass_cap, 60)
            with self.assertRaisesRegex(mod.obj.NoAnswer, "call/time cap"):
                reader.get("fixture")
            self.assertEqual(len(reader.state["claim_first_calls"]), 60)
            self.assertEqual(reader.state["used"], 0)

    def test_feasibility_refuses_before_spending_more(self):
        self.response = {"headers": {"X-RateLimit-Limit": "1000", "X-RateLimit-Remaining": "999"}}
        with patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "1"}):
            reader = self.reader()
            reader.get("compare/fixture")
            before = self.mock_run.call_count
            with self.assertRaisesRegex(mod.obj.NoAnswer, "import call lower bound"):
                reader.require_calls(60)
            self.assertEqual(self.mock_run.call_count, before)
            reader.require_calls(59)

    def test_lane_count_uses_workflow_site_lanes_plus_shards(self):
        cases = (({}, 8, 60), ({"SITE_LANE_COUNT": "7"}, 13, 38),
                 ({"SITE_CLAIM_REST_MAIN_LANES": "20"}, 20, 25),
                 ({"SITE_CLAIM_REST_MAIN_LANES": "1"}, 8, 60))
        for env, lanes, allowance in cases:
            with self.subTest(env=env), patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "1", **env}):
                reader = self.reader()
                reader.state.update(limit=1000, remaining=1000)
                reader.admit()
                self.assertEqual(reader.recovery_lanes, lanes)
                self.assertEqual(reader.first_cap, allowance)
                self.assertLessEqual(reader.floor + lanes * reader.first_cap, 1000)

    def test_known_insufficient_shared_quota_refuses_before_any_spend(self):
        for first in ("0", "1"):
            with self.subTest(first=first), patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": first}):
                reader = self.reader()
                reader.state_path.write_text(json.dumps({"limit": 1000, "remaining": 979}))
                before = self.mock_run.call_count
                with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission needs 980"):
                    reader.get("compare/fixture")
                self.assertEqual(reader.made, 0)
                self.assertEqual(self.mock_run.call_count, before)

    def test_allowance_shrinks_with_the_reported_limit_or_configured_floor(self):
        for limit, floor, allowance in ((700, 500, 25), (1000, 800, 25), (500, 500, 0)):
            with self.subTest(limit=limit, floor=floor):
                reader = self.reader()
                reader.configured_floor = floor
                reader.state.update(limit=limit, remaining=limit)
                if allowance:
                    reader.admit()
                else:
                    with self.assertRaisesRegex(mod.obj.NoAnswer, "rate floor"):
                        reader.admit()
                self.assertEqual(reader.first_cap, allowance)
                self.assertLessEqual(reader.floor + reader.recovery_lanes * reader.first_cap, limit)

    def test_concurrent_runner_imports_complete_or_refuse_before_spending(self):
        # Deterministic concurrency: each runner has its own stale ledger, all
        # pass admission before any bulk phase, then requests are interleaved.
        # This exercises real get/require_calls/request accounting and headers.
        for runners in (6, 8):
            for calls in (55, 60):
                for available in (1000, 980, 979):
                    with self.subTest(runners=runners, calls=calls, available=available):
                        self.quota_remaining = available
                        readers = []
                        for lane in range(runners):
                            name = f"r{runners}-c{calls}-q{available}-lane{lane}"
                            with patch.dict(os.environ, {"RUNNER_NAME": name, "SITE_CLAIM_REST_FIRST": "1"}):
                                reader = self.reader()
                                reader.end = self.now + 3600
                                reader.state_path.write_text(json.dumps({"limit": 1000, "remaining": available}))
                                if available < 980:
                                    with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission"):
                                        reader.get("compare/fixture")
                                    self.assertEqual(reader.made, 0)
                                else:
                                    reader.get("compare/fixture")
                                    self.assertFalse(reader.admitted)
                                    if available == 980:
                                        with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission"):
                                            reader.require_calls(calls - 1)
                                        self.assertEqual(reader.made, 1)
                                    else:
                                        reader.require_calls(calls - 1)
                                        readers.append(reader)
                        for call in range(1, calls):
                            for reader in readers:
                                reader.get(f"git/trees/{call}?recursive=1")
                        for reader in readers:
                            # Finishing at the floor must still allow the
                            # zero-call blob/transfer phase to publish the ref.
                            reader.require_calls(0)
                        self.assertTrue(all(reader.made == calls for reader in readers))
                        spent = runners if available == 980 else len(readers) * calls
                        self.assertEqual(self.quota_remaining, available - spent)
                        self.assertGreaterEqual(self.quota_remaining, 500)
                        self.assertEqual(len({reader.state_path for reader in readers}), len(readers))
        self.quota_remaining = None

    def test_stale_cached_quota_refuses_eight_runners_after_one_call(self):
        self.quota_remaining = 640
        readers = []
        for lane in range(8):
            with patch.dict(os.environ, {"RUNNER_NAME": f"stale-lane-{lane}", "SITE_CLAIM_REST_FIRST": "1"}):
                reader = self.reader()
                reader.state_path.write_text(json.dumps({"limit": 1000, "remaining": 990}))
                reader.get("compare/fixture")
                self.assertFalse(reader.admitted)
                readers.append(reader)
        for reader in readers:
            with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission needs 980"):
                reader.require_calls(55)
            with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission needs 980"):
                reader.get("fixture")
            self.assertFalse(reader.admitted)
            self.assertEqual(reader.made, 1)
            self.assertEqual(reader.floor, 500)
        self.assertEqual(self.mock_run.call_count, 8)
        self.assertEqual(self.quota_remaining, 632)
        self.assertGreaterEqual(self.quota_remaining, 500)

    def test_missing_cached_limit_uses_live_limit_for_admission(self):
        for remaining in (2699, 2980):
            with self.subTest(remaining=remaining), patch.dict(os.environ, {
                    "RUNNER_NAME": f"missing-limit-{remaining}", "SITE_CLAIM_REST_FIRST": "1"}):
                reader = self.reader()
                reader.state_path.write_text(json.dumps({"remaining": 2700}))
                self.response = {"headers": {"X-RateLimit-Limit": "5000",
                                             "X-RateLimit-Remaining": str(remaining)}}
                reader.get("compare/fixture")
                self.assertFalse(reader.admitted)
                self.assertEqual(reader.floor, 2500)
                if remaining < 2980:
                    with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission needs 2980"):
                        reader.require_calls(55)
                    with self.assertRaisesRegex(mod.obj.NoAnswer, "shared quota admission needs 2980"):
                        reader.get("fixture")
                    self.assertFalse(reader.admitted)
                else:
                    reader.require_calls(55)
                    self.assertTrue(reader.admitted)
                self.assertEqual(reader.made, 1)
        self.assertEqual(self.mock_run.call_count, 2)

    def test_cached_headers_cannot_replace_missing_live_headers(self):
        for missing in ("X-RateLimit-Limit", "X-RateLimit-Remaining"):
            with self.subTest(missing=missing), patch.dict(os.environ, {"RUNNER_NAME": missing}):
                reader = self.reader()
                reader.state_path.write_text(json.dumps({"limit": 5000, "remaining": 4999}))
                self.response = {"omit_headers": [missing]}
                if missing == "X-RateLimit-Remaining":
                    with self.assertRaisesRegex(mod.obj.NoAnswer, "rate headers unread"):
                        reader.get("compare/fixture")
                    self.now = reader.state["wait_until"]
                else:
                    reader.get("compare/fixture")
                with self.assertRaisesRegex(mod.obj.NoAnswer, "needs live rate headers"):
                    reader.require_calls(1)
                self.assertFalse(reader.admitted)
                self.assertEqual(reader.made, 1)
        self.assertEqual(self.mock_run.call_count, 2)

    def test_eight_new_runners_each_discover_quota_then_complete(self):
        self.quota_remaining = 1000
        readers = []
        for lane in range(8):
            with patch.dict(os.environ, {"RUNNER_NAME": f"fresh-lane-{lane}", "SITE_CLAIM_REST_FIRST": "1"}):
                reader = self.reader()
                reader.end = self.now + 3600
                reader.get("compare/fixture")
                readers.append(reader)
        for reader in readers:
            reader.require_calls(59)
        for call in range(59):
            for reader in readers:
                reader.get(f"git/trees/{call}?recursive=1")
        self.assertEqual(self.quota_remaining, 520)
        self.assertTrue(all(reader.made == 60 for reader in readers))

    def test_six_runners_refuse_unaffordable_import_before_tree_bursts(self):
        # Each runner has a separate ledger, but sees the same Actions quota.
        # A formerly individually affordable 95-call import must stop after
        # admission metadata instead of exhausting six incomplete imports.
        for lane in range(6):
            with patch.dict(os.environ, {"RUNNER_NAME": f"lane-{lane}", "SITE_CLAIM_REST_FIRST": "1"}):
                self.response = {"headers": {"X-RateLimit-Limit": "1000", "X-RateLimit-Remaining": str(999 - lane)}}
                reader = self.reader()
                reader.get("compare/fixture")
                with self.assertRaisesRegex(mod.obj.NoAnswer, "import call lower bound"):
                    reader.require_calls(94)
                self.assertEqual(reader.made, 1)
                self.assertEqual(reader.rate_floor(), 500)
        self.assertEqual(self.mock_run.call_count, 6)

    def test_tree_requests_are_paced_and_deadline_bounded(self):
        reader = self.reader()
        reader.get("git/trees/first?recursive=1")
        start = self.now
        reader.get("git/trees/second?recursive=1")
        self.assertGreaterEqual(self.now - start, 1.0)
        reader.end = self.now + .1
        before = self.mock_run.call_count
        with self.assertRaisesRegex(mod.obj.NoAnswer, "tree pacing time cap"):
            reader.get("git/trees/third?recursive=1")
        self.assertEqual(self.mock_run.call_count, before)

    def test_interrupted_first_allowance_is_not_renewed(self):
        with patch.dict(os.environ, {"SITE_CLAIM_REST_FIRST": "1"}):
            self.response = {"status": 503}
            state = self.fail_request()
            self.now = state['wait_until']
            self.response = {}
            reader = self.reader()
            reader.get("fixture")
            self.assertFalse(reader.first)
            self.assertEqual(reader.pass_cap, 40)

    def test_growing_delays_persist_across_readers(self):
        for status, expected in ((429, (45, 90, 180)), (403, (45, 90, 180)),
                                 (500, (3.75, 7.5, 15)), (503, (3.75, 7.5, 15))):
            with self.subTest(status=status):
                self.reader().state_path.unlink(missing_ok=True)
                self.response = {"status": status}
                for count, delay in enumerate(expected, 1):
                    state = self.fail_request()
                    self.assertEqual(state["failures"], count)
                    self.assertEqual(state["wait_until"] - self.now, delay)
                    self.assertEqual(state["used"], count)
                    self.mock_uniform.assert_called_with(0.5, 1.0)
                    self.now = state["wait_until"]

    def test_jitter_and_cap(self):
        for jitter, expected in ((0.5, 900), (1.0, 1800)):
            with self.subTest(jitter=jitter):
                self.reader().state_path.write_text('{"failures": 10000}')
                self.mock_uniform.return_value = jitter
                self.response = {"status": 503}
                state = self.fail_request()
                self.assertEqual(state["failures"], 10001)
                self.assertEqual(state["wait_until"] - self.now, expected)

    def test_server_floors_above_cap_stop_pass(self):
        future = self.now + 7200
        for headers in ({"Retry-After": "7200"},
                        {"Retry-After": email.utils.formatdate(future, usegmt=True)},
                        {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(future))},
                        {"Retry-After": "3600", "X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int(future))}):
            with self.subTest(headers=headers):
                self.reader().state_path.write_text('{"failures": 10}')
                self.response = {"status": 429, "headers": headers}
                state = self.fail_request()
                self.assertEqual(state["wait_until"], future)
                calls = self.mock_run.call_count
                self.response = {}
                with self.assertRaises(mod.obj.NoAnswer):
                    self.reader().get("fixture")
                self.assertEqual(self.mock_run.call_count, calls)

    def test_reset_is_not_a_floor_while_quota_remains(self):
        # A 5xx or secondary-limit refusal with quota left: exponential backoff, not the window's reset.
        for status, delay in ((503, 3.75), (429, 45), (403, 45)):
            with self.subTest(status=status):
                self.reader().state_path.unlink(missing_ok=True)
                self.response = {"status": status}
                state = self.fail_request()
                self.assertEqual(state["wait_until"] - self.now, delay)

    def test_retry_after_starts_at_response_time(self):
        self.response = {"status": 503, "elapsed": 10, "headers": {"Retry-After": "7200"}}
        state = self.fail_request()
        self.assertEqual(state["wait_until"], self.now + 7200)

    def test_success_resets_failures(self):
        self.response = {"status": 503}
        for _ in range(2):
            self.now = self.fail_request()["wait_until"]
        self.response = {}
        reader = self.reader()
        self.assertEqual(reader.get("fixture"), {"ok": True})
        state = json.loads(reader.state_path.read_text())
        self.assertEqual(state["failures"], 0)
        self.assertNotIn("wait_until", state)
        self.response = {"status": 503}
        self.assertEqual(self.fail_request()["wait_until"] - self.now, 3.75)

    def test_timeout_and_transport_failures_record_backoff(self):
        replies = ({"exit": 28}, {"error": subprocess.TimeoutExpired("curl", 25)},
                   {"error": OSError("transport unavailable")}, {"exit": 7})
        for count, reply in enumerate(replies, 1):
            with self.subTest(reply=reply):
                self.response = {"headerless": True, **reply}
                state = self.fail_request()
                self.assertEqual(state["failures"], count)
                self.assertEqual(state["wait_until"] - self.now, (3.75, 7.5, 15, 30)[count - 1])
                self.now = state["wait_until"]

    def test_timeout_preserves_received_server_floor(self):
        self.response = {"error": subprocess.TimeoutExpired("curl", 25),
                         "headers": {"Retry-After": "7200"}}
        state = self.fail_request()
        self.assertEqual(state["failures"], 1)
        self.assertEqual(state["wait_until"], self.now + 7200)


if __name__ == "__main__":
    unittest.main()
