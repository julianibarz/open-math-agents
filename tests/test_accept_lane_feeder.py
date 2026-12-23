#!/usr/bin/env python3
"""Socket-free feeder tests. HTTP, credentials and clocks are synthetic; SIGTERM is real.

Run: python3 -I tests/test_accept_lane_feeder.py
"""
import contextlib
import email.message
import importlib.util
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CLAIM = "c20261223120000hzl01234567"
TOKEN = "synthetic-site-credential-for-offline-tests-only"
SECRET = "synthetic-gateway-credential-for-offline-tests-only"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


lane = load("lane", ROOT / "tools/accept_lane.py")
F = load("feeder", ROOT / "tools/accept_lane_feeder.py")


def env_for(directory, **extra):
    return {"ACCEPT_LANE_ENABLED": "1", "ACCEPT_LANE_SITE": "https://site.invalid",
            "ACCEPT_LANE_SITE_KEY_FILE": str(Path(directory) / "site.key"),
            "LEANFAST_URL": "https://gateway.invalid", "LEANFAST_SECRET_FILE": str(Path(directory) / "gateway.key"),
            "ACCEPT_LANE_STATE_DIR": str(directory), **extra}


def configure(directory, loop=False, **extra):
    original_open = open

    def credential_open(path, *args, **kwargs):
        if str(path) == str(Path(directory) / "site.key"):
            return io.StringIO(TOKEN)
        return original_open(path, *args, **kwargs)

    with mock.patch.dict(os.environ, env_for(directory, **extra), clear=True), \
         mock.patch("builtins.open", side_effect=credential_open), \
         mock.patch.object(lane.LF, "_secret_file", return_value=SECRET), \
         mock.patch.object(lane, "pinned_receipt_keys", return_value={"fixture": b""}):
        return lane.config(loop=loop)


def stats():
    return {"credited": 0, "given_back": 0, "rejected": 0, "site_429": 0}


class Response:
    def __init__(self, body, status=200, headers=None):
        self.status, self.body, self.headers = status, body, headers or {}

    def __enter__(self):
        return self

    def __exit__(self, *args):
        pass

    def read(self):
        return json.dumps(self.body).encode()


class FeederTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        self.output = io.StringIO()
        self.capture = contextlib.redirect_stdout(self.output)
        self.capture.__enter__()
        self.addCleanup(self.capture.__exit__, None, None, None)
        lane.STOP.clear()
        lane.STOP_AT.update(t=None, budget=90)
        lane.EXIT["code"] = 0
        lane.FEEDER = None
        lane.REDACTIONS = ()
        self.addCleanup(setattr, lane, "FEEDER", None)
        for sig in (signal.SIGTERM, signal.SIGINT):
            self.addCleanup(signal.signal, sig, signal.getsignal(sig))

    def cfg(self, loop=True, **values):
        cfg = configure(self.directory, loop=loop, **values)
        self.assertIsNotNone(cfg)
        return cfg

    def feeder(self, cfg=None):
        feeder = F.Feeder(cfg or self.cfg(), lane.STOP, lane.stop_left, lane.log)
        self.addCleanup(feeder.close)
        return feeder

    def test_actions_defaults_unchanged(self):
        for loop in (False, True):
            cfg = self.cfg(loop=loop)
            self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (1, True, True))

    def test_legacy_clamp_and_output_unchanged(self):
        cfg = self.cfg(loop=False, ACCEPT_LANE_INFLIGHT="9")
        self.assertEqual(cfg.inflight, 1)
        self.assertTrue(self.output.getvalue().endswith("ACCEPT_LANE_INFLIGHT ignored: one claim in flight\n"))

    def test_key_mode_defaults_without_loop(self):
        cfg = self.cfg(loop=False, OMA_ACCEPT_LANE_KEYS="1")
        self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (4, False, False))
        self.assertFalse(cfg.loop)
        self.assertIsNone(lane.FEEDER)

    def test_key_mode_defaults_with_loop(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1")
        self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (4, False, False))

    def test_explicit_settings(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_INFLIGHT="7",
                       OMA_ACCEPT_LANE_IDLE_ONLY="1", OMA_ACCEPT_LANE_ORDER="last")
        self.assertEqual((cfg.inflight, cfg.idle_only, cfg.order_last), (7, True, True))

    def test_new_settings_require_opt_in(self):
        self.assertIsNone(configure(self.directory, OMA_ACCEPT_LANE_INFLIGHT="4"))

    def test_opt_in_honors_existing_conservative_settings(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1", ACCEPT_LANE_INFLIGHT="1", ACCEPT_LANE_IDLE_ONLY="1")
        self.assertEqual((cfg.inflight, cfg.idle_only), (1, True))
        cfg = self.cfg(ACCEPT_LANE_INFLIGHT="3", OMA_ACCEPT_LANE_INFLIGHT="3", ACCEPT_LANE_IDLE_ONLY="0")
        self.assertEqual((cfg.inflight, cfg.idle_only), (3, False))

    def test_opt_in_rejects_invalid_or_conflicting_aliases(self):
        for values in ({"ACCEPT_LANE_INFLIGHT": "bad"}, {"ACCEPT_LANE_IDLE_ONLY": "2"},
                       {"ACCEPT_LANE_INFLIGHT": "1", "OMA_ACCEPT_LANE_INFLIGHT": "4"},
                       {"ACCEPT_LANE_IDLE_ONLY": "1", "OMA_ACCEPT_LANE_IDLE_ONLY": "0"}):
            self.assertIsNone(configure(self.directory, loop=True, **values))

    def test_setting_validation_never_clamps_or_echoes_values(self):
        invalid = {
            "OMA_ACCEPT_LANE_INFLIGHT": ("", "0", "33", "-1", "1.5", " 4", TOKEN),
            "OMA_ACCEPT_LANE_KEYS": ("", "true", "2", TOKEN),
            "OMA_ACCEPT_LANE_IDLE_ONLY": ("", "-1", "2", "yes", TOKEN),
            "OMA_ACCEPT_LANE_ORDER": ("", "first", "LAST", TOKEN),
            "OMA_ACCEPT_LANE_BACKOFF_BASE": ("", "0", "3601", TOKEN),
            "OMA_ACCEPT_LANE_BACKOFF_MAX": ("", "0", "4", "3601", TOKEN),
        }
        for name, values in invalid.items():
            for value in values:
                with self.subTest(name=name, value_index=values.index(value)):
                    self.assertIsNone(configure(self.directory, loop=True, **{name: value}))
        self.assertNotIn(TOKEN, self.output.getvalue())

    def test_loop_requires_durable_state(self):
        for value in ("", "relative", str(self.directory / "absent")):
            self.assertIsNone(configure(self.directory, loop=True, ACCEPT_LANE_STATE_DIR=value))

    def test_loop_conflicts_with_once(self):
        self.assertIsNone(configure(self.directory, loop=True, ACCEPT_LANE_ONCE="1"))

    def test_path_validation(self):
        for value in ("", "relative", str(self.directory), str(self.directory / "absent/beat"),
                      str(self.directory / "feeder.json"), str(self.directory / "site.key")):
            self.assertIsNone(configure(self.directory, loop=True, OMA_ACCEPT_LANE_HEARTBEAT_FILE=value))
        cfg = self.cfg(OMA_ACCEPT_LANE_HEARTBEAT_FILE=str(self.directory / "custom.json"),
                       OMA_ACCEPT_LANE_STOP_FILE=str(self.directory / "custom-stop"))
        self.assertEqual(cfg.stop_file, str(self.directory / "custom-stop"))

    def test_backoff_bounds_and_cap(self):
        for failures in range(1, 100):
            ceiling = min(60, 5 * 2 ** min(failures - 1, 20))
            for _ in range(10):
                self.assertTrue(ceiling / 2 <= F.backoff(5, 60, failures) <= ceiling)

    def test_loop_backoff_resets_after_work(self):
        cfg = self.cfg()
        f = self.feeder(cfg)
        lane.FEEDER = f
        waits = []
        outcomes = iter(("idle", "error", "busy", "idle"))

        def work(*args):
            result = next(outcomes)
            if len([w for w in waits if w > 0]) == 2 and result == "idle":
                lane.STOP.set()
            return result

        with mock.patch.object(lane, "run_claim", side_effect=work), \
             mock.patch.object(f, "wait", side_effect=lambda w: waits.append(w) or True), \
             mock.patch.object(lane.FEEDER_LIB.random, "uniform", side_effect=lambda lo, hi: hi):
            lane.slot_loop(cfg, None, 1, stats())
        self.assertEqual([w for w in waits if w > 0], [5, 10, 5])

    def test_429_cooldown_survives_restart_and_caps(self):
        cfg = self.cfg()
        now = [1000.0]
        send = mock.Mock(return_value=(429, b'{}', {}))
        with mock.patch.object(F.time, "time", side_effect=lambda: now[0]):
            f = self.feeder(cfg)
            with self.assertRaises(F.CoolingDown):
                f.request("site", send)
            self.assertEqual(f.data["cooldowns"]["site"], {"until": 1300, "delay": 300})
            f.close()
            f = self.feeder(cfg)
            now[0] = 1299
            with self.assertRaises(F.CoolingDown):
                f.request("site", send)
            self.assertEqual(send.call_count, 1)
            for instant in (1300, 1900, 2500):
                now[0] = instant
                with self.assertRaises(F.CoolingDown):
                    f.request("site", send)
                self.assertEqual(f.data["cooldowns"]["site"], {"until": instant + 600, "delay": 600})
            self.assertEqual(send.call_count, 4)

    def test_probe_reservation_is_persisted_before_send(self):
        f = self.feeder()
        f.data["cooldowns"]["site"] = {"until": 0, "delay": 300}

        def send():
            persisted = json.loads(Path(f.cfg.feeder_state).read_text())
            self.assertGreater(persisted["cooldowns"]["site"]["until"], time.time() + 299)
            return 200, b'{}', {}

        f.request("site", send)
        self.assertEqual(f.data["cooldowns"], {})

    def test_concurrent_slots_make_only_one_probe(self):
        f = self.feeder()
        send = mock.Mock(return_value=(429, b'{}', {}))
        barrier = threading.Barrier(8)
        errors = []

        def call():
            try:
                barrier.wait(timeout=3)
                with self.assertRaises(F.CoolingDown):
                    f.request("site", send)
            except BaseException as ex:
                errors.append(type(ex).__name__)

        threads = [threading.Thread(target=call) for _ in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=4)
            self.assertFalse(t.is_alive())
        self.assertEqual(send.call_count, 1)
        self.assertFalse(errors)

    def test_403_rate_and_secondary_limits(self):
        for body in ({"error": "rate_limited"}, {"message": "You exceeded a secondary rate limit"},
                     {"message": "abuse detection mechanism"}):
            self.assertTrue(F.rate_limited(403, {}, body))
        self.assertTrue(F.rate_limited(403, {"X-RateLimit-Remaining": "0"}, {}))
        self.assertFalse(F.rate_limited(403, {}, {"error": "lane_action_refused"}))
        f = self.feeder()
        with self.assertRaises(F.CoolingDown):
            f.request("site", lambda: (403, b'{"message":"secondary rate limit"}', {}))
        self.assertGreater(f.cooldown_left(), 299)

    def test_retry_after_seconds_date_and_body_not_capped(self):
        for status, headers, body in (
                (429, {"Retry-After": "1200"}, {}),
                (403, {"Retry-After": "Thu, 01 Jan 1970 00:36:40 GMT"}, {}),
                (429, {}, {"retry_after": 1200}),
                (403, {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": "2200"}, {})):
            with self.subTest(status=status, headers=headers):
                f = self.feeder()
                with mock.patch.object(F.time, "time", return_value=1000), self.assertRaises(F.CoolingDown):
                    f.request("gateway", lambda: (status, json.dumps(body).encode(), headers))
                self.assertEqual(f.data["cooldowns"]["gateway"]["until"], 2200)
                f.close()
                Path(f.cfg.feeder_state).unlink()

    def test_http_error_retry_after_header(self):
        import urllib.error
        f = self.feeder()
        headers = email.message.Message()
        headers["Retry-After"] = "900"
        error = urllib.error.HTTPError("https://fixture.invalid", 429, "fixture", headers, io.BytesIO(b'{}'))
        with self.assertRaises(F.CoolingDown):
            f.request("site", mock.Mock(side_effect=error))
        self.assertGreater(f.cooldown_left(), 899)

    def test_stop_does_not_shorten_cooldown_to_retry_release(self):
        f = self.feeder()
        lane.STOP.set()
        send = mock.Mock(return_value=(429, b'{}', {"Retry-After": "1200"}))
        self.assertEqual(f.request("site", send, must=True)["status"], 429)
        self.assertEqual(send.call_count, 1)
        self.assertGreater(f.cooldown_left(), 1199)

    def test_rate_limited_403_cleanup_is_not_an_auth_refusal(self):
        f = self.feeder()
        lane.FEEDER = f
        site = lane.Site("https://site.invalid", "unused")
        lane.STOP.set()
        with mock.patch.object(site, "_token", return_value=TOKEN), \
             mock.patch.object(lane.OPENER, "open", return_value=Response({"error": "secondary_rate_limit"}, 403)):
            status, _ = site.post({"action": "report"}, must=True)
        self.assertEqual(status, 403)
        self.assertGreater(f.cooldown_left(), 299)

    def test_auth_refusals_still_raise_without_cooldown(self):
        f = self.feeder()
        lane.FEEDER = f
        site = lane.Site("https://site.invalid", "unused")
        for status in (401, 403):
            with mock.patch.object(site, "_token", return_value=TOKEN), \
                 mock.patch.object(lane.OPENER, "open", return_value=Response({"error": "lane_action_refused"}, status)), \
                 self.assertRaises(lane.SiteRefused) as error:
                site.post({"action": "claim"})
            self.assertEqual(error.exception.status, status)
        self.assertEqual(f.data["cooldowns"], {})

    def test_corrupt_state_refuses_start(self):
        cfg = self.cfg()
        for value in ("invalid", '{"cooldowns":{},"pending":[]}',
                      '{"cooldowns":{"site":{"until":NaN,"delay":300}},"pending":{}}'):
            Path(cfg.feeder_state).write_text(value)
            with self.assertRaises((ValueError, AttributeError)):
                F.Feeder(cfg, lane.STOP, lane.stop_left, lane.log)

    def test_process_lock_prevents_duplicate_feeder(self):
        f = self.feeder()
        with self.assertRaises(BlockingIOError):
            F.Feeder(f.cfg, lane.STOP, lane.stop_left, lane.log)

    def test_heartbeat_atomic_contents_and_refresh(self):
        f = self.feeder()
        with mock.patch.object(F.os, "replace", wraps=F.os.replace) as replace:
            f.heartbeat(state="backoff", result="idle", force=True)
        heartbeat = json.loads(Path(f.cfg.heartbeat_file).read_text())
        self.assertEqual(set(heartbeat), {"time", "pid", "state", "last_result", "pending_claims"})
        self.assertEqual((heartbeat["pid"], heartbeat["state"], heartbeat["last_result"]), (os.getpid(), "backoff", "idle"))
        self.assertRegex(heartbeat["time"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
        replace.assert_called_once()
        self.assertEqual(Path(f.cfg.heartbeat_file).stat().st_mode & 0o777, 0o600)
        self.assertFalse(list(self.directory.glob(".feeder-*")))
        with mock.patch.object(F.time, "time", return_value=time.time() + 11):
            f.heartbeat()
        self.assertNotEqual(json.loads(Path(f.cfg.heartbeat_file).read_text())["time"], heartbeat["time"])

    def test_stop_file_interrupts_sleep(self):
        f = self.feeder()
        timer = threading.Timer(0.05, Path(f.cfg.stop_file).touch)
        timer.start()
        start = time.monotonic()
        self.assertFalse(f.wait(600))
        timer.join()
        self.assertLess(time.monotonic() - start, 1)
        self.assertTrue(lane.STOP.is_set())

    def test_existing_stop_file_prevents_any_request(self):
        cfg = self.cfg()
        Path(cfg.stop_file).touch()
        with mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "run_claim") as claim:
            self.assertEqual(lane.main(["--loop"]), 0)
        claim.assert_not_called()

    def test_heartbeat_refreshed_during_sleep(self):
        f = self.feeder()
        f.last_beat = 0
        with mock.patch.object(f, "heartbeat", wraps=f.heartbeat) as beat:
            self.assertTrue(f.wait(0.01))
        self.assertGreaterEqual(beat.call_count, 2)
        self.assertGreater(f.last_beat, 0)

    def test_heartbeat_failure_stops_wait(self):
        f = self.feeder()
        f.last_beat = 0
        with mock.patch.object(F, "atomic_json", side_effect=OSError("fixture")):
            self.assertFalse(f.wait(100))
        self.assertTrue(f.failed)
        self.assertTrue(lane.STOP.is_set())

    def test_storage_failure_does_not_prevent_http_release(self):
        f = self.feeder()
        lane.FEEDER = f
        f.remember(CLAIM, "live", [1])
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": 1, "ok": True}]}
        with mock.patch.object(F, "atomic_json", side_effect=OSError("fixture")):
            lane.give_back(f.cfg, site, 1, CLAIM, [{"seq": 1}], [1], {}, set(), stats(), "live")
        self.assertEqual(site.post.call_args.args[0]["action"], "report")
        self.assertTrue(f.failed)
        self.assertTrue(lane.STOP.is_set())

    def test_stop_checked_between_claim_items(self):
        f = self.feeder()
        lane.FEEDER = f

        class StopContent(str):
            def encode(self, *args, **kwargs):
                Path(f.cfg.stop_file).touch()
                return super().encode(*args, **kwargs)

        files = [{"seq": n, "path": f"proofs/fixture{n}.lean", "content": StopContent("fixture"),
                  "gitBlob": lane.git_blob(b"fixture")} for n in (1, 2)]
        site = mock.Mock()
        site.post.return_value = 200, {"results": [{"seq": n, "ok": True} for n in (1, 2)]}
        with mock.patch.object(lane.LF, "_signed") as send, self.assertRaises(F.Stopped):
            lane.check_claim(f.cfg, site, 1, CLAIM, "a" * 40, files, stats(), "live")
        send.assert_not_called()
        self.assertEqual(len(site.post.call_args.args[0]["results"]), 2)
        self.assertFalse(f.pending())

    def test_persisted_claim_recovery_releases_only_held_receipts(self):
        f = self.feeder()
        f.remember(CLAIM, "live", [1, 2])
        f.close()
        f = self.feeder()
        lane.FEEDER = f
        site = mock.Mock()
        site.post.side_effect = [(200, {"held": [2]}), (200, {"results": [{"seq": 2, "ok": True}]})]
        self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual([x["seq"] for x in site.post.call_args.args[0]["results"]], [2])
        self.assertFalse(f.pending())

    def test_lost_claim_response_recovered_from_intent(self):
        f = self.feeder()
        f.remember(CLAIM, "shadow", [])
        lane.FEEDER = f
        site = mock.Mock()
        site.post.side_effect = [(200, {"held": [7]}), (200, {"results": [{"seq": 7, "ok": True}]})]
        self.assertTrue(lane.recover_claims(f.cfg, site, stats()))
        self.assertEqual([x["seq"] for x in site.post.call_args.args[0]["results"]], [7])

    def test_no_secrets_in_logs_or_persisted_state(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1")
        f = self.feeder(cfg)
        with self.assertRaises(F.CoolingDown):
            f.request("site", lambda: (429, json.dumps({"error": TOKEN, "message": SECRET}).encode(), {}))
        lane.log("refusal: " + lane.safe(TOKEN) + " " + SECRET)
        f.request("gateway", mock.Mock(side_effect=OSError(TOKEN + SECRET)))
        text = self.output.getvalue() + Path(cfg.feeder_state).read_text() + Path(cfg.heartbeat_file).read_text()
        self.assertNotIn(TOKEN, text)
        self.assertNotIn(SECRET, text)
        self.assertNotIn(TOKEN[:20], text)

    def test_inflight_n_respected_through_claim_lifecycle(self):
        cfg = self.cfg(OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_INFLIGHT="3")
        active = peak = count = 0
        lock, barrier = threading.Lock(), threading.Barrier(3)
        site = mock.Mock()

        def post(body, **kwargs):
            nonlocal count
            if body["action"] == "main_state":
                return 200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}
            self.assertEqual(body["action"], "claim")
            count += 1
            return 200, {"files": [{"seq": count}]}

        def check(cfg, site, slot, claim, commit, files, st, mode):
            nonlocal active, peak
            with lock:
                active += 1
                peak = max(peak, active)
            barrier.wait(timeout=5)
            lane.FEEDER.released(claim, [])
            lane.STOP.set()
            with lock:
                active -= 1
            return "busy"

        real_wait = lane.FEEDER_LIB.Feeder.wait
        site.post.side_effect = post
        with mock.patch.object(lane, "config", return_value=cfg), \
             mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
             mock.patch.object(lane, "Site", return_value=site), \
             mock.patch.object(lane, "gateway_call", return_value={"status": 200, "body": {"room": 10}}), \
             mock.patch.object(lane, "check_claim", side_effect=check), \
             mock.patch.object(lane.FEEDER_LIB.Feeder, "wait", lambda f, s, must=False: True if s == 5 else real_wait(f, s, must)):
            self.assertEqual(lane.main(["--loop"]), 0)
        self.assertEqual((count, peak, active), (3, 3, 0))

    def test_legacy_cycle_matches_base_byte_for_byte(self):
        source = subprocess.run(["git", "show", "dc3e425:tools/accept_lane.py"], cwd=ROOT,
                                env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
                                capture_output=True, text=True, check=True).stdout
        import types
        baseline = types.ModuleType("baseline")
        baseline.__file__ = str(ROOT / "tools/accept_lane.py")
        exec(compile(source, baseline.__file__, "exec"), baseline.__dict__)
        cfg = self.cfg(loop=False)

        def run(module):
            calls, out = [], io.StringIO()
            cfg.checks, cfg.syncs = module.Checks(""), module.Checks("", "syncs.json")
            site = mock.Mock()
            site.post.side_effect = [(200, {"state": {"commit": "a" * 40}, "acceptMode": "live"}),
                                     (200, {"files": [{"seq": 1, "path": "proofs/fixture.lean", "content": "fixture",
                                                       "gitBlob": module.git_blob(b"fixture")}]}),
                                     (200, {"results": [{"seq": 1, "ok": True}]})]

            def gateway(method, path, payload=None, **kw):
                calls.append((method, path, payload, kw))
                if method == "POST":
                    return {"status": 202, "body": {"batch_id": "fixture"}}
                if "/events?" in path:
                    return {"status": 200, "body": {"batch_done": True}}
                return {"status": 200, "body": {"room": 10, "queued_all": 0, "free_slots": 10}}

            with contextlib.redirect_stdout(out), mock.patch.object(module.LF, "call", side_effect=gateway), \
                 mock.patch.object(module.secrets, "token_hex", return_value="01234567"), \
                 mock.patch.object(module.time, "strftime", return_value="20261223120000"):
                result = module.run_claim(cfg, site, 1, stats())
            return result, out.getvalue(), calls, site.post.call_args_list

        self.assertEqual(run(baseline), run(lane))

    def test_order_normal_omits_field_legacy_keeps_order_last(self):
        for key_mode in ("0", "1"):
            cfg = self.cfg(loop=False, OMA_ACCEPT_LANE_KEYS=key_mode)
            sent = []

            def gateway(method, path, payload=None, **kw):
                if method == "POST":
                    sent.append(payload)
                    return {"status": 202, "body": {"batch_id": "fixture"}}
                return {"status": 200, "body": {"batch_done": True}}

            site = mock.Mock()
            site.post.return_value = (200, {"results": [{"seq": 1, "ok": True}]})
            files = [{"seq": 1, "path": "proofs/fixture.lean", "content": "fixture", "gitBlob": lane.git_blob(b"fixture")}]
            with mock.patch.object(lane, "gateway_call", side_effect=gateway):
                lane.check_claim(cfg, site, 1, CLAIM, "a" * 40, files, stats(), "live")
            if key_mode == "1":
                self.assertNotIn("order", sent[0]["files"][0])
            else:
                self.assertEqual(sent[0]["files"][0]["order"], lane.ORDER_LAST)

    def child_stop(self, mechanism):
        proc = subprocess.Popen([sys.executable, "-I", __file__, "--child", str(self.directory), mechanism],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        def cleanup():
            if proc.poll() is None:
                proc.kill()
            proc.communicate()
        self.addCleanup(cleanup)
        ready = self.directory / "ready"
        end = time.monotonic() + 8
        while not ready.exists() and proc.poll() is None and time.monotonic() < end:
            time.sleep(0.02)
        self.assertTrue(ready.exists(), "stub child did not reach the in-flight item")
        if mechanism == "stop":
            (self.directory / "STOP").touch()
        else:
            proc.send_signal(signal.SIGTERM)
        stdout, stderr = proc.communicate(timeout=8)
        self.assertEqual(proc.returncode, 3 if mechanism == "limited" else 0, stderr)
        self.assertNotIn(TOKEN, stdout + stderr)
        self.assertNotIn(SECRET, stdout + stderr)
        records = [json.loads(s) for s in (self.directory / "calls.jsonl").read_text().splitlines()]
        actions = [r["action"] for r in records]
        self.assertEqual(actions.count("claim"), 1)
        self.assertEqual(actions.count("report"), 1)
        self.assertLess(actions.index("report"), actions.index("cancel"))
        heartbeat = json.loads((self.directory / "heartbeat.json").read_text())
        self.assertEqual(heartbeat["state"], "stopped")
        self.assertEqual(heartbeat["pending_claims"], int(mechanism == "limited"))
        if mechanism == "limited":
            self.assertIn("recovery required", stdout)

    def test_stop_file_releases_inflight_before_cancel(self):
        self.child_stop("stop")

    def test_sigterm_releases_inflight_before_cancel(self):
        self.child_stop("signal")

    def test_sigterm_rate_limited_release_is_journaled_not_abandoned(self):
        self.child_stop("limited")


def child(directory, mechanism):
    cfg = configure(directory, loop=True, OMA_ACCEPT_LANE_KEYS="1", OMA_ACCEPT_LANE_INFLIGHT="1")
    directory = Path(directory)

    def record(action):
        with (directory / "calls.jsonl").open("a") as f:
            f.write(json.dumps({"action": action}) + "\n")

    def site_open(req, **kwargs):
        body = json.loads(req.data)
        action = body["action"]
        record(action)
        if action == "main_state":
            return Response({"state": {"commit": "a" * 40}, "acceptMode": "live"})
        if action == "claim":
            return Response({"files": [{"seq": 1, "path": "proofs/fixture.lean", "content": "fixture",
                                        "gitBlob": lane.git_blob(b"fixture")}]})
        if action == "report":
            if mechanism == "limited":
                return Response({"error": "rate_limited"}, 429)
            return Response({"results": [{"seq": 1, "ok": True}]})
        raise AssertionError("unexpected site action")

    def gateway(method, path, payload=None, timeout=90):
        if path == "/v1/health":
            return 200, b'{"running":0,"workers":4}', {}
        if path == "/v1/capacity":
            return 200, b'{"room":4}', {}
        if method == "DELETE":
            record("cancel")
            return 204, b'{}', {}
        if method == "POST":
            return 202, b'{"batch_id":"fixture"}', {}
        (directory / "ready").touch()
        while not lane.STOP.wait(0.02):
            pass
        return 200, b'{"events":[]}', {}

    with mock.patch.object(lane, "config", return_value=cfg), \
         mock.patch.dict(os.environ, {"ACCEPT_LANE_ENABLED": "1"}), \
         mock.patch.object(lane.Site, "_token", return_value=TOKEN), \
         mock.patch.object(lane.OPENER, "open", side_effect=site_open), \
         mock.patch.object(lane.LF, "_signed", side_effect=gateway):
        return lane.main(["--loop"])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--child"]:
        sys.exit(child(*sys.argv[2:]))
    unittest.main()
