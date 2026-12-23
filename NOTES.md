# Accept-lane feeder round 2

Addressed all three P1s and seven P2s locally on the verified branch
`claude/tenx-accept-lane-feeder`, HEAD `a84b7f869a6`. No network access, installs,
commit or push; the requested localhost test could not bind its sockets.

Files changed:

- `tools/accept_lane.py`: preserve uncertain claims/batches, bound recovery renewals,
  reserve capacity, retry transient events, validate configuration, synchronize stats/status.
- `tools/accept_lane_feeder.py`: durable deadlines and batch journal; concurrent HTTP
  without locks across calls/sleeps; safe probe clearing and bounded cancellation retries.
- `tests/test_accept_lane_feeder.py`: 22 added regressions; updated opt-in cleanup expectations.
- `FEEDER-NOTES.md`: updated recovery, settings and operating limitations.
- `NOTES.md`: this summary.

Switches/defaults: `ACCEPT_LANE_ENABLED` remains off; `--loop` remains off;
`OMA_ACCEPT_LANE_KEYS` remains `0`. Runtime fixes use these existing opt-ins.
Recovery renewals stop at a persisted deadline based on `ACCEPT_LANE_STOP_BUDGET`
(default 90 seconds). Backoff remains 5–60 seconds; a base above 60 now requires
an explicit valid maximum. Backoff/heartbeat/STOP settings require `--loop`;
unknown CLI arguments are refused. Actions/OIDC, signing, receipt verification
and workflows remain unchanged.

Validation:

- `python3 -I tests/test_accept_lane_feeder.py`: **63/63 passed**, including the
  byte-for-byte legacy cycle comparison.
- Nine offline Node acceptance suites: **253/253 passed**.
- `python3 tests/test_leanfast_sign.py`: **4/4 check groups passed**.
- Python compilation, shell syntax, `git diff --check`, and unchanged
  `tools/leanfast.py`, `.github/`, `lib/`, `app/` comparison against `dc3e425`: passed.
- `bash tests/test_accept_lane.sh`: **0/23 ran**; sandbox denied binding
  `127.0.0.1` (`PermissionError: Operation not permitted`). Needs your rerun outside
  this sandbox to verify 23/23.

Open limitation: if an uncertain checker batch's original site files are gone,
recovery retains its journal and blocks new work until operator reconciliation;
renewals still stop at the durable deadline. Check-counter/journal writes are
separate, so a crash between them can conservatively overcount a check.

No PR was created. An eventual `[infra]` PR needs maintainer/manual merge.
