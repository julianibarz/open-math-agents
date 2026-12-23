# Accept-lane feeder summary

Implemented locally on `claude/tenx-accept-lane-feeder` at base `dc3e425`. No external network access, dependency
installation, commit, push or deployment was performed.

Files changed:

- `tools/accept_lane.py`: opt-in settings and feeder integration; legacy behavior/output preserved.
- `tools/accept_lane_feeder.py`: bounded jittered backoff, persisted rate cooldowns, atomic heartbeat, STOP handling,
  single-process lock and durable claim-release recovery.
- `tests/test_accept_lane_feeder.py`: socket-free regression tests, including real subprocess SIGTERM.
- `FEEDER-NOTES.md`: settings table, box setup and Guillaume's upstream requirements.
- `NOTES.md`: this summary.

Switches/defaults: everything remains off behind the existing `ACCEPT_LANE_ENABLED` switch. `--loop` enables the
durable runtime; `OMA_ACCEPT_LANE_KEYS=1` selects four live claims, idle-only off and normal gateway order.
Without either opt-in, defaults remain one claim, idle-only on and `ORDER_LAST`. The new settings and their existing
inflight/idle-only aliases are validated in opt-in mode; conflicting values refuse startup.
`tools/leanfast.py` and workflows are unchanged. Backoff defaults to a 5-second ceiling growing to 60 seconds with
jitter; rate cooldowns start at 300 seconds and grow to 600, extended when Retry-After requires it. Failed shutdown
releases remain journaled, are explicitly reported with exit 3, and are recovered before new work after restart.

Validation:

- New feeder suite: **41 tests passed**.
- Existing Node acceptance suites: **253 tests passed** (20 accept-lane, 233 related acceptance tests).
- Leanfast signing/event/nonce/order suite: **4 check groups passed**.
- Python compilation, shell syntax, `git diff --check` and unchanged-Leanfast comparison: passed.
- Existing `tests/test_accept_lane.sh`: attempted, but sandbox policy denied localhost mock-server socket binding;
  **0 of 23 cases ran**. No permissions were escalated.

Open deployment questions: Guillaume must provision the Worker's lane-key hash map, select shadow/live mode and
confirm gateway quotas, receipt keys and the accept-to-main publisher/mirror workflow. The Worker's
`OMA_ACCEPT_LANE_KEYS` secret map is distinct from the box's boolean switch. No mirror script/workflow is present
in this checkout. The blocked shell suite still needs a host that permits localhost sockets.

An eventual `[infra]` PR requires a maintainer/manual merge. No PR was created and no proof, statement, reduction,
content or data file was changed.
