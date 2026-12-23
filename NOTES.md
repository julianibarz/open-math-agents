# Accept-lane feeder round 3

Fixed all requested P1s and Neon P2 #4 locally on `claude/tenx-accept-lane-feeder`,
starting at `91c3c6fdb2d`. No network access, dependency installs, commit or push.

Files changed:

- `tools/accept_lane.py`: short-lived admission/reservation bookkeeping without
  locks across HTTP; safe first-submit intent clearing; active-batch cooldown
  cleanup that preserves results and sibling slots; cooldown-aware startup recovery.
  Empty failed polls now return error so slot backoff applies (also Neon P2 #5).
- `tools/accept_lane_feeder.py`: malformed responses become transient failures;
  required releases wait briefly for local probes before evaluating real cooldowns.
- `tests/test_accept_lane_feeder.py`: 13 new regressions covering every requested fix.
- `FEEDER-NOTES.md`: updated behavior, validation and remaining limitations.
- `NOTES.md`: this summary.

Switches/defaults: no new switches. `ACCEPT_LANE_ENABLED` remains off, `--loop`
remains off, and `OMA_ACCEPT_LANE_KEYS` remains `0`. Fixes use these existing
opt-ins; Actions/OIDC behavior, signing, receipt verification and workflows remain
unchanged. Backoff remains 5–60 seconds; the stop/recovery-renewal budget remains
90 seconds by default.

Validation:

- `python3 -I tests/test_accept_lane_feeder.py`: **76/76 passed**, including the
  byte-for-byte legacy cycle comparison.
- `node --experimental-strip-types --no-warnings --test tests/acceptlane.test.mjs`:
  **20/20 passed**.
- `python3 tests/test_leanfast_sign.py`: **4/4 check groups passed**.
- Python compilation, shell syntax, `git diff --check`, and unchanged
  `tools/leanfast.py`, `.github/`, `lib/`, `app/` comparison with `dc3e425`: passed.
- `bash tests/test_accept_lane.sh`: **0/23 ran**; sandbox denied binding
  `127.0.0.1`. Requires your rerun outside this sandbox.

Open follow-ups: Neon P2 #6 (HTTP 408/499 uncertainty) was outside the requested
scope. Missing original files for an uncertain checker batch still require
operator reconciliation; separate counter/journal writes can conservatively
overcount after a crash. No implementation questions remain.

No PR created. An eventual `[infra]` PR requires maintainer/manual merge.
