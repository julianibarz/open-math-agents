# Accept-lane feeder round 4

Fixed the two requested P1s locally on `claude/tenx-accept-lane-feeder`, starting
at `aef8433eef0`. No network access, dependency installs, commit or push.

Files changed:

- `tools/accept_lane_feeder.py`: validate successful endpoint response schemas
  before clearing cooldowns or acknowledging success. Malformed event pages use
  the existing three-poll/two-backoff limit. Gateway DELETEs wait for an active
  local probe in 250-ms slices, but still skip confirmed cooldowns.
- `tools/accept_lane.py`: connect site responses to feeder schema validation.
- `tests/test_accept_lane_feeder.py`: five new regressions covering both P1s,
  other endpoint schemas, cursor/result preservation, retry resets and batch retries.
- `FEEDER-NOTES.md`: updated behavior and validation results.
- `NOTES.md`: this summary.

Switches/defaults: no new switches. These fixes require `--loop`, which remains
off. `ACCEPT_LANE_ENABLED` remains off and `OMA_ACCEPT_LANE_KEYS` remains `0`.
Actions/OIDC behavior, signing, receipt verification and workflows are unchanged.

Validation:

- `python3 -I tests/test_accept_lane_feeder.py`: **81/81 passed**, including the
  legacy cycle comparison (76 previous tests plus five new regressions).
- `node --experimental-strip-types --no-warnings --test tests/acceptlane.test.mjs`:
  **20/20 passed**.
- `python3 tests/test_leanfast_sign.py`: **4/4 check groups passed**.
- Python syntax, `bash -n tests/test_accept_lane.sh`, `git diff --check`, and
  unchanged signing/receipt/workflow/site comparisons with `dc3e425`: passed.
- Shell suite not run this round, per request; its 23 cases await your rerun.

Open questions: none for these two fixes. Existing HTTP 408/499 uncertainty,
missing-original-file recovery and separate counter/journal writes remain outside
this round's scope.

No PR created. An eventual `[infra]` PR requires maintainer/manual merge.
