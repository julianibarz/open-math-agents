# Accept-lane box feeder

Review baseline: `claude/tenx-accept-lane-feeder`, HEAD `e22d55d7bc2`, which includes the prior six fixes.
This follow-up fixes uncertain defer accounting and first-attempt JSON 408/499 batch tracking, and refreshes these notes.
No deployment or activation was performed. The working branch was verified locally; it is not `claude/tenx-publisher-mirror`.
**ON requires the site's lane-claim lapse filter (#351306) to be deployed** so lane claims skip receipts with
lapses >= 2. Deployment was not verified in this offline task; do not enable the feeder until it is confirmed.

Files changed: `tools/accept_lane.py` integrates the opt-in settings and runtime;
`tools/accept_lane_feeder.py` supplies durable scheduling, heartbeat, stop handling and release recovery;
`tests/test_accept_lane_feeder.py` exercises them without sockets; this file documents the change.
This review changes only the four files above; no `NOTES.md` is written, following the task-specific instruction.
`tools/leanfast.py`, receipt verification, site authorization and all workflows are unchanged.

The original script already repeats claims unless `ACCEPT_LANE_ONCE=1`. Either `--loop` or key mode now enables
the persistent feeder controls, including the abandonment gate. Key mode without `--loop` still honors `ACCEPT_LANE_ONCE=1`.
Without `--loop` and without key mode, the old clamp, request bodies, retry logic and logs remain
unchanged. The tests compare a complete legacy claim/check/report cycle with the local `dc3e425` source, including
its exact output and calls; that comparison skips when the historical object is unavailable, without fetching it.
No new default is applied to Actions/OIDC workflows.

## Settings

All new settings are environment variables, except `--loop`. Invalid values refuse startup with exit 2; numeric
values are validated, never clamped. Names and permitted ranges are logged, never supplied values.
New `OMA_ACCEPT_LANE_*` controls require `--loop` or `OMA_ACCEPT_LANE_KEYS=1`; supplying them without an opt-in
refuses startup. Backoff, heartbeat and STOP settings specifically require `--loop`, even in key mode.
The only accepted arguments are no arguments or a single `--loop`; unknown/duplicate arguments exit 2 without
echoing them. Existing `ACCEPT_LANE_*` settings otherwise retain their legacy parsing and defaults.

| Setting | Default | Accepted values / effect |
| --- | --- | --- |
| `ACCEPT_LANE_ENABLED` | Off | Existing master switch: only `1` starts anything. |
| `--loop` | Off | Durable feeder runtime; requires a writable state directory; conflicts with `ACCEPT_LANE_ONCE=1`. |
| `OMA_ACCEPT_LANE_KEYS` **on the box** | `0` | Strict `0` or `1`; `1` selects key-mode scheduling defaults and the durable feeder runtime, even without `--loop`. Contains no key material. |
| `OMA_ACCEPT_LANE_INFLIGHT` | `1`; key mode `4` | Integer `1..32`, maximum concurrent live claims. Shadow still uses one sampling slot. |
| `OMA_ACCEPT_LANE_MAX_HELD` | `800` | Integer `1..5000`; total files held across this lane's claims, including uncertain claim reservations. Each new claim shrinks to remaining room; zero room sends no claim. |
| `OMA_ACCEPT_LANE_IDLE_ONLY` | `1`, including key mode | Strict `0` or `1`; require an empty checker queue and available slots when `1`. Signed capacity still caps every claim. |
| `OMA_ACCEPT_LANE_ORDER` | `last`, including key mode | Exactly `last` or `normal`. `last`: the feeder (`--loop` or key mode) sends `order` = `ORDER_FEEDER` (4000000000000000000) on every batch, replays included, and `ORDER_FEEDER + position` per file; a single legacy cycle keeps `ORDER_LAST + position` per file. `normal` omits them so the gateway assigns them. |
| `OMA_ACCEPT_LANE_BACKOFF_BASE` | `5` seconds | Integer `1..3600`; initial ceiling for consecutive errors or empty/no-room cycles under `--loop`. |
| `OMA_ACCEPT_LANE_BACKOFF_MAX` | `60` seconds | Integer from the base through `3600`; maximum exponential backoff ceiling. Base above 60 with max unset refuses startup. |
| `ACCEPT_LANE_STATE_DIR` | First directory in `STATE_DIRECTORY` | Under either opt-in, must be an existing absolute directory writable by the service user. Holds `feeder.json`, `feeder.initialized`, `feeder.lock` and the existing check/sync counters. |
| `OMA_ACCEPT_LANE_HEARTBEAT_FILE` | State directory `/heartbeat.json` | Under `--loop`, absolute file path with an existing parent; atomic JSON replacement, mode `0600`. |
| `OMA_ACCEPT_LANE_STOP_FILE` | State directory `/STOP` | Under `--loop`, absolute file path with an existing parent. Its existence stops new work. |
| `ACCEPT_LANE_STOP_BUDGET` | `90` seconds | Existing cleanup budget; also bounds the renewal window starting at first recovery, persisted across restarts under either opt-in. |
| Existing credential settings | Existing defaults | `ACCEPT_LANE_SITE_KEY_FILE`, `LEANFAST_SECRET_FILE`, `LEANFAST_KEY_ID`, `ACCEPT_LANE_RECEIPT_KEYS`: unchanged; see `docs/accept-lane.md`. |

The old `ACCEPT_LANE_INFLIGHT` clamp and `ACCEPT_LANE_IDLE_ONLY` remain on the legacy path. On an opted-in path,
these existing names are strictly validated aliases of the new `OMA_` settings: an explicitly configured limit
of one or idle-only mode is honored. If both names are supplied, they must agree; neither can silently override
the other. Key mode alone now also uses heartbeat, STOP, cooldowns and release recovery with their default paths/settings;
custom backoff, heartbeat and STOP environment settings still require `--loop`. Heartbeat/STOP paths cannot alias credentials, state,
check counters or the status file, and cannot be symlinks.

The held-file default is **800 = four default key-mode slots × 200 files per claim**: it preserves that maximum
while preventing a larger inflight setting from silently taking more files before live credit. Checker batch
acknowledgement frees checker-room reservations, **not** held-file room; only acknowledged credit/release or
confirmed lease expiry frees ownership. Admission is serialized across slots, so concurrent claim requests cannot
spend the same remaining room. Under either opt-in, the journal reserves the requested `n` before HTTP; an uncertain
claim keeps that full reservation through partial renew/release replies and restarts. Old uncertain journals
reserve 200 conservatively. Key mode without `--loop` now uses the same durable ownership, renewal deadlines,
restart recovery and abandonment cap; it cannot bypass them through an in-memory claim path.
Explicit `OMA_ACCEPT_LANE_IDLE_ONLY=0` and `OMA_ACCEPT_LANE_ORDER=normal` still override the conservative defaults.
All changed behavior requires the existing opt-ins (`--loop` or `OMA_ACCEPT_LANE_KEYS=1`); both remain off by default,
as does the master `ACCEPT_LANE_ENABLED` switch. No service was enabled.

For consecutive idle/error cycles numbered `k`, each slot waits a random duration uniformly between half and all
of `min(max, base * 2^(k-1))`. Successful work resets that sequence. The existing shadow sampling interval and
sync-fault pacing remain additional lower bounds. No response body or exception message is logged.

Each service (site and gateway) has one shared, persisted rate-limit gate across all slots. HTTP 429, and HTTP 403
with rate/secondary-limit evidence, start a **300-second** cooldown; repeated limits double it to **600 seconds**,
then stay there. `Retry-After` seconds, HTTP dates, JSON `retry_after`, and exhausted `X-RateLimit-Reset` windows can
extend that deadline beyond 600 seconds: the server's instruction is never shortened. Ordinary authentication or
scope refusals still stop the lane. Site 429s remain counted in the existing status counters.
The gate locks shared state only: HTTP calls, long polls and retry/cooldown sleeps run outside it. A gateway DELETE
skips an active cooldown and makes at most three transient attempts, with at most two seconds between attempts;
its ten-second request timeout is shortened to the remaining stop budget when stopping.
Admission also holds no lock across capacity, main-state or claim HTTP. A short-lived reservation lock guards
an admission marker and checker-room bookkeeping; competing admissions return idle/back off. Already-claimed
slots can acknowledge batches, renew and clean up independently. Reservations captured before a capacity request
still count if their batches are acknowledged during that request, so an older capacity snapshot cannot overclaim.

Only one request can probe a service at the end of a cooldown. The next window is reserved on disk **before**
that probe, so restarting during it cannot issue another early attempt. Any non-rate HTTP response below 500 clears
that probe's reservation, including a mode-reshape 403 or an already-gone 404. A sibling's newer cooldown cannot be
cleared by an older successful request. A successful probe reopens ordinary
traffic. One process may use a state directory at a time, enforced with a file lock; use the same state directory
across restarts, and one feeder per credential. Do not delete `feeder.json` to clear a cooldown.
On first successful initialization, the runtime atomically writes `feeder.initialized` in the state directory,
after saving the journal and heartbeat. An existing valid journal is also marked on its first successful startup
with this version. Missing `feeder.json` is allowed only when this marker is absent (a first run).
If the marker exists, a missing journal refuses startup with a specific message and **exit 2**, which the service
does not restart. Restore the journal from backup; preserve the marker and abandonment history. There is no new
`--init` flag, and removing both files is not a supported reset. Use the targeted operator reset below.
Required site releases and gateway DELETEs arriving during a local probe recheck it in at most 250-ms slices,
within their stop budget. A successful probe therefore wakes sibling cleanup promptly. Once the probe finishes,
DELETE still skips a confirmed cooldown immediately; site releases still honor its full deadline.

The heartbeat contains UTC `time`, `pid`, `state`, `last_result` and `pending_claims`. It refreshes at least every
approximately 10 seconds during waits/normal operation, and on result/state changes. STOP is checked between
items and at intervals of at most 250 ms during feeder sleeps; an outstanding HTTP request remains bounded by
its existing timeout. SIGTERM and SIGINT use the same stop event and cleanup budget.

Under either opt-in, incomplete checker batches must be cancelled successfully before uncredited items are reported back.
If cancellation or release cannot be acknowledged within the stop budget, the feeder logs the pending count,
retains the journal, and exits **3**. Legacy Actions cleanup order remains unchanged.

Claim intent is journaled before the claim request. An empty or partial `renew` response cannot finish an uncertain
assignment: its journal entry continues to consume an inflight slot until the original request's maximum possible
lease expires. This follows the site's fixed 3600-second lease anchored to request start, with an additional
60-second HTTP allowance. Known claim responses finish the intent; an `unconfirmed` response does not.
JSON HTTP **408/499** claim responses follow the lost-reply path: retain the intent, stop new claims, recover,
and count exactly one abandonment at the maximum possible lease expiry. Recovery
records its renewal deadline once (default 90 seconds) and the longest possible lease **before** each renewal,
including attempts whose response is lost. Once the deadline passes it logs that renewal has stopped, continues
release attempts, and lets the lease expire; the renewal cutoff itself is not an abandonment. An unknown-receipt journal cannot
be deleted just because its original intent deadline passed: a lost renewal may have extended its lease.
Recovery asks `renew {claim, detail: true}` for held receipts and sends `report/defer` for them. **BLUNT settlement:**
a journaled claim is settled only when its own claim reply was received and every file it holds was acknowledged as
reported/credited or released/deferred. **Every lost claim reply counts exactly once as an abandonment at expiry,
regardless of subsequent discovery or acknowledged releases.** Discovery and release still free known files early;
they never settle or un-count that claim. Partial acknowledgement leaves the remaining files unresolved.
Defer attempts are journaled in `pending[claim].releasing` before each HTTP send for crash recovery. A marker
survives only an uncertain result (network error, timeout, malformed response, 5xx, 408 or 499); definitive replies,
including 200 `ok:false`, 429 and 403, clear it after each attempt, before any internal retry or mode reshape. The site's
`report` handler returns `results: [{seq, ok:false}]` when a defer no longer holds that receipt (the route delegates
to `SubmitStore.report`; it has no separate `not_held` error code). This exact reply acknowledges a retried non-keep
defer only after an uncertain attempt and only when the retry is sent before `claim_started + 3600 - 60` seconds.
The journal records `claim_started` before the original claim HTTP; claim replies, renewals and restarts never move it.
The 60-second margin is conservative; the cutoff is checked after journaling the retry, not when its reply arrives.
At or after that cutoff, `ok:false` can mean a lapse: it leaves the claim unsettled to count as an abandonment at
the maximum possible lease expiry. Older journals lacking a reliable start time cannot infer a release from `ok:false`.
A first `ok:false`, a rejection, or a differently shaped error never acknowledges release. This acknowledgement
never settles a lost claim reply.
A received, confirmed empty claim reply holds no files and settles immediately;
an `unconfirmed` claim reply does not. **Empty renew-detail replies never settle anything**, regardless of timing.
Discovery adds release targets without erasing previously known, unacknowledged files. An acknowledged release
survives later empty replies. The original intent reservation still protects against late assignments. Without settlement,
only the maximum possible lease expiry permits removal, subject to the existing two-per-96-hour abandonment gate.
Restarting never resets these deadlines. Old journals are upgraded
conservatively and saved before requests. Startup recovery finishes before any new work; admission also counts
pending intents against inflight and reserves checker room until batch submission is acknowledged.

Each batch submission is journaled before sending and retried at most three times using the same client batch id.
On a first-submit rate limit or pre-send stop, the tentative batch intent is cleared and the site claim is released.
First-attempt JSON HTTP **408/499** responses are uncertain and retain the batch intent for idempotent recovery;
they cannot release the site claim while an untracked checker batch may exist.
An earlier uncertain submission still keeps its intent even if a later retry is rate-limited or stopped.
Uncertain submissions retain their site claim. Recovery replays that already assigned site claim to retrieve its
original bytes in memory, reconstructs the submission with its persisted settings, retries idempotently, then
cancels the returned batch before releasing files. Known batch ids survive failed cancellation and restarts; check
counts are recorded once on normal retry/recovery paths. A crash between the separate check-counter and journal
writes can conservatively overcount a check. If original files are no longer available, an uncertain batch remains
journaled only until the maximum possible site lease expires. At that deadline, an unresolved batch cannot prevent
exactly one abandonment and journal removal in the same durable write. Recovery checks expiry both before replay
and after its response, so a late response cannot start new checker work for an expired claim. Checker work might
outlive the site lease; no result is accepted by recovery, which never calls `accept`.

Transient `/events` failures (transport failure, malformed responses or 5xx) allow two jittered retries, within the existing wait window;
success resets the failure streak. Retry exhaustion processes collected results before cleanup. Nontransient
responses stop polling immediately; an unsuccessful poll sequence with no results returns error so slot backoff applies.
The shared feeder parser validates successful response schemas before clearing a probe's reservation or returning
success. `/events` requires an array of event objects with typed metadata and job data, an integer `next_after`
(not a boolean), and a boolean `batch_done`. The entire page must validate before any result or cursor is consumed.
Claim files, capacity, main-state, site/gateway renewals, batch acknowledgements (200/202), health and accept/report
results also validate their consumed fields. Invalid schema, JSON or non-object responses become status 0 with no
body, using the existing bounded failure/recovery paths; uncertain claim/batch intents remain journaled.
Empty 204s, explicit authentication refusals and rate-limit status/header evidence retain their existing semantics.
Rate cooldowns and STOP still interrupt polling. An active batch's gateway cooldown processes collected results,
then keeps its slot and results until cancellation and release can run after cooldown, without stopping siblings.
These cleanup waits remain STOP-interruptible and use the same persisted recovery-renewal deadline. A rate-limited
cancellation is retried even if a sibling clears the gate immediately afterward. Startup recovery waits for the
larger of backoff and cooldown, and never replays a site's original files while the gateway is cooling down.
Stats updates and opt-in
status snapshots share a lock, and status writes use unique atomic temporary files.

A server outage cannot guarantee immediate release. Configuration/state corruption or a competing process refuses
startup with **2**. Secrets and submitted file contents are never stored in feeder state or heartbeat files.

## Batch B: lapses and restart handling

Site references below are from the read-only checkout `/Users/jibarz/lefttosolve/scratch/am-rebased-build`.
`lib/submitstore.ts:1612` sweeps expired claimed rows transactionally: it seeds/preserves `sub_keeps.first_at`,
increments each receipt's lapse count, refunds the claim's attempt, and quarantines the lapsed rows when the
submission's maximum receipt lapse count reaches **2 + 2 = 4** (`lib/submitstore.ts:224`, `:1624`, `:1629`).
That first swept lapse starts the **default 96-hour** backstop (`lib/submitstore.ts:260`, `:1616`, `:2205`),
unless an earlier keep already started it; the site's deprioritization pause can extend the backstop (`:2207`).
An ordinary release is `report/defer`, not the maintainer-only quarantine `release` action: it clears the claim and
refunds its attempt without touching lapses or starting a keep (`lib/submitstore.ts:2131`; `lib/acceptlane.ts:55`).

The historical site behavior above allowed four lapses on the same file through repeated outages. Upstream site
change **#351306** makes lane claims skip receipts with lapses >= 2 (per the supplied review brief).
Its deployment is a prerequisite for ON, independently of the conservative local abandonment gate; deployment
was not verified here.
The claim reply has `refused`/`claims` but **no lapse count** (`lib/submitstore.ts:583`, `:1345`), so neither is treated
as a lapse counter and no speculative prior-lapse filter was added; a timely acknowledged release avoids a new lapse.

| Stop/failure | Claims and restart behavior |
| --- | --- |
| SIGTERM / SIGINT / STOP | Stop admissions; workers cancel batches before release, then a final journal recovery pass runs within the existing stop budget; successful cleanup exits 0. |
| Unexpected Python worker or main exception | Stop admissions, join workers, and attempt the same final journal recovery; exit 3 keeps the failure marker even if release succeeds. |
| SIGKILL / process abort / power loss | No cleanup can run; the already durable claim/batch intents and active-process marker survive for startup recovery. |
| Exit 2 | Configuration/state/lock refusal or in-run 401. The example unit's `RestartPreventExitStatus=2` prevents automatic restart. |
| Exit 3 | Unresolved claims or the abandonment cap; `Restart=on-failure` restarts after `RestartSec=60`. Recovery and the rolling cap gate all new claims. |

Startup already recovered journaled claims; batch B also guarantees the final recovery pass after worker/main
exceptions (`tools/accept_lane.py:1546`, `:1588`). Recovery renews only within its persisted deadline, cancels known
or reconciled batches, and reports held files as deferrals; it never accepts (`tools/accept_lane.py:1492`).
If renewal discovers expiry, it cannot revive that claim (`lib/submitstore.ts:1682`); if release is still impossible,
expiry can still count as a lapse. Once recovery finishes, a persisted crash streak delays **new admissions** by
**60, 120, 240, 480, 960, 1920, then 3600 seconds**, capped there (`tools/accept_lane_feeder.py:225`,
`tools/accept_lane.py:1552`), in addition to systemd's 60 seconds; recovery time can consume this delay.
The active marker and deadline are saved before requests, so a crash during recovery or backoff increases the next
delay. Only a clean exit with an empty journal resets the streak (`tools/accept_lane_feeder.py:303`).
These measures cannot guarantee zero lapses through hard kills or unavailable site/gateway services. The round-1
fix adds the durable cap below, so this lane stops before repeatedly reclaiming a file into four-lapse quarantine.
Preserve the state directory and monitor pending claims before enabling live credit.

## Abandonment safeguard and operator reset

Under either existing **off-by-default `--loop` or `OMA_ACCEPT_LANE_KEYS=1` switch**, `feeder.json.abandoned.claims` records each abandoned claim
id once with its maximum possible lease-expiry timestamp. Every lost claim reply counts at expiry, even after all
discovered files were successfully released. A received claim reply with outstanding unacknowledged files also counts.
The journal's `reply_received` flag records the claim reply independently from discovery; `settled` requires that
flag and acknowledgement of all files. Neither empty nor nonempty discovery establishes settlement. The original
claim timestamp and 60-second margin bound only inferred defer acknowledgements, never empty renewal replies.
Old `confirmed` flags cannot distinguish an
empty renewal from acknowledged settlement, and older `settled` flags could come from partial discovery releases.
Pending journals without `reply_received` therefore migrate conservatively as reply unknown and unsettled;
recovery can still release them. Round-1 premature pending marks are reconsidered at expiry. Counting and journal
removal share one atomic, fsynced write, so a crash cannot lose or duplicate a count. No receipt contents, responses
or credentials are stored.

**Two distinct abandonments within the last 96 hours set `abandoned.blocked=true`.** New claim admission stops, cleanup
retains unresolved journals, a `CRITICAL` message is logged, heartbeat `state` becomes `blocked`, and the optional
`ACCEPT_LANE_STATUS_FILE` records `state=blocked` and `abandoned_claims`. Exit **3** permits systemd to retry while
the cap continues to prohibit new claims. Expired timestamps are pruned and the gate is recomputed on startup
and admission checks: it clears automatically as soon as fewer than two abandonments remain in the window.
Clean exits and restarts cannot bypass an active cap. Configuration/authentication failures still exit **2**.

**Cost of the block:** with exactly two recorded expiry timestamps `a1 <= a2`, admission becomes eligible at
`a1 + 345600` seconds (96 hours after the first), so the gate pauses claiming for exactly
`345600 - (a2 - a1)` seconds from the second recorded expiry, at most **345600 seconds (96 hours)**.
For expiries one hour apart, that is **342000 seconds (95 hours)**. If expiry is noticed late, the remaining pause
at observation time `now` is `max(0, a1 + 345600 - now)`. With more outstanding abandonments, the gate clears when
all but the newest have aged out. Actual claiming also waits for the next service retry, remaining crash backoff,
cooldowns and recovery. Benign 5xx or `unconfirmed` cases with only empty discovery conservatively consume this
budget even when the site assigned nothing; the block self-expires and never permanently latches. Acknowledged
deferrals avoid this budget only when the claim's own reply was received and all files were acknowledged.

To clear it before the window expires, stop the service, fix the crash/outage, and reconcile outstanding ownership (or allow its full
recorded lease to expire). Then, as the service user, atomically reset **only** `abandoned`; preserve `pending`,
cooldowns, restart metadata and check counters. For the example installation:

```sh
sudo systemctl stop lts-lane.service
sudo -u ltslane python3 -I - <<'PY'
import fcntl, importlib.util, json
from pathlib import Path
state = Path('/var/lib/lts-lane')
spec = importlib.util.spec_from_file_location('feeder', '/opt/lts-lane/accept_lane_feeder.py')
feeder = importlib.util.module_from_spec(spec)
spec.loader.exec_module(feeder)
with (state / 'feeder.lock').open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    data = json.loads((state / 'feeder.json').read_text())
    data['abandoned'] = {'claims': {}, 'blocked': False}
    feeder.atomic_json(str(state / 'feeder.json'), data)
PY
sudo systemctl reset-failed lts-lane.service
sudo systemctl start lts-lane.service
```

Do not remove `feeder.json`. Remaining pending entries are still recovered on restart and may conservatively
count again after this explicit operator reset. No service commands or reset were performed during this fix.

## Run on a box

Use a dedicated Unix service user and Python 3.10+; only the standard library is required. Install the reviewed
`accept_lane.py`, `accept_lane_feeder.py`, unchanged `leanfast.py`, and `receipt_keys.json` together in
`/opt/lts-lane`. Provision the bearer token and gateway secret through the existing secure credential mechanism,
as files readable only by the service user (`0400`). Never put their contents in arguments, shell commands,
environment files or logs. `LEANFAST_SECRET` remains refused.

Example `/etc/lts/accept-lane.env` contains only switches, URLs and paths. The values are for the hz1 feeder key
(at most 4 open jobs, 10 files/min): one claim at a time of at most 4 files, never more than 4 held. `ACCEPT_LANE_NEW_PATHS=1`
makes every claim ask the site to leave out submissions with a file whose path is already on main; those can never be
credited at acceptance (`path_on_main`), so checking them would only spend hz1 time. A site that does not echo
`newPaths` ignores it; the lane logs that and goes on.


```ini
ACCEPT_LANE_ENABLED=1
OMA_ACCEPT_LANE_KEYS=1
OMA_ACCEPT_LANE_INFLIGHT=1
OMA_ACCEPT_LANE_MAX_HELD=4
ACCEPT_LANE_MAX_FILES=4
ACCEPT_LANE_NEW_PATHS=1
OMA_ACCEPT_LANE_IDLE_ONLY=1
OMA_ACCEPT_LANE_ORDER=last
ACCEPT_LANE_SITE=https://lefttosolve.com
ACCEPT_LANE_SITE_KEY_FILE=/etc/lts/site-lane.key
LEANFAST_URL=https://YOUR-CHECKER-GATEWAY
LEANFAST_KEY_ID=lts-hzlane-1
LEANFAST_SECRET_FILE=/etc/lts/lts-hzlane-1.key
```

Minimal systemd service (replace the gateway placeholder above first):

```ini
[Unit]
Description=Accept-lane feeder
After=network-online.target
Wants=network-online.target

[Service]
User=ltslane
WorkingDirectory=/opt/lts-lane
EnvironmentFile=/etc/lts/accept-lane.env
StateDirectory=lts-lane
UMask=0077
ExecStart=/usr/bin/python3 -I /opt/lts-lane/accept_lane.py --loop
Restart=on-failure
RestartPreventExitStatus=2
RestartSec=60
TimeoutStopSec=180

[Install]
WantedBy=multi-user.target
```

For a manual run, set the same nonsecret variables, set `ACCEPT_LANE_STATE_DIR` to a persistent directory owned by
the service user, and run `python3 -I /opt/lts-lane/accept_lane.py --loop` as that user. Monitor the heartbeat and
pending claim count. Create `/var/lib/lts-lane/STOP` or send SIGTERM to stop. Remove only the STOP file before an
intentional restart; preserve the cooldown/release journal. No provisioning or service command was run here.

## Guillaume's side

- Confirm **#351306** is deployed before ON: lane claims must skip receipts with lapses >= 2. This offline change
  does not deploy or verify that site filter.
- Enable the Worker's **secret** `OMA_ACCEPT_LANE_KEYS` as its existing JSON map of lane name to SHA-256 token hash.
  This is different from the box's boolean `OMA_ACCEPT_LANE_KEYS=1`; the Worker must never receive the boolean as
  its key map. The actual bearer token stays in the box's protected file. Empty/unset Worker keys keep this path off.
- Enable the chosen accept mode and its required deployed schema: `OMA_ACCEPT_SHADOW=1` for sampling, or
  `OMA_ACCEPT_CREDIT=1` for live credit; keep `OMA_ACCEPT_KILL=0` only when operation is intended. Pin the checker's
  production receipt public keys in `OMA_HZ1_RECEIPT_KEYS`. Provision/authorize the lane's gateway credential and
  review per-key gateway capacity and `OMA_ACCEPT_LANE_RPM` (site default 30 requests/minute) for four live slots.
- Keep `batch-pr.yml` on `main` enabled with its existing `id-token: write` permission and main-index/admission
  synchronization. The box uses bearer authorization and does not obtain or impersonate an Actions OIDC token.
  No new workflow is authorized by this patch. For the existing Actions shadow comparison, the repository's
  `SITE_ACCEPT_SHADOW=1` must be coordinated with the Worker's shadow setting, as documented in `batch-pr.yml`.
- Confirm the live accept-to-main publisher/mirror workflow before enabling live credit. This checkout has no
  `tools/accept_mirror.sh` or `accept-mirror.yml`; the separate publisher/mirror deployment is an outstanding
  integration dependency. The feeder claims/checks/accepts/releases; it does not publish files to main.

## Offline validation (follow-ups to e22d55d7bc2)

- `python3 -I tests/test_accept_lane_feeder.py`: **139 tests passed**, including 8 new regression tests.
  New coverage checks definitive defer refusals across restart and between retries, uncertain defer outcomes,
  early/boundary/late retry sends despite renewals, slow journal writes and delayed replies, conservative migration
  of journals without a claim start, and first-attempt JSON 408/499 batch recovery in loop and key-only modes.
  Existing migration, crash-loop, rolling-window, concurrency, release, STOP and secret-exclusion tests pass.
  The legacy byte-for-byte comparison ran successfully; its missing-object branch is tested without fetching.
- `node --experimental-strip-types --no-warnings --test tests/acceptlane.test.mjs`: **20 passed**.
- Python syntax, `bash -n tests/test_accept_lane.sh`, and `git diff --check`: passed.
- `bash tests/test_accept_lane.sh` was not run because it starts local HTTP servers and this task prohibits network.
  No TypeScript install/typecheck was run: no site edits, and dependency installs are prohibited.
- No network access, dependency install, commit, push or service activation was performed. All edits are in this
  worktree; the two supplied review documents were read from the specified sibling review directory.

Open deployment follow-ups remain confirmation of the #351306 deployment, the separate publisher/mirror integration, and the conservative possibility of
an extra check count if a crash occurs between check-counter and journal writes. Expired checker work can outlive
its site lease, but recovery never accepts it. No unresolved implementation question blocks these two fixes.

An eventual PR is infrastructure: title `[infra] ...`, with the relevant issue reference when supplied, and a
maintainer/manual merge. No proof, statement, reduction, content or data file was changed.
