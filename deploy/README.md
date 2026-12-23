# OMA heads producer

Install `tools/heads_index.py` and the publisher's `tools/writer_mirror.py`
(59ae453 or newer) together under `/opt/oma/tools`. Python 3.10+ and the
standard library suffice. The producer does not spawn subprocesses.

## Credentials and service

The service runs as root so it can read `/etc/lts/github-rest.token`, owned by
root with mode 0600. An external service renews this token every 30 minutes;
it is valid for 60 minutes. The file contains the raw token on one line, with
an optional final newline. Renew it using an atomic file replacement so the
producer cannot read a partially written token. The credential needs repository
contents and pull request read access, including GraphQL access.

`HEADS_TOKEN_FILE` overrides the token path. The producer rereads the file at
the beginning of **every cycle**, and rereads/retries once on HTTP 401, at most
once per cycle. It discards the in-memory token after the cycle. Missing or
invalid files fail closed. There is no environment-token fallback, App auth,
JWT signing, or openssl dependency. Never put the token in a command line or
environment variable. API diagnostics are fixed messages, without bodies,
request headers, or underlying transport exceptions.

Create `/etc/oma-heads/env`, root-owned mode 0600, with configuration only:

```ini
HEADS_REPO=OWNER/REPO
```

Install `oma-heads.conf` in `/etc/tmpfiles.d/` and run
`systemd-tmpfiles --create /etc/tmpfiles.d/oma-heads.conf` to provision the public
directory before the service's read/write sandbox is set up. Install
`oma-heads.service` in `/etc/systemd/system/`, reload systemd, and enable
and start the service after the Host has provisioned the token. The unit uses
`UMask=0077`, `ProtectSystem=strict`, `ProtectHome=true`, `PrivateTmp=true`, and
`NoNewPrivileges=true`. Its writable paths are the private state directory
`/var/lib/oma-heads` and the public output directory `/var/lib/oma-heads-public`.
The state directory has mode 0700; tmpfiles provisions the separate output
directory with mode 0755. Only private state belongs in `StateDirectory`, so
restarts never temporarily chmod the public directory to 0700. Do not expose
the state directory through the web server.

`HEADS_STATE` defaults to `/var/lib/oma-heads/state.sqlite3`. `HEADS_OUT` is a
**directory**, default `/var/lib/oma-heads-public`; output is `HEADS_OUT/heads.json`.
The producer explicitly chmods each replacement file to **0644**, even with
the service umask. Publication uses fsync, atomic replacement, and a directory
fsync. To change these paths, change the environment and the unit's
`StateDirectory`, `ReadWritePaths`, `ExecStartPre`, and tmpfiles rule together;
provision the new output directory with mode 0755 and traversable parent directories. Keep
the database and token outside the output directory.

`MemoryMax=512M` allows room for active/shadow maps, JSON copies, and SQLite at
the tested 55,000-PR scale while bounding the daemon's footprint. The serialized
index is capped at 32,000,000 bytes. Extremely large repositories may hit the
memory cap; a restart leaves the prior atomic file, which the publisher will
reject once stale. This is a deployment allowance, not a measured peak-memory
guarantee.

## Collection and shared budget

Every 240 seconds (`HEADS_INTERVAL`), REST list pages request `state=all`, sorted
by updated time descending, to catch moves, closes, merges, and reopens. A full
reconcile runs on boot, daily, and after repeated degraded cycles using GraphQL
`pullRequests(states:OPEN, orderBy:{field:CREATED_AT,direction:ASC})` with stable
cursors and inline `headRefOid`, `baseRefName`, `author`, and `updatedAt`.
Full-reconcile starts are separated by at least one monotonic hour, including
after failures, stale observations, and restarts. While a required reconcile
is cooling down, cycles hold (`complete=false`, or an expired prior file).
Valid checkpoints resume without restarting GraphQL. Invalid/expired checkpoints
and absent or unpublished baselines bypass this start guard; request budgets
still apply. The cooldown is persisted independently of completion times.
Reconcile pages and cursors persist together; a REST catch-up completes before
promotion. An unpublished checkpoint resumes while its own reconciliation start
is less than 30 minutes old, independent of the retained publication observation
or cutoff age. The REST catch-up from that cutoff covers the intervening gap.
Published reconciliations retain the six-hour checkpoint ceiling. Future or
legacy-clock checkpoints restart. Local `attempt_started`/`attempt_finished`
timestamps are recorded separately on every attempt; they never refresh
publication evidence. Run mode waits for durable backoffs, including on startup.
Each accepted response anchors GitHub time to
`(Date, monotonic time at receipt)`. Between responses, `server_now = Date +
monotonic elapsed since receipt`. Each pass boundary captures `server_now - M`,
where `M = 2 seconds + the anchoring request's monotonic RTT`; the two seconds
cover whole-second Date/updated_at granularity. Refreshing the anchor never
changes an already-captured boundary. A fresh Date differing from the previous
anchor's prediction by more than `anchor RTT + response RTT + 2 seconds` fails
the cycle with a clock anomaly and clears the anchor. Every cycle also clears
the anchor, so a long-lived run remeasures the clock on its next request. The
local wall clock is used for the ±60-second Date sanity check, diagnostic attempt
times and publication freshness, not scan boundaries or observation timestamps.
Full-reconcile cutoffs persist in GitHub time, marked `server-monotonic`;
older checkpoints restart safely. The monotonic anchor is never persisted:
every process restart obtains a fresh response before taking new boundaries.

A REST row newer than the last in-order row is still applied if its timestamp
is at or after this pass's fixed, margin-adjusted start minus `HEADS_INDEX_LAG`:
GitHub's sort index can lag a payload updated before the pass began.
Such rows do not reset the descending page
boundary, but remain in all membership and tie checks. Historical inversions,
invalid timestamps, and duplicate PR numbers fail closed. A `read_page` gap
logs only the page number and `(number, updated_at)` pairs to stderr, redacting
malformed fields; `rows: null` means the API did not return a usable page.

A skipped payload at either side of a page boundary can hide a split tie even
when the retained timestamps strictly descend. Page-edge timestamps within the
pass's inclusive lag window are uncertain too. The nearest non-lagged timestamps
on either side bound the possible hidden keys, including equality at both ends.
For a trailing edge, read the next page even at a cutoff stop to obtain that bound.
One bounded, shifted `per_page` request must then cover the entire timestamp
interval with strict non-lagged witnesses on both sides, or the collection's
beginning/end. Separate responses never jointly prove membership. This also
resolves the old boundary if the lagged payload has since indexed and moved.
If no bounded window covers the interval, hold with `uncertain lagged page boundary`.
The check includes tie rereads, cutoff-crossing pages, and the certifying tail
reread. Interior spikes enclosed by non-lagged rows remain acceptable.

After the initial descending scan, at most three tail passes catch rows that
moved ahead of the cursor. `HEADS_INDEX_LAG` sets the assumed maximum sort-index
lag L in seconds (default 60; finite and nonnegative). Before each tail, wait
until at least L monotonic seconds after the previous pass started. Both
certifying reads must cross the previous pass's fixed margin-adjusted boundary
minus L, on page 1. A multi-page tail cannot certify. An immediate reread permits
new/newer members and older boundary witnesses leaving the page, but every
missing member within the coverage window needs a newer REST observation.
Split-tie obligations must also be resolved. The overlap is
`max(120, L + 2)` seconds; both the watermark retreat from the first-pass boundary
and the next incremental scan's overlap use it. An interrupted lag wait holds.

`heads_observed_at` is the certified coverage time C: the preceding pass's
fixed boundary minus L (the boundary already subtracts RTT/granularity margin).
It is not the completion or publication time. Every usable row must match its
PR's true head and open state at C; changes in `(C, publication]` can be absent.
`heads.json` is a planning hint: live GraphQL and the push lease independently
bind at landing. Freshness expires 600 seconds after C, even if generated later.

`list_started_at` is the earlier of the first pass's margin-adjusted boundary
and C, including the lag lookback as needed. The watermark remains the first
pass boundary minus overlap, so `watermark <= list_started_at <= C <= generated_at`.
The consumer still requires `row.updated_at <= watermark`: recent observations
are retained but held until a later certified cycle advances the watermark.
This also prevents post-C payloads from becoming usable as evidence for C.

After three unsuccessful tails, the cycle holds the watermark and publishes
`complete=false`; the consumer holds. On a busy repository there may be no
single-page stable tail for that cycle, or for several cycles. This is an
intentional liveness limit, not evidence that the scan was complete. Old
observations still age out after 600 seconds. Unstable page-boundary timestamp
ties also fail closed; split ties require rereading both pages and confirming
membership. There is no REST full-reconcile fallback or per-PR GET. Rows contain
only `number`, `state`, `head_sha`, `base_ref`, `author`, and `updated_at`.

The deterministic offline tests include a 400-PR immediate-index workload and
a 49,000-open / 300,000-total PR workload with continuous traffic during GraphQL,
REST, and waits: 600 updates/hour in expectation including 10–15-row bursts,
200 closes/merges/hour, 500 new PRs/hour, 0.3–1 second request latency, 0.5% 502s,
and sort-position delays uniform over 0–10 seconds with occasional 30 seconds.
Payloads change immediately; sort positions change independently. The latter
test reports cold boot and 100 incremental cycles (also breaking out the first
50), exceeding six simulated hours. It checks every usable row against exact
event history at C, and reports the fraction of current open heads usable,
publication age of C, and allowed post-C differences separately.

`python3 tests/simulate_heads_index.py --hours 30 --seeds 20 --jobs 8 --fast
--output PATH` runs 320 offline scenarios: seeds 800–819, both `run` and fresh
`once` processes, and independent 0%/0.5% 502s at a 240-second cadence. Traffic
either sends 50% of updates and closes to PRs created in the last ten minutes,
or sends all head updates to open PRs in the first 100 sort-index positions.
Lag is uniform 0–10 seconds plus 2% at 30 seconds, or uniform 0–60 seconds.
Every 30 minutes it also injects a payload update at alternating trailing and
leading REST page edges, leaving the real sort key unchanged for five seconds.
Each run includes cold boot and spans the daily reconcile interval. Every usable
published row is checked against exact event history at C. Results include
certification, expired-or-incomplete outage duration, failure streaks, reconcile
starts, GraphQL/REST calls per day, injected boundary events, and boundary repair
attempts/resolutions/uncovered holds. API failures during a repair remain API
failures rather than uncovered holds. `--fast` caches immutable
rows and skips fsync/output serialization; omit it for disk-backed verification.
Use `--traffic` / `--lag` / `--mode` to select a subset of the matrix.

The central REST allocation is **1,000 requests/hour shared with another
service**. This producer defaults to **800/hour**, reserving 200 for that
service; coordinate any larger allocation with its owner. The rolling-hour
counter ages only by persisted monotonic elapsed time, survives restarts and
wall-clock jumps, and cannot be configured above 1,000. An upgrade retains old
receipts for at least another hour; a monotonic reset can delay budget recovery.
Every attempt, including a 401 retry, is counted. The server's
`X-RateLimit-Remaining` is also
checked (except on 401, whose unauthenticated bucket is ignored before the
single credential refresh/retry): below 500 (`HEADS_REST_REMAINING_FLOOR`, minimum
500), stop the current cycle and retain the old watermark until
`X-RateLimit-Reset` (at least 60 seconds;
use one hour if reset is absent). This cannot reserve requests against a second
service that independently exceeds its allocation; coordinate both services.
GraphQL has its own durable budget (`HEADS_GRAPHQL_MAX_PER_HOUR=5000`), with
reported costs and reset times honored. Retry-After, reset-header, transport,
and damaged-state cooldowns use the same persisted monotonic logical clock as
the budget. Absolute API deadlines are converted to durations using GitHub's
Date, so wall-clock jumps cannot release cooldowns early. A monotonic reset can
delay recovery. Upgrading legacy wall-clock backoffs retains at least a full
monotonic hour, or the estimated remaining wait if longer.

An upgrade removes the old file-count cache and extra row fields while keeping
budget/backoff records. An old REST reconcile checkpoint starts over in GraphQL.
Do not delete the state database to reset budgets. Stale observations are never
rejuvenated merely to pass the consumer's freshness check.

## HTTPS delivery: Host decides

**hz1's HTTPS front is the lts-api gateway at `157-180-12-53.sslip.io`.** nginx
may not exist there. The Host decides whether the existing gateway serves the
static file directly or uses another static server. `oma-heads-nginx.conf` is
an **optional snippet**, not a requirement to install nginx or change routing.
If used, include it in the chosen existing HTTPS virtual host and adjust its
alias to match `HEADS_OUT`.

The gateway/static server should read only `heads.json`, supply Content-Length
and `Content-Type: application/json`, disable caching (`Cache-Control: no-store`),
and return a direct 200 response without compression, conditional 304 responses,
authentication challenges, or redirects. It must be able to traverse the output
path and read the 0644 file. No GitHub token is needed for this public index.

After the Host chooses and verifies the route, give the publisher an
`OMA_HEAD_INDEX_URL` such as:

```ini
OMA_HEAD_INDEX_URL=https://157-180-12-53.sslip.io/heads.json
```

The actual publisher URL **must use HTTPS, must not redirect, and must not
contain userinfo** (`user:password@host`). The example route is not asserted to
exist. Local file paths are useful only for offline validation, e.g.
`python3 tools/heads_index.py check /var/lib/oma-heads-public/heads.json`.
No live deployment or route validation is part of this offline change.
