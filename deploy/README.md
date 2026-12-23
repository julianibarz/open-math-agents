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
Reconcile pages and cursors persist together; a REST catch-up completes before
promotion. Checkpoints older than six hours or ahead of the validated server
clock restart the reconcile. Each accepted response anchors GitHub time to
`(Date, monotonic time at receipt)`. Between responses, `server_now = Date +
monotonic elapsed since receipt`. Each pass boundary captures `server_now - M`,
where `M = 2 seconds + the anchoring request's monotonic RTT`; the two seconds
cover whole-second Date/updated_at granularity. Refreshing the anchor never
changes an already-captured boundary. A fresh Date differing from the previous
anchor's prediction by more than that response's `RTT + 2 seconds` fails the
cycle with a clock anomaly. The local wall clock is used only for the ±60-second
Date sanity check, not scan boundaries or observation timestamps.
Full-reconcile cutoffs persist in GitHub time, marked `server-monotonic`;
older checkpoints restart safely. The monotonic anchor is never persisted:
every process restart obtains a fresh response before taking new boundaries.

A REST row newer than the last in-order row is still applied if its timestamp
is at or after this pass's fixed, margin-adjusted start: GitHub's sort index
can lag a live payload update. Such rows do not reset the descending page
boundary, but remain in all membership and tie checks. Historical inversions,
invalid timestamps, and duplicate PR numbers fail closed. A `read_page` gap
logs only the page number and `(number, updated_at)` pairs to stderr, redacting
malformed fields; `rows: null` means the API did not return a usable page.

After the initial descending scan, at most three tail passes catch rows that
moved ahead of the cursor. A tail certifies only if it reads **one page**, its
oldest row is strictly older than the previous pass's GitHub-clock start minus
M, and an immediate reread of that same first page has identical
`(number, updated_at)` membership and pagination. An empty first page must also
be reread empty. A multi-page tail can never certify, regardless of the newest
timestamp it observed. A failed certificate starts another tail pass. On
success, the proposed watermark is `GitHub-clock first-pass start - 120 seconds
- M` (never decreasing the existing watermark). The published list start is
the captured first-pass boundary; observation and generation times also use
the server anchor. Incremental scans start from the existing GitHub-clock
watermark minus the 120-second overlap.

After three unsuccessful tails, the cycle holds the watermark and publishes
`complete=false`; the consumer holds. On a busy repository there may be no
single-page stable tail for that cycle, or for several cycles. This is an
intentional liveness limit, not evidence that the scan was complete. Old
observations still age out after 600 seconds. Unstable page-boundary timestamp
ties also fail closed; split ties require rereading both pages and confirming
membership. There is no REST full-reconcile fallback or per-PR GET. Rows contain
only `number`, `state`, `head_sha`, `base_ref`, `author`, and `updated_at`.

The deterministic offline load test uses 400 PRs, 100-row pages, whole-second
timestamps, 250 ms per response, and Poisson arrivals at 10 updates/minute
(seed 41). Across 120 cycles spaced 240 seconds apart, 120/120 certified, with
six extra tail passes and zero held cycles; 4,774 updates produced an observed
9.90 updates/minute. This describes that mock workload, not a production
availability guarantee. A separate 200-PR busy-tail test holds after the bound
even with stable page membership.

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
