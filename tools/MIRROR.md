# Tier 1: main snapshots for `[batch]`

On hz1, a systemd timer publishes to the separate Cloudflare R2 bucket
`oma-mirror`. Set the repository variable `OMA_MIRROR_URL` to its **custom-domain
HTTPS base URL**, for example `https://mirror.example.org` (a path prefix is also
supported), containing `manifest.json` and `<sha256>.bundle`. No code assumes an
`r2.dev` hostname; public reads use the configured custom domain. Unset it to
restore the previous checkout, cache and GitHub clone path. This changes only the `batch` job in `batch-pr.yml`;
GitHub remains the origin and landing destination. Existing non-fast-forward push
refusals and landing checks are unchanged.

`mirror_snapshot.sh` maintains a persistent, **full bare main-only repository**.
Each run fetches only `refs/heads/main`, without tags, depth or object filters,
and produces an independently usable full bundle. It unbundles into an empty
repository and runs `git fsck --full` before accepting or uploading the snapshot.
Subsequent fetches transfer only changes. Publication uploads the immutable bundle first and atomically
replaces the manifest last. A failed or partial bundle upload never advances the
manifest. The manifest is
`{tip_sha, created_at, fetched_at, consecutive_failures, sha256, size}`, with UTC
RFC3339 timestamps, a hex SHA-256 and byte count. `fetched_at` is the last successful,
accepted GitHub fetch; `created_at` is the snapshot's creation/verification time.
Failed runs re-publish the last verified complete bundle with an increased failure
count and **unchanged timestamps**, so an outage cannot make an old snapshot fresh.
Keep old bundles for at least 24 hours so in-flight readers of earlier manifests can finish. Automatic retention/deletion is not built.

The consumer runs **before `actions/checkout`**:

1. Mirror: download/validate the manifest (both timestamps at most six hours old,
   at most five minutes in the future), size and checksum; clone/verify the full
   bundle locally.
   Require its main to equal `tip_sha`. Ask GitHub once with `ls-remote`, fetch main
   once with protocol v2, no tags and `--negotiation-tip=<tip_sha>`, then require
   main to equal that advertised tip and descend from the bundle tip. A tip moving
   during this check rejects the mirror rather than retrying the GitHub fetch.
   **The GitHub tip/ancestry check is mandatory; there is no disable setting.**
2. On rejection or unavailability, restore `oma-ws-v1-*` with `actions/cache` and
   run the existing `ws_cache_fetch.sh` validation/backoff/stale-preservation policy.
3. Only if neither source works, use the existing GitHub checkout/clone retries.
   Store downloads retry three times with jitter; cache/GitHub backoff stays intact.

The mirror's negotiated delta includes new blobs, so the initial sparse checkout
(`tools`, `data`, `.github`, plus cone-mode root files, depth 1) can be made from the
local seed. A second **local filtered clone** supplies WS: main only, non-shallow,
`blob:none`, no tags, index or worktree. It has the same shape as today's cached WS;
the temporary full seed is deleted. Subsequent application reads may hydrate blobs
from GitHub, just as before. A cache fallback likewise hydrates the bootstrap's
sparse files from GitHub; this is not a promise to remove all GitHub traffic. If
bootstrap hydration fails, the usable WS is retained for the later checks.

Logs use `oma-source=mirror|cache|github-delta|github-clone|producer`, `bytes`,
`seconds` and a result where applicable. Mirror bytes count HTTP payloads including
failed attempts. Cache bytes are restored disk bytes; GitHub bytes are object disk
size/growth, **not exact wire bytes**. Cache timing covers validation/fetch/bootstrap;
Actions reports its own restore duration. Initial fallback `actions/checkout`
retains its own progress/timing logs. A mismatch or stale manifest never emits
`ok=1`; stale cache outputs still prevent saving today's cache.

The workflow embeds the two trusted bootstrap scripts because they must run before
any checkout. After editing either, run `python3 tools/mirror_workflow.py`;
`--check` and the tests detect drift. Mirror-provided scripts are never executed
before GitHub tip verification. HTTPS and the controlled publishing account are
part of the trust boundary; the checksum alone is not an authenticity signature.

## One producer on hz1, every 15 minutes

Install `deploy/oma-mirror.service` and `deploy/oma-mirror.timer` in
`/etc/systemd/system/` on **hz1 only**, adjusting `ExecStart` if the checkout is not
at `/opt/open-math-agents`. Then run `systemctl daemon-reload` and
`systemctl enable --now oma-mirror.timer`. Units are shipped but not installed or
enabled by this change. Remove/disable any previous `mirror_snapshot.timer`
before enabling this one; do not schedule another producer for this bucket.

The service uses `Nice=19`, `IOSchedulingClass=idle`, `CPUQuota=50%`, and
`MemoryMax=2G` to give hz1's live checks priority. Its own persistent state is
`/var/lib/oma-mirror`; it does not reuse the live checking repos. It runs as root
to read the root-only config, with `ProtectSystem=strict`, `ProtectHome=true`,
`NoNewPrivileges=true`, and `StateDirectory=oma-mirror` as its writable directory.
The runtime limit is under 15 minutes; `flock` also prevents overlap with manual
invocations. A skipped overlapping invocation does not count as a failure.

Create `/etc/oma-mirror/` as root (mode 700) and `/etc/oma-mirror/r2.env` as root
(mode 600). The script itself reads this file; do not put secrets in ExecStart,
shell arguments, or the unit. Example **placeholders**, in shell assignment syntax:

```sh
OMA_MIRROR_R2_ACCOUNT_ID='<32-character-account-id>'
OMA_MIRROR_R2_BUCKET=oma-mirror
OMA_MIRROR_R2_ACCESS_KEY_ID='<bucket-scoped-write-key-id>'
OMA_MIRROR_R2_SECRET_ACCESS_KEY='<bucket-scoped-write-secret>'
# Optional fine-grained GitHub token: read-only Contents for this repository only.
# OMA_MIRROR_GITHUB_TOKEN='<token>'
# Alert after this many consecutive failed runs; default 3.
OMA_MIRROR_WARN_AFTER=3
```

Replace the placeholders before use. The script rejects a default config that
is not root-owned or has permissions other than 400/600. Uploads go through the
S3 API at `https://<account>.r2.cloudflarestorage.com/<bucket>/...` using curl
[`--aws-sigv4 "aws:amz:auto:s3"`](https://curl.se/docs/manpage.html#--aws-sigv4); credentials
are in a mode-600 temporary curl config, removed on exit. No Node uploader, SDK, HF adapter, or dependency is added.
Producer prerequisites are Bash, Git, curl with SigV4 support, GNU coreutils
(`timeout`, `sha256sum`, `stat`, `base64`), and `flock`. Consumers also use Python 3.

The producer fetches only `refs/heads/main` from
`https://github.com/lefttosolve2/open-math-agents`, anonymously by default. It
ignores ambient Git credentials and tracing. With the optional token, it writes
an `http.extraHeader` to a mode-600 temporary Git config selected through
`GIT_CONFIG_GLOBAL`, then removes that file on exit. Neither the raw token nor
its encoded authorization header appears in process arguments.

Failed fetches, including HTTP 429s, use jittered exponential backoff starting at
30 seconds, doubling with up to 25% positive jitter and capped at 600 seconds.
Retries stop within a ten-minute fetch budget, reserving the remainder of the
15-minute slot for bundling and publication. A fetch gets only the remaining
fetch budget; the whole script has an 890-second timeout (plus at most 5 seconds to
stop), including manual runs. A retry that cannot fit is left to the next timer
run. systemd supplies an additional runtime bound.

`last-good`, the content-addressed bundle, and `failures` in the state directory
survive restarts. A candidate must descend from or equal the last accepted tip;
older or divergent GitHub responses are rejected. This watermark is written
**before** uploading the manifest, so a crash or lost PUT response cannot cause
rollback on the next run. A newer verified fetch may therefore be retained even
if its upload failed. Failed refreshes re-publish the last good bundle; if the
store is unavailable, existing remote objects stay usable. The counter resets
only after a fresh fetch, bundle verification and publication all succeed. It is
written ahead so interrupted runs count too. Failures at or above
`OMA_MIRROR_WARN_AFTER` log `ALERT` to the systemd journal. There is no last-good
publication on an initial failure before any complete bundle exists. Keep the
persistent state with the bucket; do not reset it or run independent producers
against an existing bucket. Retention is manual for both local and remote bundles.

`OMA_MIRROR_STORE` remains pluggable: `r2` (default) or `path`. For offline tests or
an existing HTTPS server, set `OMA_MIRROR_STORE=path`, `OMA_MIRROR_STATE` and
`OMA_MIRROR_PATH`. Path publication uses temporary files and atomic rename on the
same filesystem. The optional `OMA_MIRROR_ENV_FILE` override supports a different
owner-only config in development; the production path remains root-only. Upstream
is fixed; offline tests redirect transport with Git stubs rather than a production
upstream override.

## Consumer configuration

Public mode needs only repository variable `OMA_MIRROR_URL`, set to the R2
**custom domain** base URL. Both objects are fetched with plain HTTPS GET, with no
write credentials in Actions. Configure `manifest.json` with
`Cache-Control: no-cache, max-age=0` and bundles with immutable caching; do not
install a custom-domain cache rule that overrides the manifest's freshness policy.

Optional private mode uses Actions secrets `OMA_MIRROR_R2_READ_KEY_ID` and
`OMA_MIRROR_R2_READ_SECRET`, scoped to read only this bucket. Set both or neither;
a half-configured pair rejects the mirror and uses the existing fallback. In
private mode, `OMA_MIRROR_URL` must be a base endpoint that accepts SigV4 GETs,
for example `https://<account>.r2.cloudflarestorage.com/oma-mirror`. A public R2
custom domain alone is not an S3 authentication endpoint. See Cloudflare
[S3 configuration](https://developers.cloudflare.com/r2/get-started/s3/) and
[custom-domain signing limitations](https://developers.cloudflare.com/r2/api/s3/presigned-urls/).
The URL is used as-is; there is no hostname rewriting or inferred account/bucket. Both GETs use curl
SigV4 with `auto:s3` and credentials passed through environment variables into a
mode-600 temporary config, removed on exit. Signed requests do not follow redirects.
GitHub tip verification and the six-hour age limit apply equally to both modes.

The workflow embeds trusted bootstrap scripts; after editing them, regenerate
with `python3 tools/mirror_workflow.py`. Offline checks (GNU tools on macOS):

```sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_mirror.sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_ws_cache_fetch.sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_batch_setup.sh
```

The mirror suite uses real local Git repositories and bundles, with offline Git
and curl transport stubs. It covers path publication through checkout, R2 endpoint
and upload ordering, public/custom-domain and signed GETs, credential-file modes
and cleanup, no secrets in Git/curl argv, jittered retries, lock contention,
partial creation/uploads, failure counters, rollback/divergence and lost PUT replies,
mandatory tip checks, stale manifests and workflow cache/GitHub fallbacks.

## proofs/ split — design note only

A future split could keep proof bodies in a separate versioned store while Git
retains the catalogue and immutable content references. It would need a migration
plan for historical references, availability/retention guarantees, and validation
that binds each retrieved body to its committed reference. Measure bundle size
and clone cost before deciding on that design. This amendment implements no split,
proof migration, new proof store, or change to `proofs/`; tier 1 still contains the
full main history and all its objects in an independently usable bundle.

## Tier 2 design note — not implemented

An hz1 bare mirror could serve Git smart HTTP over HTTPS to lanes and the merger,
with a bounded ref set for main and active PR heads. One updater would fetch those
refs; readers would negotiate incremental packs with hz1 and compare required tips
with GitHub. Authenticate readers, constrain/prune PR refs, retain objects needed
by active jobs, and measure bandwidth/availability before routing traffic. Landing
pushes would still target GitHub and refuse non-fast-forward updates. This change
does not build that server, change lane/merger routing, or mirror PR heads.
