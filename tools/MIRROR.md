# Tier 1: main snapshots for `[batch]`

Set the repository variable `OMA_MIRROR_URL` to an HTTPS directory containing
`manifest.json` and `<sha256>.bundle`. Unset it to restore the previous checkout,
cache and GitHub clone path. This changes only the `batch` job in `batch-pr.yml`;
GitHub remains the origin and landing destination. Existing non-fast-forward push
refusals and landing checks are unchanged.

`mirror_snapshot.sh` maintains a persistent, **full bare main-only repository**.
Each run fetches only `refs/heads/main`, without tags, depth or object filters,
and produces an independently usable full bundle. Subsequent fetches transfer
only changes. Publication uploads the immutable bundle first and atomically
replaces the manifest last; failed fetches/uploads leave the old manifest intact.
The manifest is `{tip_sha, created_at, sha256, size}`, with a UTC RFC3339 timestamp,
hex SHA-256 and byte count. Keep old bundles for at least 24 hours so in-flight
readers of earlier manifests can finish. Automatic retention/deletion is not built.

The consumer runs **before `actions/checkout`**:

1. Mirror: download/validate the manifest (at most six hours old, at most five
   minutes in the future), size and checksum; clone/verify the full bundle locally.
   Require its main to equal `tip_sha`. Ask GitHub once with `ls-remote`, fetch main
   once with protocol v2, no tags and `--negotiation-tip=<tip_sha>`, then require
   main to equal that advertised tip and descend from the bundle tip. A tip moving
   during this check rejects the mirror rather than retrying the GitHub fetch.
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

## One producer, every 15 minutes

Use the supplied `mirror_snapshot.service` and `.timer` on **one** Linux machine
(hz1 or any host with persistent storage). Adapt `User` and `ExecStart` to its local
checkout, install both units, and enable the timer. The timer runs every 15 minutes;
`flock` prevents overlaps, including direct script invocations. Units are provided,
not installed or enabled by this change. Do not also schedule another producer.

Example `/etc/oma-mirror.env` (protect it when it contains credentials):

```ini
OMA_MIRROR_STATE=/var/lib/oma-mirror
OMA_MIRROR_STORE=path
OMA_MIRROR_PATH=/srv/oma-mirror
```

Serve `OMA_MIRROR_PATH` over HTTPS at `OMA_MIRROR_URL`. Rename is atomic on the
same filesystem; temporary uploads have dot-prefixed names. Configure the server
with `Cache-Control: no-cache` for the manifest and immutable caching for bundles.
`OMA_MIRROR_REPO` optionally changes the upstream (defaults to this repository's
GitHub HTTPS URL); local file origins support offline tests.

Other store adapters use `tools/mirror_store.mjs`, streaming uploads with the
existing `lib/hfbucket.ts` S3 signer and HF endpoint defaults. The proof-body client
has fixed object keys, and the R2 binding runs only inside Workers, so neither is
used directly for these large arbitrary objects. No SDK/dependency is added:

| Store | Required configuration | Optional configuration |
|---|---|---|
| `hf` | `OMA_MIRROR_BUCKET`, `HF_S3_KEY_ID`, `HF_S3_SECRET` | `OMA_MIRROR_ENDPOINT`, `OMA_MIRROR_REGION` (HF defaults) |
| `r2` | `OMA_MIRROR_BUCKET`, `OMA_MIRROR_ENDPOINT=https://<account>.r2.cloudflarestorage.com`, `R2_ACCESS_KEY_ID`, `R2_SECRET_ACCESS_KEY` | `OMA_MIRROR_REGION` (default `auto`) |
| `path` | `OMA_MIRROR_PATH` | Serve the directory through the existing HTTPS server |

Use a dedicated mirror bucket and a publicly readable HTTPS endpoint or an existing
read gateway exposing its root as `OMA_MIRROR_URL`. Consumers do not receive write
credentials; the private HF S3 endpoint itself is not an anonymous download URL.
The producer needs Git, Bash, GNU coreutils (`timeout`, `sha256sum`), `flock`, and
Node with type stripping (22.6+ for HF/R2). Consumers also use curl and Python 3.
Full bundles are intentionally the only tier-1 format; measure their logged size
before considering a full-daily/incremental chain with more complex retention.

Offline checks (GNU tools on macOS):

```sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_mirror.sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_ws_cache_fetch.sh
PATH="/opt/homebrew/opt/coreutils/libexec/gnubin:/opt/homebrew/opt/util-linux/bin:$PATH" /opt/homebrew/bin/bash tests/test_batch_setup.sh
```

## Tier 2 design note — not implemented

An hz1 bare mirror could serve Git smart HTTP over HTTPS to lanes and the merger,
with a bounded ref set for main and active PR heads. One updater would fetch those
refs; readers would negotiate incremental packs with hz1 and compare required tips
with GitHub. Authenticate readers, constrain/prune PR refs, retain objects needed
by active jobs, and measure bandwidth/availability before routing traffic. Landing
pushes would still target GitHub and refuse non-fast-forward updates. This change
does not build that server, change lane/merger routing, or mirror PR heads.
