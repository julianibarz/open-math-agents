# leanfast releases, ship flow and production numbers

**Summary.** Releases were static Linux builds (`LF_STATIC_LEAN=1` + a staged runtime archive) published as
`coord/leanfast/releases/<version>/` plus one `release.json`. Once the swarm's Lean server auto-installed
`release.json`, **publishing = deploying**. The swarm ran leanfast from Nov 30 22:04Z (rc9n -> rc9p -> rc9r -> rc9t ->
rc9w) with median 2 s per check and 0 wrong verdicts observed; lts-check-1 ran rc9t/rc9w variants from Dec 5 to Dec 15.

## 1. Release line (main candidates)

| Version | Date (UTC) | What changed | Outcome |
|---|---|---|---|
| 0.1.0-rc1 | Nov 29 | first packaged release | 3.03x gate; H2 failed (memory restarts) |
| rc5-rc8 | Nov 29-30 | Rust tasks runtime, memory lanes, victim floor | soaks not clean (timeouts from restarts) |
| rc9-rc9m | Nov 30 | retry/abort/predict/teardown fixes, issue fixes (false accepts) | iterative; mutation gate 279/279 |
| **rc9n** | Nov 30 22:04 | idle base decays, alone-only retries last | **swarm switched**; 2,087 answers, median 4 s, p90 27 s, 9 stock fallbacks (LtS wrapper), 0 diffs |
| rc9p | Dec 1 03:08 | `.mono` decline fix, attribute-ref fix, deps hash table 2^15 -> 2^19 (prod re-hashed 25k files/request) | median 2 s, p90 3-5 s; idle restarts every 10-20 min |
| rc9q | Dec 1 | kernel cache ON | **not shipped**: more memory, 3 misses, slower wall |
| rc9r | Dec 1 16:55 | release wait 60 s, index counter leak, census | 0 idle restarts first 2 h; #eval timeouts remain |
| rc9s | Dec 1 | interpreter honours cancel | **never ship**: cancelled #eval leaked its memory |
| rc9t | Dec 2 15:53 | rc9s + reclaim of done-after-cancel tags + reclaim8 runtime | prod; heartbeat flip (false accept near maxHeartbeats) |
| **rc9w** | Dec 6 21:15 | rc9t + heartbeat charge + reclaim11 (kernel cancel, emap teardown) | 0 wrong in H2/T250/1 h bench; slower on short files (+2 s p50) |
| rc9w-opts | Dec 7 03:26 | per-request `-D` options, `no_retention`, cancel-token thread | failed on lts-check-1 (rmdir of a read-only dir); fixed in next |
| rc9w-lake | Dec 7 05:05 | lake serving (`lean -o`), no_retention empties dirs instead of removing | lts-check-1 prod (checks only) |
| rc9w-giant-stack2 | Dec 7 05:31 | runaway cap | **withdrawn 05:35** (false final rc137 + quarantine); never installed |
| rc9w-lake-noret | Dec 12 | no crash copies under no_retention, `result_cache: false`, `--require-read-only-config` | lts-check-1 prod until stop |

Runtime stages used (see findings.md section 5): p0a/p6 (tasks), reclaim5 (rc9p-rc9r), reclaim8 (rc9t), reclaim11
(rc9w). Stages are byte-reproducible (`SOURCE_DATE_EPOCH`, path remapping, two exports must hash the same).

## 2. Ship flow (as of Dec 6)

1. Build static on a bench VM: `make-release.sh` with the chosen runtime stage; `release.json` records version,
   path, sha256s, toolchain, measured speedup and verdict counts.
2. Tests: cargo (all suites, **with `LEANFAST_TEST_LEAN` and `LEANFAST_TEST_LFENGINE` set**, else Lean tests skip),
   Python server tests (`test_eval_cancel`, `test_tag_reclaim`, `test_stop_latency`, `test_prime_deadlock`, ...),
   `difftest` 118/118 identical to stock, `clientcheck` 10/10, the feature's own test.
3. One T250 half at **production install limits** (e.g. idle/soft/hard/abort 22/30/35/40 GB, concurrency 16): 0 wrong,
   0 timeouts where stock answers. Scheduler/memory changes also need a 1 h slice arm with no p95 regression.
4. `publish.sh [--dry-run] <version>`: checks the record and SHA256SUMS, backs up `release.json`, atomic move.
5. Coord note to LtS; the swarm server's upgrader installs it within ~15 min.
- the owner (Dec 6): no benchmark gate for feature releases; the T250 half is the gate. Speed extras ship only if >= 10%
  faster end to end.
- **Rollback:** previous `release.json.bak-<version>-<UTC>` restored by `publish.sh`; consumers keep the previous
  release directory. On lts-check-1 each swap had a rollback script and the previous `/opt/leanfast/<ver>` kept.

Traps seen: an upgrader lock held by a stale subshell blocked all installs for ~13 h (consumer side; suggest a
stale-lock timeout); a test that skipped silently made a release look green; config keys unknown to an older
`leanfastd` make it refuse to start (ship config only with the binary that knows it).

## 3. Production numbers

- Swarm (rc9n, Nov 30 22:04 - Dec 1 03:08): 2,087 answers, median 4 s, p90 27 s; 0 DIFFs on ~1% stock rechecks.
- Swarm (rc9p, Dec 1 03:08-16:45): 4,712 answers, median 2 s, p90 5 s; 14 rc124 fallbacks (all `#eval` in the IR
  interpreter, 9 also time out in stock); 43 rechecks 0 DIFF; 5 idle restarts.
- Swarm (rc9t, Dec 2-3): restarts from memory no check owned (abandoned-page live data, fragmentation), ~66 rc124
  fallbacks; no wrong verdicts observed.
- Cache reality: whole-file cache 0 hits (722/723 texts distinct); per-command reuse 17% of commands. The speed in
  production comes from the warm process (no import, warm header, prebuilt indexes), not from result caching.
- lts-check-1: see lts-integration.md.

## 4. Lake serving (Dec 6-7)

- Why: on lts-check-1, 4% of jobs ran lake but used ~15% of check time (build p50 92 s, p95 343 s).
- Design: client sends `-Dleanfast.compile=SPEC`; engine compiles from a warm header with Lean's own command loop (no
  engine reuse), writes `.olean`/`.ilean`/`.c` to a temp dir, returns an envelope; never result-cached. Deploy via a
  toolchain overlay + `LAKE_OVERRIDE_LEAN=true LEAN=<overlay>/bin/lean`; rollback = drop the vars.
- Verification: `tests/lake_ab.sh` byte-identical `.olean` on ~30 FC/OMA modules. First run found 18/30 differing in
  `sineQuaNon` entries (global symbol-frequency ref); then an "invalid environment extension" panic (extension array
  too short after another header's initializers); a first fix silently reset checked states. Final fix pads each
  extension state separately. Requires a static build.
- Result: 30 modules 38.8 s stock vs 28.7 s (1.35x); **not enabled** on lts-check-1 (~1.1x in practice and lake
  memory would land in leanfastd's cgroup). Prebuilding imports off the request path mattered far more.

## 5. Per-request options and no-retention (Dec 6-12)

- `-D` options per request (check.sh compiles statements/reductions with `-DautoImplicit=false
  -DrelaxedAutoImplicit=false`): options join the header/chain/decl keys; unknown option -> exit 70. Compared
  identical to stock on 40/40 statement+reduction files and 59/60 mixed (1 pre-existing docstring-warning position).
- `no_retention` (LtS's rule: keep only hash + verdict + log, never the file): no command store, bundles carry
  hashes only, audit off, core dumps off, serve empties store dirs at start. A leak was found Dec 12: solo-lane runs
  wrote `store/crash/<hash>.lean` regardless (73 files on lts-check-1); fixed, plus `"result_cache": false` and
  `serve --require-read-only-config`. Residual: code running as the server user can still write some store state;
  the full fix is checks under a separate uid (not done).

## Sources
Memory `leanfast-rc9i-gate.md`, `leanfast-rc9o-rc9p.md`, `leanfast-rc9r-rc9s.md`, `leanfast-rc9t-rc9u.md`,
`leanfast-dec6-releases.md`, `leanfast-switch-route.md`, `leanfast-swarm-adoption.md`, `leanfast-lake-serve.md`,
`leanfast-opts-noretain.md`; threads "Measure leanfast speedup vs stock", "Serve lake build compiles through leanfast",
"Upstream per-request options and no-retention mode".
