# Round 6 findings, PR 2 (dedupe-2-onmain-purge, head 9e45b8b7d)

Antigravity: VERDICT LGTM (non-blocking notes below). Codex: one blocker.

## CODEX
1. P2 The hint timeout misses helpers whose parent exits early (tools/oma.sh ~546). Polling and cleanup both depend on the hint subshell's PID still being alive. If the confirmation fetch exits or is killed while a helper keeps running, the subshell exits, the cleanup branch is skipped, and the helper lives on indefinitely. A helper that keeps stdout open also stops `OUT="$(tools/oma.sh send)"` from finishing, whatever OMA_HINT_SECONDS says. Fix: clean up the hint process group on every way out, including the leader exiting early: TERM, bounded grace, then KILL whatever is left of the group; keep the signal cleanup. Extend the regression fixture so the fake git parent exits right after starting a TERM-ignoring helper that keeps stdout open; assert bounded completion, no helper survives, no POST repeats.

## ANTIGRAVITY (non-blocking)
1. tools/oma.sh ~545: `kill -KILL` in the hint_step trap returns 1 when -$pid already exited; add `|| true`.
2. tools/oma.sh ~507: a SIGKILL'd site_hints leaves $STATE/hint.XXXXXX temp files; clean stale ones at the start of the next run.
3. tools/site_batch.sh ~649-652: when pg_len times out on the last candidate, whole=1 stays set and the cursors move past that proof; do not advance past an unjudged proof.
4. The hint step's stdout must not be inherited by helpers (redirect it, so a lingering helper cannot hold the caller's pipe open).
