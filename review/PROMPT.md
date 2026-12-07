Read-only review, round 3. Do not edit, push or post anything.

Repository: open-math-agents (Left to Solve). Change: fork julianibarz/open-math-agents branch `queue-fair`, head a1e79397b, base upstream main c7d5d217d. `change.diff` is the whole change; `delta.diff` is what changed since round 2 (4efd925bb); `inputs/` has the full changed files and the files they call. PR-BODY.md explains intent. Read your own round-2 review first (~/lefttosolve/scratch/queue-fair-review/review2-<you>.md).

Round-2 findings and what was done:
- heads.json keyed by SHA -> keyed "<pr>:<head>" (test_two_pull_requests_on_one_head).
- base/title/reopen/retarget cached forever -> listing now carries base and updated_at (merger listing query + pending_index.py records); base taken from the listing; LIFE fields re-read (no files) when updated_at moved; retitled [batch] after a many-file skip -> full re-read.
- batch_pr "now" / fresh -> filed_of takes HEAD_SHA (fails if not at it); no server time -> the merger's published first sighting for that head (view=earliest&pr=<n> -> mine {since, h}); else exit 4 (tried later); fresh = filed in every case. ALSO FOUND: batch_pr read the switch from $WS, which checks out no .github: now read from main's commit $START.
- Published feed: since output gives x (out: not main/[infra]/[site]), u (unread, for at most OMA_FILING_STALE_GO), h, r (rejected at head, overrides pending_states for st); view=earliest skips x, still title-matches u but also lists them in `unresolved` (batch_pr waits for other authors' unresolved filed before it); entries with a valid f are kept even when the title is not an id.
- Own head unread while listings succeed -> after OMA_FILING_STALE_GO from its first sighting, filed = first sighting ("late"), known holds still apply.
- Paging ignored deadline -> deadline carried into all_files and gh timeouts; partial GraphQL answers used (NOT_FOUND aliases skipped); TypeError caught; stop on rateLimit.remaining < 500 or $ROOT/budget_low.
- jq --argjson size -> st_filed.json via --slurpfile.
- orderhold release used asof (start-120) and parsed open.json -> filing/listed (listing end) read in bash.
- Files bloat -> only proofs|reductions|statements paths kept; non-[batch] with >1 file not paged, holds nothing.
- Tests: hold test no GNU sed -i; new unit and batch_pr cases (see PR-BODY).
- Not changed, answered: 120 h bound (deliberate liveness, as SITE_MISSING_HOLD_HOURS; tunable); site_batch.sh batch-vs-receipt by opening time and batch-vs-batch by number (pre-existing; errs to both waiting); MODE=replace not held (replacement of the solver's own merged file); pending_states.py historical rejection without receipts (now overridden by r when the filing order knows the PR).

Please confirm each of your round-2 findings is fixed or acceptably answered, then look for anything new (queue jumps, endless holds or stalls, correctness of the new route.ts/batch_pr.sh/filing_order.py code, cost, tests). Findings with file:line, severity (high/medium/low/nit) and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
