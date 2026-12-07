Read-only review, round 11 (delta). Do not edit, push or post anything.

PR lefttosolve2/open-math-agents#224748, head julianibarz:queue-fair 682c21e8a. `delta.diff` = changes since round 10 (e4697dfd0); `change.diff` = whole PR; `inputs/` full files. Read your own review10-<you>.md first.

Round-10 fixes (Antigravity), tools/filing_order.py gh_graphql partial branch:
- R10-1: an error that names no pull request (no path, or a path not ["repository", "<alias>", ...]) now raises RuntimeError, so read_details drops the batch, sets stopped and stops (as the comment says). New test test_an_error_naming_no_pull_request_keeps_nothing.
- R10-2: errors not a list, or an element not a dict, raise RuntimeError before any .get.
40 unit tests + tests/test_merger_filing_hold.sh pass.

Confirm the round-10 findings are fixed and check the delta. Findings with file:line, severity and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
