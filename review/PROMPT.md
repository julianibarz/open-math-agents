Read-only review, round 9 (delta). Do not edit, push or post anything.

PR lefttosolve2/open-math-agents#224748, head julianibarz:queue-fair 2aef05217. `delta.diff` = changes since round 8 (de38ed509); `change.diff` = whole PR; `inputs/` full files. Read your own review8-<you>.md first.

Round-8 fixes (tools/filing_order.py):
- Partial GraphQL errors (both): gh_graphql(partial=True) flags any error that is not type NOT_FOUND on path ["repository", "p<n>"]; read_details raises (stop) when repository is not a dict and sets budget["stopped"] on flagged errors while keeping the aliases that came back. Test test_a_server_error_in_a_partial_answer_does_not_end_the_warm_up.
- Warm-up publishing (reviewers disagreed; decision): unread PRs while warming up publish {} again, not x=1. Reason: {} is exactly main's behaviour today (view=earliest matches them by title), so warm-up is never worse than main for any lane: batches and receipts do not go ahead of unread singles, and no lane waits on "unresolved". x=1 (round 7) would have dropped those singles from view=earliest for hours. Non-main/[infra]/[site] are out via x, and odd titles fail ID_RE, as before.

Confirm the round-8 findings are fixed and check the delta. Findings with file:line, severity and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
