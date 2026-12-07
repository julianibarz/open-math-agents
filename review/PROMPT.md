Read-only review, round 8 (delta). Do not edit, push or post anything.

PR lefttosolve2/open-math-agents#224748, head julianibarz:queue-fair de38ed509. `delta.diff` = changes since round 7 (6a3e3b0d2); `change.diff` = whole PR vs c7d5d217d; `inputs/` full files. Read your own review7-<you>.md first.

Round-7 findings and fixes (tools/filing_order.py unless noted):
- Switch off/on kept ready (both): ready is only filing/ready; merger_loop.sh filing_refresh removes filing/ready AND filing/open.json when the switch is off; no was_ready from open.json.
- Warm-up let changed known PRs stop holding (AG R7-1): the "again" (LIFE-only) pass now runs before new reads, batches first then oldest; base/[batch]-change re-reads go before `want` in the same files pass. Test test_warm_up_rereads_known_ones_first.
- ready may never be reached (AG R7-3): budget["stopped"] set when read_details stops for time/budget/budget_low/transport error or a file read fails other than "head moved"; ready = filing/ready exists or unread == 0 or the refresh did not stop. NOT_FOUND (null alias) is not a stop.
- Warm-up unread published {} -> title-matched (Codex): now {"x":1} while not ready.
- Renames: landable(node, batch): singles count ADDED and MODIFIED proofs/ only (verdict_one.sh); batches also RENAMED/COPIED new paths; CHANGED never. Batch cap: entries + renames > BATCH_MAX -> None (holds nothing).
- Test stub returns rateLimit.cost (also on pages); tests for cost > 1, DELETED/CHANGED/RENAMED/COPIED, renames vs BATCH_MAX, switch off/on.

Confirm each round-7 finding is fixed, then check the delta for anything new. Findings with file:line, severity and a concrete fix. End with a single line: VERDICT: LGTM or VERDICT: CHANGES
