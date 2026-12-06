<!-- claude-projects-attribution: {"github_login":"julianibarz"} -->
_Requested by **Julian** · [project thread](https://claude.ai/code/project/chan_01PwcDDeu8Z3V2Jb5nBAWZDZ?thread=cmsg_01PwcDDeu8Z3V2Jb5nBAWZDZ4oYxG22Dh2KD4ynzoaR5j8)_

## Site: refuse files already on main at the door, and purge them from the queue after each main sync

**What and why.** 880 of the day's site rejections were "already on main" and 152 were "already proved" (the replacement was not shorter). Each one took a lane claim and pre-check time only to be rejected. With this PR, the door refuses them without a receipt. After each main sync, the queue rejects receipts that became dead, before any claim.

- **Door** (`lib/submitcore.ts` `onMainRefusals`, called from `receipt()`): two new reasons, `already_on_main` and `not_shorter`, listed in GET /api/submit `rejected`. Every attempt of `receipt()` reads ONE index snapshot (`freshMainSnapshot`: the commit, its generation and the submission's paths in one D1 batch). Nothing is carried across retries. An answer with an on-main refusal carries `mainCommit`, the commit it was decided on. The Worker variable `MAIN_INDEX_MAX_AGE_MS` can override the 30-minute window (`lib/submitenv.ts` `mainIndexMaxAgeMs`).
- **Queue purge** (`lib/submitstore.ts` `purgeDead`, `lib/mainpurge.ts` `purgeAfterSync`): runs from the `main_sync` action through `mainSyncAction`'s `after` callback, once the last chunk of a sync is in (`ok`, no `more`). It uses the same reason codes and the lane's rejection transition: state rejected, path claim released, no credit. The answer carries `purged`, and `site_batch.sh` logs it.
- **tools/oma.sh**: the two refusals go to their own list (`site.dropped`) in live and in shadow mode. They are not sent again and not sent by pull request. They are not recorded in `sent.tsv` and not counted as sent. Their kept copy is deleted and their lease released. A refusal is not believed if `mainCommit` is a strict ancestor of the main just fetched and that main lacks the file, or has a proof this one is shorter than (`tools/prooflen.py`). That file goes by pull request.
- `normLen` and `isShorter` come from `lib/mainindex.ts` (PR 1) and are passed in. No copy of the 5%/20-character rule remains.

**The rule** (batch_check.sh / site_batch.sh, same meaning):
- `already_on_main`: the path is on main with the same bytes, or the path is a statement or reduction (those are never replaced).
- `not_shorter`: a proof is on main at the path, and the new one is not at least 5% and 20 characters shorter by prooflen.py's length.
- A shorter proof is let through as a replacement.
- "On main" means a `main_files` row of the current load (`load_gen` = `main_sync.load_gen`). Rows kept from other loads are provenance only.

**Fail-open.** Nothing is refused or purged when there is no fresh index, the path is not in the index, the length of main's proof is unknown, or a read fails. At the door, the sender's own receipt or a landed identical receipt keeps its earlier answer.

The purge:
- Reads one snapshot first. It does nothing if there is no index, a sync is pending, the index is stale, or it is not at the sync's commit. Every UPDATE, and the cursor write, carries `MAIN_GEN_GUARD`. If the index moved, nothing is written.
- Touches only `queued` receipts. Any receipt a claim ever held (`sub_claim_files`) or whose lease ever lapsed (`sub_lapses`) is excluded in SQL, both in the read and in the UPDATE.
- Runs only while the site is live, the restore guard is open, and D1's last receipt is at its high-water mark.
- Is bounded:
  - at most 200 rejections and 2,000 candidates a sync (the sync's paths, their newest 16 receipts each, plus a cursor window);
  - proof bodies are read only when needed, in batches of at most 2 MB and 8 MB a call;
  - the cursor never moves back.
- A purge that fails is answered as `{error}`, and the sync is still recorded.

**Stack.** Base: PR 1 (`dedupe-1-main-index`). Independent of PR 3. `dedupe-all` (2 + 3) merges cleanly except `lib/submitenv.ts` imports. There, the store also takes `mainIndexMaxAgeMs()`, so the claim's rule and the door use the same window.

**Tests:**
- `tests/submit.test.mjs`: 88/88 pass (18 new: the door's refusals, one snapshot per attempt and `mainCommit`, the purge, its gate, budgets, cursor, generation guard, never-claimed/never-lapsed exclusion, and a `main_files` row of another load never taken for main)
- `tests/mainindex.test.mjs`: 12/12 pass (the route also checks `purged`: none for a chunk with `more`, null in shadow mode or below the receipt mark)
- `tests/test_main_sync.sh`: all pass
- `tests/test_batch_pr.sh`: all pass
- `tests/test_oma_batch.sh`: 96 pass, 0 fail (7 new: dropped in live and both shadow configurations, an all-dropped batch, the stale-refusal fallback by pull request)
- `tests/test_oma.sh`: 136 pass, 0 fail
- `tests/test_site_batch.sh`: only the 2 known "tree-less sweep" failures that the base commit also has

## Speed-up


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011eLtqeHKp8vfqpB691iPE6
