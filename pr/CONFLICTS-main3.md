# site-ordered-dispatch-r11: conflicts with upstream main 4627329e0

- **Base:** upstream main **4627329e0cd5d14f9a7d0d7898222e798c1d23a5** (fetched 12:16Z Dec 7, `--filter=blob:none --depth=1`). Main has since moved to 2622f740c with no change under `.github/ app/api/ lib/ tests/ tools/` or the npm/ts config.
- **From:** `site-ordered-dispatch-r10` 9f097c6b8 = main fb73c46ba + 9 commits.
- **To:** `site-ordered-dispatch-r11` **4e87cb6c7** = 4627329e0 + **one squashed commit** (the 9 commits, so each conflict is resolved once). Rebase-only view: `pr/r10-r11.range-diff` (r10 squashed with its tree unchanged, against r11).
- 6 files conflicted, matching the maintainer's test merge: 8 content hunks in 4 files (test.yml, submitstore.ts, batch_pr.sh, site_batch.sh) and 2 add/add files (leanfast.py, test_leanfast_sign.py). Everything else merged cleanly. In each conflict, both sides' behaviour is kept.

## 1. lib/submitstore.ts `claim()` (3 hunks)

Main (#202397 fair share and later): rounds over a window of 200 sorted in per-handle turns, `na`/`authorCap` shares, a second fill pass (`extraFor`), a `taken` set, guard-only starved rows (`extra`), a penalized tier (`othersWait`), and `continue` (not `break`) for a submission that does not fit. Ours: the `noLocal` / `needsLocalOnly` filter, the `needsLocalOnly` per-author turns, and the `needsLocal` field.

- **1a. starvation guard / `order`.** Main: `sv` from `[...win, ...extra]` with the penalized rules, `order = [sv, ...win]`. Ours: base's `cand.results` version, plus `const turn = new Set<string>()`. **Choice:** main's lines verbatim, then our `turn` set (one per round, as before).
- **1b. the share test.** Main: `if (pass === 0 && na > 1 && mine > authorCap && !first) { if (fits(g)) capHeld = true; continue; }`, then `continue` when it does not fit. Ours: base's `authors.size > 1 && mine > cap`, then `if (opts.needsLocalOnly && authors.size > 1 && turn.has(h)) continue;`, then base's `break`. **Choice:** main's two lines, with ours between them, now `if (opts.needsLocalOnly && na > 1 && turn.has(h)) continue;`. **Why `na`:** main's count of the authors who can still take something in this claim. It replaces base's `authors`, which main's code still defines but with a different meaning (the window's takers only).
- **1c. after the take.** Main: `taken.add`, `extraFor`, the penalized-aware `refusedTaken`, and the starve slot reset. Ours: `turn.add(h)`. **Choice:** main's lines, with `turn.add(h);` added after `per.set(...)`.
- **Merged cleanly, checked:** our `noLocal(sub)` sits at the end of `subReady`. So it filters main's window query (the `HAVING`), both guard-only selects (they read `c`/`t`, which are built under that `HAVING`) and the acquiring `UPDATE`. A `noLocal` claim can therefore never be handed a marked submission through the starvation guard. `held()` still selects `needs_local`, and `toQueueFile` still returns `needsLocal: true`.

## 2. lib/submitstore.ts `report()` defer branch (1 hunk)

- **Main:** the inline deferral statements moved into a new `private deferStmts(r, claim, nowIso)`. It is also used for the 96 h backstop's fallback deferral (`asSent`).
- **Ours:** the inline statements plus the `sub_needs_local` mark (`r.needsLocal`) or clear (any other deferral).
- **Choice:** main's call (`const d = this.deferStmts(...)`). Our mark/clear statement moves into `deferStmts`, pushed onto `pre` before the release (still the last statement).
- **Why:** this way the backstop's fallback deferral marks or clears exactly as a plain deferral does. The index main uses, `out1[tally.length + fallback.length]`, still points at the release. If the backstop's rejection wins, the statement does nothing, because it applies only while the claim holds the file.

## 3. tools/leanfast.py (add/add)

Our file was taken (the maintainer's guidance). It keeps `_with_nonce`, the 401 retry, `call()`, `_content()` and the steps `capacity`, `submit`, `events`, `status`, `renew` and `cancel`. Main changed three things relative to our first commit 1cbce7c07:
- **`check()` payload.** Main: `{"oma_commit", **_file(path)}`, so id/path/content sit at the top level. Ours: `{"oma_commit", "file": _file(path)}`. **Main's taken.** The server's `post_check` deserialises `CheckIn { id, path, content, ... }` at the top level (lts-api `src/main.rs` `post_check`; `deploy/client.py` sends the same shape), so ours was wrong. The site lanes never call `check()`.
- **`events()`.** Main: `quote(batch_id)`. Ours: `quote(batch_id, safe='')`. Ours kept: stricter, and the same for the server's `b_…` ids.
- **Docstring / no `call()`.** Main's file is the leanfast-client original without our additions. Ours kept.

**Main's callers.** `tools/leanfast_shadow_live.py` calls only `lf.request(method, path, payload, timeout)`, 4 times. Ours keeps that signature, returns the parsed JSON, and raises `urllib.error.HTTPError` on HTTP errors (after one 401 retry). The shadow's own `?n=<nonce>` simply gets `&nonce=…` appended, and the whole target is signed. `tests/test_leanfast_shadow_live.py` passes against ours ("all ok").

## 4. tests/test_leanfast_sign.py (add/add)

- **Main:** adds the trailing-whitespace and `LEANFAST_KEY_MODE=raw` cases. **Ours:** adds the nonce cases. **Choice:** both. Our comment line about 8bcfcaf6 is dropped (main's case says the same).

## 5. tools/batch_pr.sh `check_one()` (1 hunk)

- **Main:** the `$3` "alone" argument, `mem=${CHECK_MEM:-}`, `[[ ${3:-} == alone ]] && mem=$(alone_mem)` (CHECK_MEM_ALONE).
- **Ours:** `(( ! NOLOCAL )) || die "#$PR: $nolocal_msg: stopped before a check" 9`.
- **Choice:** main's signature and locals, then our `die`, then main's `alone_mem`. Our stop runs before anything else in the function.

## 6. tools/site_batch.sh (2 hunks)

- **6a. `check_one()`.** The same as 5: main's "alone" signature and locals, then our `SITE_NO_LOCAL_LEAN` `die`, then `alone_mem`.
- **6b. the verdict loop.** Main: `(( second_try_ok )) && rejected "does not compile (exit N: killed)"` becomes `VERDICT=fault`. Ours: `CHECKED[$i]=1`. **Choice:** both, main's line first. The two are independent: ours only records that the file was checked here (`needs_lean`).

## 7. .github/workflows/test.yml (1 hunk)

- **Main:** the single `test` job is split into `merger`, `batch` and `site` (30 min each). Main's `merger` job runs `test_leanfast_sign.py` and `test_leanfast_shadow_live.py`.
- **Ours:** a `site-remote` job (50 min) after the old single job.
- **Choice:** main's three jobs unchanged, and `site-remote` as a fourth job, named `test (site claims on the remote checking server)` like main's. It now runs only `tests/test_site_batch_remote.sh`, because `test_leanfast_sign.py` already runs in `merger`. Timeout stays 50 min: about 35 min locally.
- Our edits to `test_batch_pr.sh`, `test_site_batch.sh` and `test_site_lane.sh` sit in main's `batch` job (30 min). Locally they take 306 + 521 + 16 s.

## Follow-on test edit (not a conflict)

`tests/submit.test.mjs`, the r10 turns test, the "ordinary claim" case: under main's fair share, an ordinary claim of 2 (alice 2 submissions, bob 1) takes one of each, because the window is in turns. Base took alice's two. The expectation is now main's order. The two `needsLocalOnly` cases are unchanged and pass.
