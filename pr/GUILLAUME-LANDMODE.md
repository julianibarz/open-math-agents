# Rented runners, land mode (r4 97f34a175 + main 3aef98a6e; fix r5 189e2a98c; switch r6 17183356a)

sb = tools/site_batch.sh, sbr = site_batch_remote.sh (r4 lines). A check "here" = check_one → batch_check.sh (sb:1290-1298, 1394-1409): Lean on PR/site files on the runner.

**1. r4 land mode still compiles here:**
- remote off: LEANFAST_* unset, SITE_SECOND_TRY=0 (sb:857-861); site without counts (sbr:813). Open
- gateway down: defer = nothing claimed (closed); FAULT=local claims here (sb:868-870)
- runner-fault cap (sbr:831-835, 227); lint:/parity: (sbr:618-620); env mismatch, lost, silent with FAULT=local (sbr:202, 222)
- unlandable accept (sbr:570-577) + dependents (sbr:155); bytes ≠ blob (sbr:352, 355)
- check-alone files (main sb:1390-1403)
- loop shards, pr, dry_run: [batch] PRs via batch_check.sh (batch_pr.sh:383)

The merger builds nothing. verdict_one.sh:338-346 runs main's lint.py on PR text: main's code on data. lint.py:600 eval()s digits/+/*: `**` is a DoS, so add a timeout.

**2. Fix (r5):** batch-pr.yml:77-98 sets SITE_NO_LOCAL_LEAN=1 unless runner.environment is github-hosted. It skips the pinned checkout and Lean caches, and fails pr/dry_run or a run without full land mode. In sb, a non-land run exits 9 with nothing claimed. Each file above goes back "needs hosted runner" (no try/fault/week) with needsLocal, and claims send noLocal, so the site skips it; a hosted lane must drain them. In batch_pr.sh, pr/--queue exit 9 and the loop checks no batch. check_one asserts. Tested, mutation-checked.

**3. Labels:** only batch-pr.yml:46, backlog.yml:35; schedule/push/dispatch, main checkout only. A label is no boundary (a fork PR's YAML can target it). Use a runner group limited to these workflows @refs/heads/main, or a job-started hook checking GITHUB_WORKFLOW_REF/EVENT_NAME, plus approval for outside PR workflows.

**4. Ephemeral:** `--ephemeral`, a fresh token per box, `config.sh remove` at teardown. batch-pr already rebuilds /mnt/oma and restores caches each job, so nothing is lost; under the switch no Lean is needed. A persistent box: wipe /mnt/oma.

**5. #209588:** land is off by default (WAVES 0, ACCEPT check). r6 is ready for review. Its head (site-ordered-dispatch) is not updated: push r6 there and set the land variables before the boxes go live.

**6. r6 (17183356a): `OMA_NO_LOCAL_CHECKS=1`, the runner's own switch** (its .env or service env; never a repo variable; no workflow sets or clears it, a test scans for that). Implies SITE_NO_LOCAL_LEAN=1; forces ACCEPT=land, FAULT=defer; no server (WAVES/LEANFAST_*/SECOND_TRY): exit 9, nothing claimed. Every route in 1 goes back with needsLocal, no try. run_phases' checks do not start (it returns; an exit would strand the claim). check.sh and batch_check.sh refuse to start (exit 9). Repo variable and runner.environment detection kept as extra triggers.
- runs-on: `vars.RENTED_RUNNER_LABEL` for site-lane runs and the merger only; unset = ubuntu-latest. Hosted loop shards drain needsLocal files.
- First step of both jobs, off hosted runners only: exit unless schedule/dispatch/push on refs/heads/main of lefttosolve2/open-math-agents. Not a boundary: keep 3.
- check.sh's blob changes (d77219bf…, sha256 2f294478…): add it to /srv/lts/parity_checksh before r6 merges, or every result is `parity: changed`.
