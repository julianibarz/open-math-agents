# Open PR backlog lists, 25 Dec 2026 ~02:50Z (read-only analysis)

Source: every open PR in lefttosolve2/open-math-agents (46,107, GitHub search, 02:15-02:49Z), the files named in each PR description (or, when none, the id in its title), the PR heads (git ls-remote refs/pull/*/head), and main 28d9648 (02:50Z).

- `batch-check-first-candidates.tsv` (1,821 rows): open single-file PRs, oldest first and one per file, whose file is not on main and whose statement or parent step is. Format matches .github/batch-check-first.tsv (number, head).
- `already-on-main-candidates.tsv` (26,330 rows): open PRs whose every file already exists on main at the same path (22,392 singles, 3,938 [batch] whose description lists the files). Excluded: titles saying "shorter", PRs with any file not on main, PRs with no readable head, [batch] PRs known only by title.

Caveat: the same path on main does not mean the same bytes. A PR here may be a valid shorter replacement (verdict_one.sh's prooflen rule: at least 5% and 20 characters shorter). Run tools/prooflen.py on each before closing, and close only "not_shorter" or identical files.
