# Credit for proofs the reduction cap left unpaid (issue 132736)

Off by default. Nothing happens until a maintainer runs the tool with `--apply` and
`OMA_CAP_CREDIT=1`, reviews the file it writes, and commits it with its import line.

## Why not the backfill path

The 3-per-target cap (`oma_register_reduction`, `supabase/migrations/004_pnp_parity.sql`)
refuses a 4th reduction of a target with `too_many_reductions`. The reduction is never
registered, so its steps never exist. The credit endpoint (`app/api/verdict`) needs a
registered step before it credits a proof (`unknown_step` otherwise), and a nested
reduction needs its parent step. `tools/credit_backfill.py` and `tools/credit.sh` go
through that endpoint, so they cannot credit these proofs unless the cap is changed.
The cap stays as it is.

## The path used: compensation records

`content/compensation/*.json` (`lib/ledgercore.ts compensationRecords`) is the existing
additive credit path for maintainer decisions. It needs no registration and is read by the
ledger and every profile. A record:

- is a credit of its own (`compensation:<step>`): never a first solve, never marks the step
  solved, never changes or lowers another credit;
- counts once per (account, step), whatever the files repeat (an earlier filer's record also once per pull request);
- is undone only by removing it.

This change lets a record of kind `cap-forgotten` name its own merged pull request
(`landed_pr = pr`, `landed_at` = its merge). Every other record still needs
`pr < landed_pr`.

## Running it

```
python3 tools/cap_credit.py LIST.tsv --sha256 HEX --credited solved.json          # dry run
OMA_CAP_CREDIT=1 python3 tools/cap_credit.py LIST.tsv --sha256 HEX --credited solved.json --id NAME --apply
```

`LIST.tsv` has the header `step account pr merged_at points mode dup` (tab-separated),
optionally followed by `filed_at published_pr`. These two are for proofs wrongly rejected
(another person's proof merged instead, as `published_pr`): such a line becomes an earlier
filer's record (`landed_pr = published_pr`, the shape of `earlier-filer-*.json`), dated at
`filed_at`. A line for a step already credited to another account is allowed (additive;
the other credit and the recorded first solve stay); the dry run lists those lines apart
with their extra points. The same (step, account) pair is still skipped.
`--sha256` must match the file, so the list applied is the list that was reviewed.
`--credited` (required with `--apply`) is a saved answer of the site's public solved list,
taken just before; a (step, account) credited there is skipped (an earlier filer's line also when its pull request is), and so is
a line without `published_pr` for a step credited there to anyone (that step is registered,
so it is not a proof the cap left unpaid, and it would be paid twice). A `dup` group is
held while the whole list has more than one line in it, skipped or malformed ones included. Compensation records already on main are always
checked.

Rules: one credit per (step, account). `pr` is the merged pull request or, for a site-lane
landing with no pull request, `receipt:<seq>`; several lines (different steps or accounts)
may share one pull request, as a batch landing carries many proofs. Each record's credit links
`<pull request>#<step>`, or `receipt:<seq>` as it is (unique per step and account); an earlier filer's line (`published_pr`)
still counts once per pull request. Skip anything already
credited (never a top-up); the owner's points (1..500) are used as given; `mode hold`
keeps a line back; a `dup` group is held unless it resolves to one line. The dry run
prints totals per account and every held or skipped line with its reason. `--apply`
writes `content/compensation/cap-forgotten-NAME.json` (never over an existing file) and
prints the two lines `lib/compensation.ts` needs.

## Escrow and a step registered later (Guillaume's review, 26 Dec)

- A cap-forgotten record is never held: its step has no tree on the site, and holding it
  once the step was registered with its tree open would take back points already paid.
  `mode hold` is refused for these lines (left out, listed as a skip).
- If the step is registered later and the site credits it to the same account through the
  normal path, the site counts only the larger of the two (`lib/ledgercore.ts capPaid`): the
  record pays `max(0, its points - what the normal credit pays now)`. While the normal
  credit is held the record pays in full; once released, the normal credit takes its place.
  This holds on the ledger, the profile (and its slices) and the weekly rankings (which use
  the solved list's points, as they do for every credit).
- The weekly rankings read the escrow table only for the records that can be held, so
  cap-forgotten records add no reads there (`lib/tablesmake.ts heldIn`).

## Decisions for the owner

1. Points: the list gives them; the tool does not compute them. Rate: a record pays 100% of
   the step's rule points (the problem's points at the reduction's merge divided by its number
   of hypotheses, at least 1), minus any normal credit already paid for the same step and
   account. The file states it in its header (`"rate": 1` and `"points"`), as
   `content/compensation/earlier-filer-2026-12-23.json` states its 75%.
2. A cap-forgotten record is dated `added_on`, the day the tool writes it (00:00 UTC), never
   before `FIRST_AUTHOR_FROM`, the same rule as a first author's record: it counts in this
   week's rankings and no past week's moves. Its merge time stays in `landed_at`. (An earlier
   filer's line is refused by `--apply`: it goes in its own earlier-filer file.)
