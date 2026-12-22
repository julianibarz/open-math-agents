-- Opt-in unknown-path recovery scheduling (requires 039 + 040).
-- A durable attempt timestamp rotates interrupted PRs without changing their observations or holds.
-- Only OMA_LEDGER_UNKNOWN_PATHS=1 reads/writes this table. No publication triggers, resets or wire changes.
-- Apply before enabling that switch; grant SELECT, INSERT, UPDATE to the ledger writer (see pr-ledger-put.md).
begin;
do $$
begin
    if to_regclass('merger_handoff.pr_ingest_ledger') is null then
        raise exception '041 needs migration 040';
    end if;
end $$;

create table if not exists merger_handoff.pr_ingest_unknown_retry (
    pr integer primary key references merger_handoff.pr_ingest_pr(pr) on delete cascade,
    attempted_at timestamptz not null
);
revoke all on merger_handoff.pr_ingest_unknown_retry from public;
commit;
