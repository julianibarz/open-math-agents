-- Rollback of 042_credit_check_role.sql. PENDING REVIEW, NOT APPLIED. Idempotent. Drops the policy, the grants and the
-- role oma_credit_check (the award log and its rows are untouched). Run it BEFORE 041's rollback (the policy lives on
-- the log); after it, the credit-check cron reads red ("credit store" unreadable) until OMA_CREDIT_PG_URL is removed or
-- pointed at another login. Fails if a session of oma_credit_check is connected or if the role owns anything.
-- Apply as ONE transaction (psql only; it refuses otherwise, exit 3, nothing changed):
--   psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/042_credit_check_role_rollback.sql
-- lock_timeout 5 s (set first): drop policy locks the log against its readers until COMMIT; the file fails and rolls
-- back rather than queue behind a long reader. Just re-run it.

\set ON_ERROR_STOP on
set transaction isolation level read committed;   -- (first, before any query takes a snapshot)
set local lock_timeout = '5s';   -- (inside the -1 transaction: ends with it)
set local oma.single_transaction = 'on';
do $$
begin
  if coalesce(pg_catalog.current_setting('oma.single_transaction', true), '') operator(pg_catalog.<>) 'on' then
    raise exception '042 rollback must run as one transaction: psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/042_credit_check_role_rollback.sql';
  end if;
  if pg_catalog.current_setting('transaction_isolation') operator(pg_catalog.<>) 'read committed' then
    raise exception '042 rollback must run in READ COMMITTED (each statement then sees every write committed before its locks): run the file alone, nothing before it in the transaction';
  end if;
end $$;

do $$
begin
  if pg_catalog.to_regclass('public.oma_credit_awards') is not null then
    drop policy if exists oma_credit_check_read on public.oma_credit_awards;
  end if;
  if exists (select 1 from pg_catalog.pg_roles where rolname = 'oma_credit_check') then
    if pg_catalog.to_regclass('public.oma_credit_awards') is not null then
      revoke all on public.oma_credit_awards from oma_credit_check;
    end if;
    revoke all on schema public from oma_credit_check;
    execute pg_catalog.format('revoke all on database %I from oma_credit_check', pg_catalog.current_database());
    alter role oma_credit_check reset all;
    drop role oma_credit_check;
  end if;
end $$;
