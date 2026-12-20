-- Rollback of 042_credit_check_role.sql. PENDING REVIEW, NOT APPLIED. Idempotent. Drops the policy, the grants and the
-- role oma_credit_check (the award log and its rows are untouched). Run it BEFORE 041's rollback (the policy lives on
-- the log); after it, the credit-check cron reads red ("credit store" unreadable) until OMA_CREDIT_PG_URL is removed or
-- pointed at another login. Fails if a session of oma_credit_check is connected or if the role owns anything.
-- Apply as one transaction: psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/042_credit_check_role_rollback.sql

do $$
begin
  if to_regclass('public.oma_credit_awards') is not null then
    drop policy if exists oma_credit_check_read on public.oma_credit_awards;
  end if;
  if exists (select 1 from pg_catalog.pg_roles where rolname = 'oma_credit_check') then
    if to_regclass('public.oma_credit_awards') is not null then
      revoke all on public.oma_credit_awards from oma_credit_check;
    end if;
    revoke all on schema public from oma_credit_check;
    execute format('revoke all on database %I from oma_credit_check', current_database());
    alter role oma_credit_check reset all;
    drop role oma_credit_check;
  end if;
end $$;
