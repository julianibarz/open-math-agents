-- 042: oma_credit_check, the read-only login of the credit-check cron (.github/workflows/credit-check.yml,
-- tools/status_snapshot.py, docs/credit-check-cron.md) on the credit store. 20 Dec 2026. PENDING REVIEW, NOT APPLIED.
-- Needs 041 (public.oma_credit_awards); refuses without it. Idempotent (run twice: the same state).
--
-- What the cron reads on the credit store (OMA_CREDIT_PG_URL), and nothing else:
--   - public.oma_credit_awards (tools/credit_check.py awards_sql 'log', tools/status_snapshot.py AWARD_STATS_SQL);
--   - pg_catalog.pg_class, pg_roles, pg_policies and pg_has_role (AWARD_LOG_FULL_VIEW): readable by every login.
-- (The sender status reads merger_handoff.pr_ingest_ledger on the WRITER store, OMA_WRITER_PG_URL, with its own login:
-- nothing to grant here.)
--
-- So the role gets: CONNECT on this database, USAGE on schema public, SELECT on public.oma_credit_awards (no other
-- table, view, sequence or column grant), and one PERMISSIVE SELECT policy USING (true) for it alone, so that RLS
-- (on since 041) shows it every row; credit_check's AWARD_LOG_FULL_VIEW then reads true (a narrower or restrictive
-- policy would make the check red, award_log_incomplete, on purpose: a hidden row could hide a double award).
-- The role is NOSUPERUSER NOCREATEDB NOCREATEROLE NOINHERIT NOBYPASSRLS NOREPLICATION, a member of no role, with
-- default_transaction_read_only = on (the cron also runs every read in a READ ONLY transaction).
--
-- It is created NOLOGIN, with no password. After applying, the owner gives it a password INTERACTIVELY:
--   psql -X "<owner's connection>"  then   \password oma_credit_check
-- (psql asks twice and sends only the hash; never put the password in a file, a command line or shell history),
-- then   alter role oma_credit_check login;
-- and stores the connection URL as the repository secret OMA_CREDIT_PG_URL (see docs/credit-check-cron.md).
--
-- Apply as one transaction (after 041): psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/042_credit_check_role.sql
-- Rollback: 042_credit_check_role_rollback.sql (drops the policy, the grants and the role; the log is untouched).
-- Tested on a local PostgreSQL 16 (tests/test_credit_awards_041.sh).

do $$
begin
  if to_regclass('public.oma_credit_awards') is null then
    raise exception '042 needs 041 (public.oma_credit_awards) applied first';
  end if;
  if not exists (select 1 from pg_catalog.pg_roles where rolname = 'oma_credit_check') then
    create role oma_credit_check nologin nosuperuser nocreatedb nocreaterole noinherit nobypassrls noreplication;
  end if;
  -- (a second run, or a role made by hand: checked, never altered, so a non-superuser owner can run this file; LOGIN is
  -- the owner's to set, so either value passes)
  if exists (select 1 from pg_catalog.pg_roles where rolname = 'oma_credit_check'
              and (rolsuper or rolcreatedb or rolcreaterole or rolinherit or rolbypassrls or rolreplication)) then
    raise exception 'oma_credit_check exists with a privileged attribute: fix or drop it by hand, then re-run 042';
  end if;
  if exists (select 1 from pg_catalog.pg_auth_members m join pg_catalog.pg_roles r on r.oid = m.member
              where r.rolname = 'oma_credit_check') then
    raise exception 'oma_credit_check is a member of another role: revoke that by hand, then re-run 042';
  end if;
  execute format('grant connect on database %I to oma_credit_check', current_database());
end $$;
alter role oma_credit_check set default_transaction_read_only = on;

grant usage on schema public to oma_credit_check;
grant select on public.oma_credit_awards to oma_credit_check;

do $$
begin
  if not exists (select 1 from pg_catalog.pg_policies
                  where schemaname = 'public' and tablename = 'oma_credit_awards' and policyname = 'oma_credit_check_read') then
    create policy oma_credit_check_read on public.oma_credit_awards as permissive for select to oma_credit_check using (true);
  end if;
end $$;
