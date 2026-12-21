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
-- Apply as ONE transaction (after 041; psql only, it refuses otherwise, exit 3, nothing changed):
--   psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/042_credit_check_role.sql
-- lock_timeout 5 s (set first): create policy (the last statement, after the audit below) takes a lock on the log that
-- blocks its readers (the credit-check cron) until COMMIT; the file fails and rolls back rather than queue behind a
-- long reader. Just re-run it. READ COMMITTED is forced and checked as in 041.
-- A role made earlier (by hand, or by a first run) is accepted only if it holds nothing but what this file grants: the
-- file raises (and changes nothing) if oma_credit_check has a privileged attribute, is a member of any role, owns any
-- object or has a default privilege (in any database of the cluster), holds a grant on anything else (any database,
-- schema, table, column, sequence, function, type, large object...), a privilege beyond CONNECT / USAGE / SELECT on its
-- three objects, CREATE on this database or on any schema, a table privilege beyond SELECT on the log in any schema
-- it has USAGE on (also through PUBLIC; a schema without USAGE, e.g. Supabase's extensions with its PUBLIC-readable
-- pg_stat_statements, is unreachable), any privilege on a sequence in ANY schema (also through PUBLIC: setval and
-- nextval take an OID and skip the schema USAGE check), EXECUTE on a non-system function other than through PUBLIC,
-- EXECUTE (also through PUBLIC) on any SECURITY DEFINER function in a schema it can use except the allow-listed
-- oma_api (secret-gated) and oma_profile (read-only), any large-object grant to it or PUBLIC (or lo_compat_privileges
-- on), USAGE on a foreign-data wrapper or server, or a default privilege on tables or sequences to it or PUBLIC.
-- Not handled: a role pre-created by another admin (e.g. supabase_admin) on which the owner lacks ADMIN: the
-- alter role below then fails (nothing applied); drop it or have that admin run this file.
-- Rollback: 042_credit_check_role_rollback.sql (drops the policy, the grants and the role; the log is untouched).
-- Tested on a local PostgreSQL 16 (tests/test_credit_awards_041.sh).

\set ON_ERROR_STOP on
set transaction isolation level read committed;   -- (first, before any query takes a snapshot)
set local lock_timeout = '5s';   -- (inside the -1 transaction: ends with it)
set local oma.single_transaction = 'on';
do $$
begin
  if coalesce(pg_catalog.current_setting('oma.single_transaction', true), '') operator(pg_catalog.<>) 'on' then
    raise exception '042 must run as one transaction: psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/042_credit_check_role.sql';
  end if;
  if pg_catalog.current_setting('transaction_isolation') operator(pg_catalog.<>) 'read committed' then
    raise exception '042 must run in READ COMMITTED (each statement then sees every write committed before its locks): run the file alone, nothing before it in the transaction';
  end if;
end $$;

do $$
begin
  if pg_catalog.to_regclass('public.oma_credit_awards') is null then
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
  execute pg_catalog.format('grant connect on database %I to oma_credit_check', pg_catalog.current_database());
end $$;
alter role oma_credit_check set default_transaction_read_only = on;

grant usage on schema public to oma_credit_check;
grant select on public.oma_credit_awards to oma_credit_check;

-- The role holds nothing but the above (a role that existed before this file included); else raise, roll back all.
-- (Run before the policy, so a refusal never waits for the log's ACCESS EXCLUSIVE lock.)
do $$
declare
  v_r    oid := (select oid from pg_catalog.pg_roles where rolname = 'oma_credit_check');
  v_db   oid := (select oid from pg_catalog.pg_database where datname = pg_catalog.current_database());
  v_log  oid := 'public.oma_credit_awards'::pg_catalog.regclass;
  v_pub  oid := 'public'::pg_catalog.regnamespace;
  v_pol  oid := (select oid from pg_catalog.pg_policy where polrelid = 'public.oma_credit_awards'::pg_catalog.regclass
                   and polname = 'oma_credit_check_read');
  bad    text;
begin
  -- every catalog reference to the role, cluster-wide: ownership ('o'), grants ('a'), policies ('r'), initial ACLs
  select pg_catalog.string_agg(pg_catalog.format('%s %s/%s/%s db %s', d.deptype, d.classid::pg_catalog.regclass,
                                 d.objid, d.objsubid, d.dbid), '; ')
    into bad
    from pg_catalog.pg_shdepend d
   where d.refclassid = 'pg_catalog.pg_authid'::pg_catalog.regclass and d.refobjid = v_r
     and not ((d.deptype = 'a' and d.classid = 'pg_catalog.pg_database'::pg_catalog.regclass and d.objid = v_db
               and d.objsubid = 0)
           or (d.deptype = 'a' and d.dbid = v_db and d.classid = 'pg_catalog.pg_namespace'::pg_catalog.regclass
               and d.objid = v_pub and d.objsubid = 0)
           or (d.deptype = 'a' and d.dbid = v_db and d.classid = 'pg_catalog.pg_class'::pg_catalog.regclass
               and d.objid = v_log and d.objsubid = 0)
           or (d.deptype = 'r' and d.dbid = v_db and d.classid = 'pg_catalog.pg_policy'::pg_catalog.regclass
               and d.objid is not distinct from v_pol));   -- (v_pol is NULL on a first apply: then false, not NULL)
  if bad is not null then
    raise exception 'oma_credit_check owns or is granted something beyond 042 (pg_shdepend: %): revoke it by hand, then re-run 042', bad;
  end if;
  -- the privileges on its three objects: exactly CONNECT (+ TEMPORARY), USAGE, SELECT
  select pg_catalog.string_agg(x.what, ', ') into bad from (
      select 'database ' || a.privilege_type as what
        from pg_catalog.pg_database db, pg_catalog.aclexplode(db.datacl) a
       where db.oid = v_db and a.grantee = v_r and a.privilege_type not in ('CONNECT', 'TEMPORARY')
      union all
      select 'schema public ' || a.privilege_type from pg_catalog.pg_namespace n, pg_catalog.aclexplode(n.nspacl) a
       where n.oid = v_pub and a.grantee = v_r and a.privilege_type operator(pg_catalog.<>) 'USAGE'
      union all
      select 'log ' || a.privilege_type from pg_catalog.pg_class c, pg_catalog.aclexplode(c.relacl) a
       where c.oid = v_log and a.grantee = v_r and a.privilege_type operator(pg_catalog.<>) 'SELECT'
      union all
      select 'grant option on ' || a.privilege_type from pg_catalog.pg_class c, pg_catalog.aclexplode(c.relacl) a
       where c.oid = v_log and a.grantee = v_r and a.is_grantable) x;
  if bad is not null then
    raise exception 'oma_credit_check has % beyond 042: revoke it by hand, then re-run 042', bad;
  end if;
  -- effective privileges (also through PUBLIC): no CREATE on the database or on any schema; on tables and views only
  -- SELECT on the log (in schemas it can use); none on any sequence (any schema); EXECUTE only on what PUBLIC may
  if pg_catalog.has_database_privilege(v_r, v_db, 'CREATE') then
    raise exception 'oma_credit_check can CREATE in this database: revoke it (from PUBLIC too), then re-run 042';
  end if;
  select pg_catalog.string_agg(n.nspname::text, ', ') into bad from pg_catalog.pg_namespace n
   where pg_catalog.has_schema_privilege(v_r, n.oid, 'CREATE');
  if bad is not null then
    raise exception 'oma_credit_check can CREATE in schema(s) %: revoke it (from PUBLIC too), then re-run 042', bad;
  end if;
  select pg_catalog.string_agg(c.oid::pg_catalog.regclass::text, ', ') into bad
    from pg_catalog.pg_class c join pg_catalog.pg_namespace n on n.oid = c.relnamespace
   where n.nspname not in ('pg_catalog', 'information_schema') and n.nspname not like 'pg\_toast%'
     and (c.relkind = 'S'   -- (setval/nextval/currval take an OID: no schema USAGE needed, so every sequence)
          or pg_catalog.has_schema_privilege(v_r, n.oid, 'USAGE'))   -- (a table: unreachable otherwise; direct: pg_shdepend)
     and c.relkind in ('r', 'p', 'v', 'm', 'f', 'S')
     and case when c.relkind = 'S' then pg_catalog.has_sequence_privilege(v_r, c.oid, 'USAGE,SELECT,UPDATE')
              when c.oid = v_log then pg_catalog.has_table_privilege(v_r, c.oid, 'INSERT,UPDATE,DELETE,TRUNCATE,REFERENCES,TRIGGER')
                or pg_catalog.has_any_column_privilege(v_r, c.oid, 'INSERT,UPDATE,REFERENCES')
              else pg_catalog.has_table_privilege(v_r, c.oid, 'SELECT,INSERT,UPDATE,DELETE,TRUNCATE,REFERENCES,TRIGGER')
                or pg_catalog.has_any_column_privilege(v_r, c.oid, 'SELECT,INSERT,UPDATE,REFERENCES') end;
  if bad is not null then
    raise exception 'oma_credit_check has a table or sequence privilege beyond SELECT on the log (%): revoke it, then re-run 042', bad;
  end if;
  select pg_catalog.string_agg(p.oid::pg_catalog.regprocedure::text, ', ') into bad
    from pg_catalog.pg_proc p join pg_catalog.pg_namespace n on n.oid = p.pronamespace
   where n.nspname not in ('pg_catalog', 'information_schema')
     and pg_catalog.has_function_privilege(v_r, p.oid, 'EXECUTE') and not pg_catalog.has_function_privilege('public', p.oid, 'EXECUTE');
  if bad is not null then
    raise exception 'oma_credit_check can execute % (not through PUBLIC): revoke it, then re-run 042', bad;
  end if;
  -- SECURITY DEFINER functions it can reach (in a schema it has USAGE on), PUBLIC's included: a definer function runs
  -- as its owner, so the read-only login (which may BEGIN READ WRITE) could write through it. Only these are allowed:
  --   public.oma_api(text,text,json): the Worker's RPC; refuses ('forbidden') unless p_secret equals the api_secret in
  --     oma_private.config, so without that secret it does nothing, and anon has the same EXECUTE (PUBLIC) anyway;
  --   public.oma_profile(text): language sql, one SELECT (json of a handle's solutions, leases, events): read-only.
  select pg_catalog.string_agg(p.oid::pg_catalog.regprocedure::text, ', ') into bad
    from pg_catalog.pg_proc p
   where p.prosecdef and pg_catalog.has_schema_privilege(v_r, p.pronamespace, 'USAGE')
     and pg_catalog.has_function_privilege(v_r, p.oid, 'EXECUTE')
     and p.oid operator(pg_catalog.<>) all (array[
           coalesce(pg_catalog.to_regprocedure('public.oma_api(text,text,json)')::pg_catalog.oid, 0),
           coalesce(pg_catalog.to_regprocedure('public.oma_profile(text)')::pg_catalog.oid, 0)]);
  if bad is not null then
    raise exception 'oma_credit_check can execute SECURITY DEFINER function(s) % (also through PUBLIC): revoke EXECUTE (from PUBLIC too), then re-run 042', bad;
  end if;
  -- large objects, foreign-data wrappers and servers (also through PUBLIC), default privileges to PUBLIC or it on
  -- tables in a schema it can use, or on sequences in any schema (every future one would be readable or writable by it)
  select pg_catalog.string_agg(x.what, ', ') into bad from (
      select 'large object ' || m.oid::text as what from pg_catalog.pg_largeobject_metadata m, pg_catalog.aclexplode(m.lomacl) a
       where a.grantee operator(pg_catalog.=) any (array[0, v_r]::pg_catalog.oid[])
      union all
      select 'lo_compat_privileges on' where pg_catalog.current_setting('lo_compat_privileges')::boolean
      union all
      select 'foreign-data wrapper ' || w.fdwname from pg_catalog.pg_foreign_data_wrapper w
       where pg_catalog.has_foreign_data_wrapper_privilege(v_r, w.oid, 'USAGE')
      union all
      select 'foreign server ' || s.srvname from pg_catalog.pg_foreign_server s
       where pg_catalog.has_server_privilege(v_r, s.oid, 'USAGE')
      union all
      select 'default privilege ' || d.defaclobjtype::text || ' ' || a.privilege_type || ' in '
               || coalesce(n.nspname::text, 'every schema') || ' (of ' || d.defaclrole::pg_catalog.regrole || ')'
        from pg_catalog.pg_default_acl d left join pg_catalog.pg_namespace n on n.oid operator(pg_catalog.=) d.defaclnamespace,
             pg_catalog.aclexplode(d.defaclacl) a
       where a.grantee operator(pg_catalog.=) any (array[0, v_r]::pg_catalog.oid[]) and d.defaclobjtype in ('r', 'S')
         and (d.defaclobjtype = 'S' or d.defaclnamespace operator(pg_catalog.=) 0
              or pg_catalog.has_schema_privilege(v_r, d.defaclnamespace, 'USAGE'))) x;
  if bad is not null then
    raise exception 'oma_credit_check can reach % (also through PUBLIC): revoke it, then re-run 042', bad;
  end if;
end $$;

-- The policy last: it takes ACCESS EXCLUSIVE on the log (its readers wait until COMMIT), so after the audit above.
do $$
begin
  if not exists (select 1 from pg_catalog.pg_policies
                  where schemaname = 'public' and tablename = 'oma_credit_awards' and policyname = 'oma_credit_check_read') then
    create policy oma_credit_check_read on public.oma_credit_awards as permissive for select to oma_credit_check using (true);
  end if;
end $$;
