-- Rollback of 041_credit_awards.sql. PENDING REVIEW, NOT APPLIED. Idempotent. Exports the award log to a file, then
-- drops the log's triggers and functions and the log itself (it holds no award: the awards stay in oma_solutions,
-- oma_reductions, oma_events, untouched), all in ONE transaction that first locks out every writer, so no award event
-- can land after the export and be lost with the drop.
--
-- !!! Dropping the log destroys the award history (which award events happened, the skipped doubles included); the
-- !!! award tables cannot rebuild it. This file writes it to the CSV file you name (client side, like \copy) and drops
-- !!! the log only if the file holds every row. export_file must be a NEW file name (it refuses one that exists),
-- !!! made only of A-Z a-z 0-9 . _ / - and not starting with '-' (so no whitespace, no '|' that psql's \g would pipe to
-- !!! a command, no '(' it would read as \g options, no backslash or quote).
-- !!! Run it with psql:
-- !!!   psql -X -1 -v ON_ERROR_STOP=1 -v confirm_exported=1 -v export_file=awards_log_YYYYMMDD.csv \
-- !!!        -f supabase/pending-review/041_credit_awards_rollback.sql
-- !!! then keep the file (check: its line count is the row count printed, plus the header).
-- It refuses (exit 3, drops nothing) unless confirm_exported is exactly 1 and export_file is as above, and unless it
-- runs as one transaction (-1; checked like 041) in READ COMMITTED (forced and checked like 041: the COPY and the
-- count then take their snapshot after the locks, so an award committed while the lock waited is exported, not
-- dropped unseen). psql only: any other client fails on the backslash lines and drops nothing.
--
-- Order and locks (lock_timeout 5 s, set first: it fails and rolls back rather than queue):
--   1. ACCESS EXCLUSIVE on oma_solutions, oma_reductions, oma_events, then on the log, taken up front (the drops need
--      it anyway; no later lock upgrade, so no deadlock with a session that read an award table meanwhile, e.g.
--      oma_claim): every award write AND read waits from here until COMMIT (the export is short).
--   2. COPY of the whole log to export_file; the copied row count must equal count(*) (the log cannot change: locked).
--   3. drop trigger, drop function, drop table. COMMIT releases everything.
-- (A run after the log is gone skips the lock and the export and drops what is left: idempotent.)
-- Run 042_credit_check_role_rollback.sql first (the policy of oma_credit_check lives on the log).

\set ON_ERROR_STOP on
set transaction isolation level read committed;   -- (first, before any query takes a snapshot)
set local lock_timeout = '5s';   -- (inside the -1 transaction: ends with it)
set local oma.single_transaction = 'on';
do $$
begin
  if coalesce(pg_catalog.current_setting('oma.single_transaction', true), '') operator(pg_catalog.<>) 'on' then
    raise exception '041 rollback must run as one transaction: psql -X -1 -v ON_ERROR_STOP=1 -v confirm_exported=1 -v export_file=<new file> -f supabase/pending-review/041_credit_awards_rollback.sql';
  end if;
  if pg_catalog.current_setting('transaction_isolation') operator(pg_catalog.<>) 'read committed' then
    raise exception '041 rollback must run in READ COMMITTED (each statement then sees every write committed before its locks): run the file alone, nothing before it in the transaction';
  end if;
end $$;

\set rollback_confirmed false
\if :{?confirm_exported}
\if :{?export_file}
select :'export_file' operator(pg_catalog.~) '^[A-Za-z0-9._/][A-Za-z0-9._/-]*$' as export_file_ok \gset
\if :export_file_ok
\set export_file_exists `test -e :'export_file' && echo true || echo false`
select :'confirm_exported' operator(pg_catalog.=) '1' and not :export_file_exists as rollback_confirmed \gset
\endif
\endif
\endif
\if :rollback_confirmed
\else
\echo '041 rollback refused: run it with -v confirm_exported=1 -v export_file=<new file: only A-Za-z0-9._/- , no leading -, must not exist> (it exports the log there first; see the header)'
select 1/0 as refused_export_the_award_log_first;
\quit
\endif

select pg_catalog.to_regclass('public.oma_credit_awards') is not null as award_log_exists \gset
\if :award_log_exists
lock table public.oma_solutions, public.oma_reductions, public.oma_events in access exclusive mode;
lock table public.oma_credit_awards in access exclusive mode;
copy (select * from public.oma_credit_awards order by id) to stdout with (format csv, header) \g :export_file
select :ROW_COUNT::bigint operator(pg_catalog.=) (select pg_catalog.count(*) from public.oma_credit_awards) as award_log_exported,
       :ROW_COUNT::bigint as award_log_rows \gset
\if :award_log_exported
\echo '041 rollback: exported' :award_log_rows 'award log rows to' :export_file
\else
\echo '041 rollback refused: the export did not copy every row of the log; nothing dropped'
select 1/0 as refused_export_incomplete;
\quit
\endif
\endif

drop trigger if exists oma_credit_award_solution on public.oma_solutions;
drop trigger if exists oma_credit_award_solution_u on public.oma_solutions;
drop trigger if exists oma_credit_award_reduction on public.oma_reductions;
drop trigger if exists oma_credit_award_event on public.oma_events;
drop function if exists public.oma_credit_award_solution();
drop function if exists public.oma_credit_award_reduction();
drop function if exists public.oma_credit_award_event();
drop table if exists public.oma_credit_awards;
drop function if exists public.oma_credit_awards_frozen();
