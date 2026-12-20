-- Rollback of 041_credit_awards.sql. PENDING REVIEW, NOT APPLIED. Idempotent. Drops the award log's triggers and
-- functions, then the log itself (it holds no award: the awards stay in oma_solutions, oma_reductions, oma_events,
-- untouched).
--
-- !!! EXPORT THE LOG FIRST. Dropping it destroys the award history (which award events happened, the skipped doubles
-- !!! included); the award tables cannot rebuild it. Export, check the file, then run the rollback:
-- !!!   psql -X -c "\copy public.oma_credit_awards to 'awards_log.csv' csv header"
-- !!!   psql -X -1 -v ON_ERROR_STOP=1 -v confirm_exported=1 -f supabase/pending-review/041_credit_awards_rollback.sql
-- Without -v confirm_exported=1 this file refuses (it exits with an error and drops nothing).
-- (psql only: the guard is psql's \if; any other client fails on these lines and drops nothing either)
\set export_confirmed false
\if :{?confirm_exported}
\if :confirm_exported
\set export_confirmed true
\endif
\endif
\if :export_confirmed
\else
\echo '041 rollback refused: export public.oma_credit_awards first, then re-run with -v confirm_exported=1 (see the header)'
\set ON_ERROR_STOP on
select 1/0 as refused_export_the_award_log_first;
\quit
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
