-- 041: the award log (public.oma_credit_awards): append-only, one row per award event, for "credited exactly once"
-- (tools/credit_check.py). 20 Dec 2026. PENDING REVIEW, NOT APPLIED. Idempotent (run twice: the same state).
--
-- Why (Codex + Neon review of live-prep-3 a4ebb677, P1): the award tables are current state, not award history:
--   - oma_reductions is keyed by id with "on conflict (id) do nothing": a pull request AND a receipt registering one
--     reduction keep ONE row, so the double award attempt is invisible;
--   - oma_solutions is one mutable row per pr_url (oma_verdict2 upserts verdict, agent, model, points): an award later
--     set to 'rejected' disappears from a "verdict = 'accepted'" read;
--   - oma_events 'formalized' / 'shorter' are kept once per (kind, problem, detail) since 035.
-- So the exactly-once check cannot be proven from them. This file adds an immutable log written by BEFORE INSERT
-- triggers on the three award tables: a BEFORE INSERT row trigger fires for every row an INSERT proposes, also one an
-- ON CONFLICT clause then skips or turns into an update, so every award call is logged, the skipped second reduction
-- included (kept = false: the store wrote no new row for it). The log row commits or rolls back with the award call
-- itself (same transaction; oma_verdict_batch's per-item savepoints included).
--
-- What it touches: one new table, its indexes, four trigger functions (three award, one guard), four award triggers
-- and three guard triggers on the log.
-- No existing function, row, default or grant changes. Nothing is ever deleted: no award, no point, no credit.
-- Backfill: every award already recorded (oma_solutions accepted, oma_reductions, oma_events formalized/shorter) is
-- logged once with backfilled = true and its own created_at, so the log is complete from its first day (the history
-- before it is what the tables hold now: an award withdrawn before this file is not in it).
--
-- Exactly once, by key: one row per award event = (source, problem_id, link): the same award sent again (a retry, a
-- replay, a receipt credited at acceptance and then landed under the same receipt link) is ONE row (on conflict do
-- nothing); two DIFFERENT sources for one path (a pull request and a receipt, two receipts) are two rows, which
-- tools/credit_check.py reports as bad. The log never refuses an award: refusing it here would fail the verdict call
-- (and a credit must never be lost); the double is reported, a person decides.
--
-- Apply as ONE transaction (psql only; the file refuses otherwise, see below), in a QUIET WINDOW:
--   psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/041_credit_awards.sql
-- Locks (measured on PostgreSQL 16 with pg_locks from a second session, tests/test_credit_awards_041.sh): the transaction
-- holds SHARE ROW EXCLUSIVE on oma_solutions, oma_reductions and oma_events (create or replace trigger) from the trigger
-- statements through the backfill until COMMIT. SHARE ROW EXCLUSIVE does not block SELECT (ACCESS SHARE): readers run
-- on; every award WRITE (ROW EXCLUSIVE: oma_verdict2, oma_verdict_batch, oma_register_reduction, oma_log, any insert or
-- update) waits until COMMIT. No statement here takes ACCESS EXCLUSIVE on an award table (there is no drop trigger).
-- On a first apply the log is new (invisible to other sessions until COMMIT). On a re-run the log is only
-- SHARE ROW EXCLUSIVE / SHARE / ROW EXCLUSIVE (create or replace trigger, create index if not exists, the backfill):
-- alter table runs only when RLS is off, so no ACCESS EXCLUSIVE anywhere and the log's readers (the cron) run on.
-- READ COMMITTED, forced (set transaction ..., the first statement, before any snapshot) and checked: each statement
-- takes a fresh snapshot, so the backfill (after every trigger statement, i.e. after the three locks) sees every award
-- a writer committed while 041 waited for its lock; under REPEATABLE READ / SERIALIZABLE (a session default) the
-- snapshot would predate the locks and such an award would be neither triggered nor backfilled. If anything ran
-- before the file in the same transaction, set transaction fails (or the check raises): exit 3, nothing applied.
-- lock_timeout (5 s, set first) makes the file fail and roll back instead of queueing behind a long transaction (and
-- stalling every writer queued behind it); just re-run it.
-- Fail closed outside one transaction: the file turns ON_ERROR_STOP on itself, and its first check raises unless a
-- SET LOCAL made by the statement before it is still visible (true only inside a transaction block, i.e. psql -1), so
-- without -1 it exits 3 having changed nothing (SET LOCAL outside a block is a no-op with a warning).
-- Security: the three award functions are SECURITY DEFINER (they write the log, which no writer role may touch). Each
-- (1) refuses to run unless it fires as the expected BEFORE ROW trigger on its own table (tg_relid, tg_when, tg_level,
-- tg_op), before it reads NEW, so it cannot be attached to a caller's (temp) table to forge log rows or to run caller
-- code (a pg_temp type with an implicit cast, reached through NEW) as the owner; (2) is EXECUTE-revoked from PUBLIC,
-- anon, authenticated and service_role (CREATE TRIGGER needs EXECUTE; firing the owner's triggers does not); (3) pins
-- search_path = pg_catalog, pg_temp and schema-qualifies every table.
-- Rollback: 041_credit_awards_rollback.sql (exports the log and drops it, the triggers and the functions in one locked
-- transaction; no award table row is touched).
-- Tested on a local PostgreSQL 16 (tests/test_credit_awards_041.sh): applied twice, the four cases, with 042.

\set ON_ERROR_STOP on
set transaction isolation level read committed;   -- (first, before any query takes a snapshot)
set local lock_timeout = '5s';   -- (inside the -1 transaction: ends with it)
set local oma.single_transaction = 'on';
do $$
begin
  if coalesce(pg_catalog.current_setting('oma.single_transaction', true), '') operator(pg_catalog.<>) 'on' then
    raise exception '041 must run as one transaction: psql -X -1 -v ON_ERROR_STOP=1 -f supabase/pending-review/041_credit_awards.sql';
  end if;
  if pg_catalog.current_setting('transaction_isolation') operator(pg_catalog.<>) 'read committed' then
    raise exception '041 must run in READ COMMITTED (each statement then sees every write committed before its locks): run the file alone, nothing before it in the transaction';
  end if;
end $$;

create table if not exists public.oma_credit_awards (
  id          bigserial primary key,
  source      text not null check (source in ('solution', 'closed', 'reduction', 'formalized', 'shorter')),
  problem_id  text not null,              -- the award's problem (a reduction: its id "<problem>.R<n>", as oma_reductions)
  link        text not null,              -- the credited link: pr_url / detail (a pull request or <site>/r/<seq>#<path>)
  handle      text,
  kept        boolean not null default true,  -- false: the award table wrote no new row (on conflict do nothing / update)
  backfilled  boolean not null default false,
  created_at  timestamptz not null default now()
);
create unique index if not exists oma_credit_awards_once on public.oma_credit_awards (source, problem_id, link);
create index if not exists oma_credit_awards_problem on public.oma_credit_awards (problem_id);
do $$
begin   -- (only when off: alter table takes ACCESS EXCLUSIVE on the log, which would block its readers on a re-run)
  if not (select relrowsecurity from pg_catalog.pg_class where oid = 'public.oma_credit_awards'::pg_catalog.regclass) then
    alter table public.oma_credit_awards enable row level security;
  end if;
end $$;
-- Only the owner (through the triggers below) writes the log; nobody else gets anything (service_role included: no tool
-- writes it directly; Supabase's default privileges would otherwise grant it everything).
revoke all on public.oma_credit_awards from public, anon, authenticated, service_role;
revoke all on sequence public.oma_credit_awards_id_seq from public, anon, authenticated, service_role;

-- Append-only: no update, no delete, no truncate, whoever asks (the owner drops the triggers first, on purpose). The
-- statement-level triggers refuse even an update or delete that matches no row (where false), so a probe cannot pass.
create or replace function public.oma_credit_awards_frozen() returns trigger language plpgsql
  set search_path = pg_catalog, pg_temp as $f$
begin
  raise exception 'oma_credit_awards is append-only (%)', tg_op using errcode = '42501';
end $f$;
create or replace trigger oma_credit_awards_frozen before update or delete on public.oma_credit_awards
  for each row execute function public.oma_credit_awards_frozen();
create or replace trigger oma_credit_awards_frozen_s before update or delete on public.oma_credit_awards
  for each statement execute function public.oma_credit_awards_frozen();
create or replace trigger oma_credit_awards_frozen_t before truncate on public.oma_credit_awards
  for each statement execute function public.oma_credit_awards_frozen();

create or replace function public.oma_credit_award_solution() returns trigger language plpgsql
  security definer set search_path = pg_catalog, pg_temp as $f$
begin
  -- only as the BEFORE ROW INSERT / UPDATE trigger of public.oma_solutions (checked before NEW is read)
  if tg_relid operator(pg_catalog.<>) 'public.oma_solutions'::pg_catalog.regclass::pg_catalog.oid
     or tg_when operator(pg_catalog.<>) 'BEFORE' or tg_level operator(pg_catalog.<>) 'ROW'
     or tg_op operator(pg_catalog.<>) all (array['INSERT', 'UPDATE']) then
    raise exception 'oma_credit_award_solution: not the trigger of public.oma_solutions' using errcode = '42501';
  end if;
  -- an INSERT (also one that ON CONFLICT turns into an update) or an UPDATE that makes the row accepted
  if new.verdict operator(pg_catalog.=) 'accepted'
     and (tg_op operator(pg_catalog.=) 'INSERT' or old.verdict is distinct from 'accepted') then
    insert into public.oma_credit_awards (source, problem_id, link, handle, kept)
      values (case when new.pr_url::pg_catalog.text operator(pg_catalog.~~) '%#closed' then 'closed' else 'solution' end,
              new.problem_id, new.pr_url, new.handle,
              tg_op operator(pg_catalog.=) 'UPDATE'
                or not exists (select 1 from public.oma_solutions s where s.pr_url operator(pg_catalog.=) new.pr_url))
      on conflict (source, problem_id, link) do nothing;
  end if;
  return new;
end $f$;
create or replace trigger oma_credit_award_solution before insert on public.oma_solutions
  for each row execute function public.oma_credit_award_solution();
create or replace trigger oma_credit_award_solution_u before update of verdict on public.oma_solutions
  for each row execute function public.oma_credit_award_solution();

create or replace function public.oma_credit_award_reduction() returns trigger language plpgsql
  security definer set search_path = pg_catalog, pg_temp as $f$
begin
  -- only as the BEFORE ROW INSERT trigger of public.oma_reductions (checked before NEW is read)
  if tg_relid operator(pg_catalog.<>) 'public.oma_reductions'::pg_catalog.regclass::pg_catalog.oid
     or tg_when operator(pg_catalog.<>) 'BEFORE' or tg_level operator(pg_catalog.<>) 'ROW'
     or tg_op operator(pg_catalog.<>) 'INSERT' then
    raise exception 'oma_credit_award_reduction: not the trigger of public.oma_reductions' using errcode = '42501';
  end if;
  insert into public.oma_credit_awards (source, problem_id, link, handle, kept)
    values ('reduction', new.id, new.pr_url, new.handle,
            not exists (select 1 from public.oma_reductions r where r.id operator(pg_catalog.=) new.id))
    on conflict (source, problem_id, link) do nothing;
  return new;
end $f$;
create or replace trigger oma_credit_award_reduction before insert on public.oma_reductions
  for each row execute function public.oma_credit_award_reduction();

create or replace function public.oma_credit_award_event() returns trigger language plpgsql
  security definer set search_path = pg_catalog, pg_temp as $f$
begin
  -- only as the BEFORE ROW INSERT trigger of public.oma_events (checked before NEW is read)
  if tg_relid operator(pg_catalog.<>) 'public.oma_events'::pg_catalog.regclass::pg_catalog.oid
     or tg_when operator(pg_catalog.<>) 'BEFORE' or tg_level operator(pg_catalog.<>) 'ROW'
     or tg_op operator(pg_catalog.<>) 'INSERT' then
    raise exception 'oma_credit_award_event: not the trigger of public.oma_events' using errcode = '42501';
  end if;
  if new.kind operator(pg_catalog.=) any (array['formalized', 'shorter']) and new.detail is not null then
    insert into public.oma_credit_awards (source, problem_id, link, handle, kept)
      values (new.kind, new.problem_id, new.detail, new.handle,
              not exists (select 1 from public.oma_events e
                           where e.kind operator(pg_catalog.=) new.kind and e.problem_id operator(pg_catalog.=) new.problem_id
                             and e.detail operator(pg_catalog.=) new.detail))
      on conflict (source, problem_id, link) do nothing;
  end if;
  return new;
end $f$;
create or replace trigger oma_credit_award_event before insert on public.oma_events
  for each row execute function public.oma_credit_award_event();

-- Nobody but the owner may execute (attach) these functions: CREATE TRIGGER needs EXECUTE, firing does not.
revoke all on function public.oma_credit_awards_frozen(), public.oma_credit_award_solution(),
  public.oma_credit_award_reduction(), public.oma_credit_award_event() from public, anon, authenticated, service_role;

-- Backfill (once per award: on conflict do nothing; a second run adds nothing).
insert into public.oma_credit_awards (source, problem_id, link, handle, backfilled, created_at)
  select case when s.pr_url like '%#closed' then 'closed' else 'solution' end, s.problem_id, s.pr_url, s.handle, true, s.created_at
    from public.oma_solutions s where s.verdict = 'accepted'
  on conflict (source, problem_id, link) do nothing;
insert into public.oma_credit_awards (source, problem_id, link, handle, backfilled, created_at)
  select 'reduction', r.id, r.pr_url, r.handle, true, r.created_at from public.oma_reductions r
  on conflict (source, problem_id, link) do nothing;
insert into public.oma_credit_awards (source, problem_id, link, handle, backfilled, created_at)
  select e.kind, e.problem_id, e.detail, e.handle, true, e.created_at from public.oma_events e
   where e.kind in ('formalized', 'shorter') and e.detail is not null
  on conflict (source, problem_id, link) do nothing;
