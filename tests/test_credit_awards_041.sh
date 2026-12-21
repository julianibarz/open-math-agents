#!/usr/bin/env bash
# supabase/pending-review/041_credit_awards.sql (the award log) and 042_credit_check_role.sql (the credit-check cron's
# read-only login) on a PostgreSQL 16 built from supabase/migrations 001, 004 and 035 (isolated database from the PG*
# environment, created and dropped here; the role oma_credit_check is a cluster role: refused if it exists already,
# dropped at the end). Adapted from tests/test_credit_awards_migration.sh (claude/live-reserve-r3 b7ec669).
# 041: applied twice (the same state, the backfill once); every award call is logged once per (source, problem, link),
# the second registration of a reduction that oma_reductions skips (on conflict (id) do nothing) included; an award
# later set to 'rejected' stays in the log; a '#closed' parent credit is source 'closed'; the log refuses update,
# delete and truncate (the owner too, also a no-row "where false"); its functions pin search_path and nobody but the
# owner can execute them; they refuse to run as the trigger of any other table (no forged log row, no caller code run
# as the owner through a pg_temp type); its lock modes are measured with pg_locks (readers run on, writers wait).
# 042: applied twice; oma_credit_check can SELECT the log (every row) and nothing else, cannot write it, and
# tools/credit_check.py's AWARD_LOG_FULL_VIEW is true for it; the cron's awards export read as it is complete; a role
# made beforehand with anything extra (a grant, an owned object, CREATE, a default privilege) is refused.
# Every file refuses to run outside one transaction (no -1) and forces READ COMMITTED (refused after a query under
# REPEATABLE READ; under a REPEATABLE READ default an award committed while 041 or its rollback waits for its lock is
# backfilled / exported); 042 also refuses what the role could reach through PUBLIC. Rollbacks: 041's refuses unless confirm_exported is
# exactly 1 and export_file is set; it exports the log itself under locks that stop every writer (a writer that holds
# a lock makes it time out and keep the log; a writer arriving during it waits and lands after); 042's then 041's
# (twice each) drop the role, the log and its triggers, and keep every award.
# Run: PGHOST=... PGPORT=... PGUSER=<superuser> bash tests/test_credit_awards_041.sh
#  With OMA_TEST_OWNER=<name>, the migrations, 041, 042 and the rollbacks run as a new NON-superuser role of that name
#  (LOGIN CREATEROLE, owner of the test database, Supabase-like default privileges to anon, authenticated and
#  service_role), as Supabase's postgres; the role is created here (refused if it exists) and dropped at the end.
set -euo pipefail
export PGOPTIONS="${PGOPTIONS:-} -c client_min_messages=warning"
repo=$(cd "$(dirname "$0")/.." && pwd)
db=credit_awards_test_$$
dir=$repo/supabase/pending-review
fail() { echo "FAIL: $* (line ${BASH_LINENO[0]})" >&2; exit 1; }
tmp=$(mktemp -d)
own=${OMA_TEST_OWNER:-}
su() { psql -XAtq -v ON_ERROR_STOP=1 "$@"; }   # (as PGUSER, the superuser)
[[ $(su -d postgres -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 0 ]] \
  || { echo "FAIL: the role oma_credit_check exists in this cluster (use a throwaway cluster)" >&2; exit 1; }
if [[ -n $own ]]; then
  [[ $(su -d postgres -c "select count(*) from pg_roles where rolname = '$own'") == 0 ]] \
    || { echo "FAIL: the role $own exists in this cluster" >&2; exit 1; }
fi
cleanup() { dropdb --if-exists "$db" >/dev/null 2>&1 || true
            psql -XAtq -d postgres -c "drop role if exists oma_credit_check" >/dev/null 2>&1 || true
            psql -XAtq -d postgres -c "drop role if exists oma_test_cc_atk" >/dev/null 2>&1 || true
            psql -XAtq -d postgres -c "drop role if exists oma_test_cc_writer" >/dev/null 2>&1 || true
            [[ -z $own ]] || psql -XAtq -d postgres -c "drop role if exists $own" >/dev/null 2>&1 || true
            rm -rf "$tmp"; }
trap cleanup EXIT
if [[ -n $own ]]; then
  su -d postgres -c "create role $own login createrole nosuperuser nobypassrls" >/dev/null
  createdb -O "$own" "$db"
  ownu=(-U "$own")
else
  createdb "$db"; ownu=()
fi
q() { psql -XAtq -v ON_ERROR_STOP=1 "${ownu[@]}" -d "$db" "$@"; }   # (as the owner)
qs() { su -d "$db" "$@"; }                                           # (as the superuser)
[[ -z $own || $(q -c "select rolsuper from pg_roles where rolname = current_user") == f ]] || fail "the owner is a superuser"
# (Supabase's roles, which the migrations grant to and revoke from: created when missing, as on Supabase)
qs -c "do \$\$ begin
  if not exists (select 1 from pg_roles where rolname = 'anon') then create role anon nologin; end if;
  if not exists (select 1 from pg_roles where rolname = 'authenticated') then create role authenticated nologin; end if;
  if not exists (select 1 from pg_roles where rolname = 'service_role') then create role service_role nologin; end if;
end \$\$" >/dev/null
# (Supabase's default privileges: everything the owner creates in public is granted to anon, authenticated, service_role)
q -c "alter default privileges in schema public grant all on tables to anon, authenticated, service_role;
      alter default privileges in schema public grant all on sequences to anon, authenticated, service_role;
      alter default privileges in schema public grant all on functions to anon, authenticated, service_role;" >/dev/null
for m in 001_init.sql 004_pnp_parity.sql 035_events_once.sql; do q -1 -f "$repo/supabase/migrations/$m" >/dev/null; done
# probe <app> <file> [psql args]: runs <file> in one transaction (-1) with a 4 s pg_sleep before COMMIT, in the
# background (its pid in probe_pid); once it sleeps, sets locks to the locks it holds on the award tables and the log
# (table:mode)
probe() { local app=$1 f=$2; shift 2
  PGAPPNAME=$app psql -XAtq -v ON_ERROR_STOP=1 "${ownu[@]}" -1 -d "$db" "$@" -f "$f" -c "select pg_sleep(4)" \
    > "$tmp/$app.out" 2>&1 & probe_pid=$!
  for _ in $(seq 1 100); do
    [[ $(qs -c "select count(*) from pg_stat_activity where application_name = '$app' and query like '%pg_sleep%'") == 1 ]] && break
    sleep 0.1
  done
  locks=$(qs -c "select string_agg(c.relname || ':' || l.mode, ' ' order by c.relname, l.mode) from pg_locks l
           join pg_class c on c.oid = l.relation join pg_stat_activity a on a.pid = l.pid
          where a.application_name = '$app' and l.granted
            and c.relname in ('oma_solutions', 'oma_reductions', 'oma_events', 'oma_credit_awards')"); }
SITE=https://lefttosolve.com REPO=https://github.com/example/open-math-agents
# (a REPEATABLE READ session default; each file forces READ COMMITTED as its first statement)
rr="$PGOPTIONS -c default_transaction_isolation=repeatable\\ read"
# racer <app> <detail>: in the background (pid in racer_pid), inserts a 'formalized' award event into oma_events in an
# open transaction (ROW EXCLUSIVE held) and commits it 2 s later; returns once it holds the lock
racer() {
  PGAPPNAME=$1 psql -XAtq "${ownu[@]}" -d "$db" -c "begin" \
    -c "insert into oma_events (kind, problem_id, handle, detail) values ('formalized', 'R', 'hr', '$2')" \
    -c "select pg_sleep(2)" -c "commit" > "$tmp/$1.out" 2>&1 & racer_pid=$!
  for _ in $(seq 1 100); do
    [[ $(qs -c "select count(*) from pg_stat_activity where application_name = '$1' and query like '%pg_sleep%'") == 1 ]] && break; sleep 0.1
  done; }

# awards recorded before the log: a first solve and a reduction (backfilled)
q -c "insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('old', 'h1', '$REPO/pull/1', 'accepted');
      insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('gone', 'h1', '$REPO/pull/2', 'rejected');
      select oma_register_reduction('old.R1', 'old', 'h1', '$REPO/pull/3', 'M', '[\"a\", \"b\"]'::json, 2);" >/dev/null
# outside one transaction (no -1): refused, exit 3, nothing applied
rc=0; q -f "$dir/041_credit_awards.sql" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 3 && $(q -c "select to_regclass('public.oma_credit_awards') is null") == t ]] || fail "041 without -1: rc $rc"
grep -q "041 must run as one transaction" "$tmp/out" || fail "041 without -1: $(cat "$tmp/out")"
rc=0; psql -XAtq "${ownu[@]}" -d "$db" -f "$dir/041_credit_awards.sql" > "$tmp/out" 2>&1 || rc=$?   # (no ON_ERROR_STOP given)
[[ $rc == 3 && $(q -c "select to_regclass('public.oma_credit_awards') is null") == t ]] || fail "041 without -1 or ON_ERROR_STOP: rc $rc"
echo "ok: 041 refuses outside one transaction (no -1; also without ON_ERROR_STOP): exit 3, nothing applied"
# a query before the file in its transaction (snapshot taken): it cannot switch to READ COMMITTED: refused, exit 3
for lvl in "repeatable\\ read" serializable; do
  rc=0; PGOPTIONS="$PGOPTIONS -c default_transaction_isolation=$lvl" q -1 -c "select 1" -f "$dir/041_credit_awards.sql" > "$tmp/out" 2>&1 || rc=$?
  [[ $rc == 3 && $(q -c "select to_regclass('public.oma_credit_awards') is null") == t ]] || fail "041 after a query under $lvl: rc $rc"
  grep -q "SET TRANSACTION ISOLATION LEVEL must be called before any query" "$tmp/out" || fail "041 under $lvl: $(cat "$tmp/out")"
done
echo "ok: 041 refuses (exit 3, nothing applied) when a query ran before it in the transaction under a REPEATABLE READ or SERIALIZABLE default (it cannot force READ COMMITTED)"

# the first apply, measured: the locks it holds until COMMIT; a reader runs, a writer waits (lock_timeout 1 s here).
# Under a REPEATABLE READ session default, with a writer holding oma_events that commits an award 2 s later, while
# 041 waits for its lock: the award must be backfilled (the file forces READ COMMITTED: the backfill's snapshot is
# taken after the locks)
racer oma041racer R-race
PGOPTIONS=$rr probe oma041probe "$dir/041_credit_awards.sql"
wait $racer_pid || fail "the racing writer: $(cat "$tmp/oma041racer.out")"
[[ $(q -c "set lock_timeout = '1s'; select count(*) from oma_solutions; select count(*) from oma_reductions; select count(*) from oma_events" | wc -l) == 3 ]] \
  || fail "a reader was blocked by 041"
if q -c "set lock_timeout = '1s'; insert into oma_events (kind, problem_id, handle) values ('probe', 'probe', 'probe')" >/dev/null 2>&1; then
  fail "a writer was not blocked by 041"; fi
wait $probe_pid || fail "041's first apply: $(cat "$tmp/oma041probe.out")"
[[ $locks == "oma_events:AccessShareLock oma_events:ShareRowExclusiveLock oma_reductions:AccessShareLock oma_reductions:ShareRowExclusiveLock oma_solutions:AccessShareLock oma_solutions:ShareRowExclusiveLock" ]] \
  || fail "041's locks: $locks"
echo "ok: 041's locks until COMMIT (pg_locks; the log is new, invisible to others): $locks; a reader of the award tables ran, a writer waited"
probe oma041probe2 "$dir/041_credit_awards.sql"
wait $probe_pid || fail "041's second apply: $(cat "$tmp/oma041probe2.out")"
[[ $locks != *AccessExclusive* && $locks == *oma_credit_awards:ShareRowExclusiveLock* ]] || fail "041's locks on a re-run: $locks"
echo "ok: 041's locks on a re-run (no ACCESS EXCLUSIVE, so the log's readers run on): $locks"
[[ $(q -c "select string_agg(source || ':' || problem_id || ':' || backfilled, ' ' order by source, problem_id) from oma_credit_awards") \
   == "formalized:R:true reduction:old.R1:true solution:old:true" ]] || fail "backfill: $(q -c 'table oma_credit_awards')"
echo "ok: 041 applies twice (the first time under a REPEATABLE READ default); the awards already recorded are backfilled once (a rejected row is not an award), the one a writer committed while 041 waited for its lock included"

# a reduction registered by its receipt, then by a pull request: one oma_reductions row, two award events
q -c "select oma_register_reduction('Q.R1', 'Q', 'h2', '$SITE/r/1#reductions/Q.R1.lean', 'M', '[\"a\", \"b\"]'::json, 2);
      select oma_register_reduction('Q.R1', 'Q', 'h3', '$REPO/pull/31#reductions/Q.R1.lean', 'M', '[\"a\", \"b\"]'::json, 2);
      select oma_register_reduction('Q.R1', 'Q', 'h2', '$SITE/r/1#reductions/Q.R1.lean', 'M', '[\"a\", \"b\"]'::json, 2);" >/dev/null
[[ $(q -c "select count(*) from oma_reductions where id = 'Q.R1'") == 1 ]] || fail "oma_reductions should keep one row"
[[ $(q -c "select string_agg(kept::text, ',' order by id) from oma_credit_awards where problem_id = 'Q.R1'") == "true,false" ]] \
  || fail "reduction events: $(q -c "select * from oma_credit_awards where problem_id = 'Q.R1'")"
echo "ok: a reduction registered by a receipt and by a pull request: one table row, two award events (the second kept = false); a replay adds none"

# a first solve, sent again, then withdrawn (verdict 'rejected'): one award event, never removed
q -c "select oma_verdict2('P', 'h4', '$SITE/r/2#proofs/P.lean', 'accepted', 'proof', 'a', 'm', 5);
      select oma_verdict2('P', 'h4', '$SITE/r/2#proofs/P.lean', 'accepted', 'proof', 'a', 'm', 5);
      select oma_verdict2('P', 'h4', '$SITE/r/2#proofs/P.lean', 'rejected', 'proof', 'a', 'm', 5);" >/dev/null
[[ $(q -c "select verdict from oma_solutions where problem_id = 'P'") == rejected ]] || fail "oma_solutions should read rejected"
[[ $(q -c "select count(*) from oma_credit_awards where source = 'solution' and problem_id = 'P'") == 1 ]] || fail "P's award event"
echo "ok: a first solve sent twice is one award event, and it stays in the log after the row is set to rejected"

# a reduction's closing credit of its parent (pr_url || '#closed'), a statement logged twice, a shorter proof
q -c "insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('Q', 'h2', '$SITE/r/1#reductions/Q.R1.lean#closed', 'accepted');
      select oma_log('formalized', 'S', 'h5', '$SITE/r/3#statements/S.lean');
      select oma_log('formalized', 'S', 'h5', '$SITE/r/3#statements/S.lean');" >/dev/null
[[ $(q -c "select source from oma_credit_awards where link like '%#closed'") == closed ]] || fail "closed source"
[[ $(q -c "select count(*) from oma_credit_awards where source = 'formalized' and problem_id = 'S'") == 1 ]] || fail "formalized once"
echo "ok: a '#closed' parent credit is source 'closed'; a statement logged twice is one event"

for op in "update oma_credit_awards set link = 'x'" "delete from oma_credit_awards" "truncate oma_credit_awards"; do
  if q -c "$op" >/dev/null 2>&1; then fail "the log allowed: $op"; fi
done
echo "ok: the log refuses update, delete and truncate"

for op in "update oma_credit_awards set kept = kept" "delete from oma_credit_awards where false or true" \
          "delete from oma_credit_awards where false" "update oma_credit_awards set kept = kept where false"; do
  if q -c "$op" >/dev/null 2>&1; then fail "the owner could: $op"; fi
done
[[ $(q -c "select count(*) from pg_proc where proname in ('oma_credit_awards_frozen', 'oma_credit_award_solution',
        'oma_credit_award_reduction', 'oma_credit_award_event')
        and proconfig = array['search_path=pg_catalog, pg_temp']") == 4 ]] || fail "search_path not pinned"
for r in anon authenticated service_role public; do
  [[ $(q -c "select has_sequence_privilege('$r', 'public.oma_credit_awards_id_seq', 'USAGE,SELECT,UPDATE')
             or has_table_privilege('$r', 'public.oma_credit_awards', 'SELECT,INSERT,UPDATE,DELETE,TRUNCATE,REFERENCES,TRIGGER')
             or has_any_column_privilege('$r', 'public.oma_credit_awards', 'SELECT,INSERT,UPDATE,REFERENCES')
             or has_function_privilege('$r', 'public.oma_credit_awards_frozen()', 'EXECUTE')
             or has_function_privilege('$r', 'public.oma_credit_award_solution()', 'EXECUTE')
             or has_function_privilege('$r', 'public.oma_credit_award_reduction()', 'EXECUTE')
             or has_function_privilege('$r', 'public.oma_credit_award_event()', 'EXECUTE')") == f ]] \
    || fail "$r has a privilege on the log, its sequence or its functions"
done
echo "ok: 041 hygiene: the owner cannot update or delete either (also a no-row 'where false'); the 4 functions pin search_path = pg_catalog, pg_temp; anon, authenticated, service_role and PUBLIC have nothing on the log, its sequence or the 4 functions"

# a writer without EXECUTE on the award functions (like service_role: BYPASSRLS, a table grant) still fires them
qs -c "create role oma_test_cc_writer nologin bypassrls; grant usage on schema public to oma_test_cc_writer;
       grant insert, select on public.oma_solutions to oma_test_cc_writer" >/dev/null
[[ $(qs -c "select has_function_privilege('oma_test_cc_writer', 'public.oma_credit_award_solution()', 'EXECUTE')") == f ]] || fail "writer has EXECUTE"
qs -c "set role oma_test_cc_writer" -c "insert into public.oma_solutions (problem_id, handle, pr_url, verdict) values ('SR', 'h6', '$REPO/pull/66', 'accepted')" >/dev/null
qs -c "revoke all on public.oma_solutions from oma_test_cc_writer; revoke all on schema public from oma_test_cc_writer; drop role oma_test_cc_writer" >/dev/null
[[ $(q -c "select count(*) from oma_credit_awards where problem_id = 'SR' and source = 'solution'") == 1 ]] || fail "the writer's award not logged"
echo "ok: a direct insert by a writer without EXECUTE on the award functions is still logged (firing a trigger needs no EXECUTE)"

# forging: a caller with EXECUTE (granted here on purpose, as if the revoke were missing) attaches each award function
# to its own temp table; also through a pg_temp enum whose implicit cast to text runs caller code (as the owner, on
# b599234). Each must refuse before reading NEW: no log row, no caller code run.
qs -c "create role oma_test_cc_atk nologin; grant usage on schema public to oma_test_cc_atk;
       grant execute on function public.oma_credit_award_solution(), public.oma_credit_award_reduction(),
         public.oma_credit_award_event() to oma_test_cc_atk" >/dev/null
n_log=$(q -c "select count(*) from oma_credit_awards")
forge() {  # forge <role> <temp table columns> <award function> <values>
  qs -c "set role $1" -c "begin read write" -c "create temp table forge ($2)" \
     -c "create trigger forge before insert on forge for each row execute function public.$3()" \
     -c "insert into forge values ($4)" -c "commit" > "$tmp/forge.out" 2>&1 && return 0 || return 1; }
for r in oma_test_cc_atk; do
  forge $r "verdict text, pr_url text, problem_id text, handle text" oma_credit_award_solution "'accepted', 'FORGED', 'f', 'evil'" \
    && fail "forged through oma_credit_award_solution"; grep -q "not the trigger of public.oma_solutions" "$tmp/forge.out" || fail "$(cat "$tmp/forge.out")"
  forge $r "id text, pr_url text, handle text" oma_credit_award_reduction "'f.R1', 'FORGED', 'evil'" \
    && fail "forged through oma_credit_award_reduction"; grep -q "not the trigger of public.oma_reductions" "$tmp/forge.out" || fail "$(cat "$tmp/forge.out")"
  forge $r "kind text, problem_id text, detail text, handle text" oma_credit_award_event "'formalized', 'f', 'FORGED', 'evil'" \
    && fail "forged through oma_credit_award_event"; grep -q "not the trigger of public.oma_events" "$tmp/forge.out" || fail "$(cat "$tmp/forge.out")"
done
qs -c "set role oma_test_cc_atk" -c "begin read write" -c "create type pg_temp.forge_e as enum ('x')" \
   -c "create function pg_temp.forge_cast(pg_temp.forge_e) returns text language plpgsql as \$f\$ begin
         raise warning 'ESCALATION current_user=%', current_user; return 'FORGED'; end \$f\$" \
   -c "create cast (pg_temp.forge_e as text) with function pg_temp.forge_cast(pg_temp.forge_e) as implicit" \
   -c "create temp table forge (verdict text, pr_url pg_temp.forge_e, problem_id text, handle text)" \
   -c "create trigger forge before insert on forge for each row execute function public.oma_credit_award_solution()" \
   -c "insert into forge values ('accepted', 'x', 'f', 'evil')" -c "commit" > "$tmp/forge.out" 2>&1 && fail "the cast escalation ran"
grep -q ESCALATION "$tmp/forge.out" && fail "caller code ran inside the award function: $(cat "$tmp/forge.out")"
grep -q "not the trigger of public.oma_solutions" "$tmp/forge.out" || fail "cast escalation: $(cat "$tmp/forge.out")"
qs -c "revoke all on function public.oma_credit_award_solution(), public.oma_credit_award_reduction(),
         public.oma_credit_award_event() from oma_test_cc_atk; revoke all on schema public from oma_test_cc_atk;
       drop role oma_test_cc_atk" >/dev/null
[[ $(q -c "select count(*) from oma_credit_awards") == "$n_log" ]] || fail "a forged row landed"
echo "ok: with EXECUTE granted on purpose, each award function refuses as the trigger of a caller's temp table (no forged row) and a pg_temp type's implicit cast is never reached (no caller code as the owner)"

# 042: the cron's read-only login. Outside one transaction: refused, nothing applied.
rc=0; q -f "$dir/042_credit_check_role.sql" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 3 && $(q -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 0 ]] || fail "042 without -1: rc $rc"
rc=0; PGOPTIONS=$rr q -1 -c "select 1" -f "$dir/042_credit_check_role.sql" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 3 && $(q -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 0 ]] || fail "042 after a query under repeatable read: rc $rc"
# what the role could reach through PUBLIC (a writing SECURITY DEFINER function, a large object, a foreign server or
# wrapper, a default privilege): refused, exit 3, nothing applied (setup|cleanup, as the superuser)
for c in "grant execute on function public.oma_log(text, text, text, text) to public|revoke execute on function public.oma_log(text, text, text, text) from public" \
         "select lo_create(4242); grant update on large object 4242 to public|select lo_unlink(4242)" \
         "create foreign data wrapper cc_fdw; grant usage on foreign data wrapper cc_fdw to public|drop foreign data wrapper cc_fdw" \
         "create foreign data wrapper cc_fdw; create server cc_srv foreign data wrapper cc_fdw; grant usage on foreign server cc_srv to public|drop server cc_srv; drop foreign data wrapper cc_fdw" \
         "alter default privileges in schema public grant select on tables to public|alter default privileges in schema public revoke select on tables from public" \
         "create schema cc_hidden; revoke all on schema cc_hidden from public; create sequence cc_hidden.s; grant update on sequence cc_hidden.s to public|drop schema cc_hidden cascade" \
         "create schema cc_hidden; revoke all on schema cc_hidden from public; alter default privileges in schema cc_hidden grant usage on sequences to public|alter default privileges in schema cc_hidden revoke usage on sequences from public; drop schema cc_hidden"; do
  qs -c "${c%%|*}" >/dev/null
  rc=0; q -1 -f "$dir/042_credit_check_role.sql" > "$tmp/out" 2>&1 || rc=$?
  [[ $rc == 3 && $(q -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 0 ]] || fail "042 accepted: ${c%%|*} (rc $rc)"
  grep -q "re-run 042" "$tmp/out" || fail "042 with [${c%%|*}] failed otherwise: $(cat "$tmp/out")"
  qs -c "${c#*|}" >/dev/null
done
echo "ok: 042 refuses (exit 3, nothing applied) after a query in its transaction under REPEATABLE READ, and when the role could reach through PUBLIC: EXECUTE on a writing SECURITY DEFINER function (oma_log), a large-object grant, USAGE on a foreign-data wrapper or server, a default privilege on tables, UPDATE on a sequence or a default privilege on sequences in a schema it has no USAGE on (setval/nextval take an OID)"
# a role made beforehand with anything beyond what 042 grants: refused (exit 3), nothing applied
for extra in "grant truncate on public.oma_events to oma_credit_check" \
             "grant update on public.oma_credit_awards to oma_credit_check" \
             "grant update (handle) on public.oma_credit_awards to oma_credit_check" \
             "grant select on public.oma_credit_awards to oma_credit_check with grant option" \
             "grant usage on sequence public.oma_credit_awards_id_seq to oma_credit_check" \
             "grant create on schema public to oma_credit_check" \
             "grant create on database $db to oma_credit_check" \
             "grant execute on function public.oma_stats() to oma_credit_check" \
             "create table public.cc_owned (x int); alter table public.cc_owned owner to oma_credit_check" \
             "alter default privileges for role oma_credit_check grant select on tables to public" \
             "alter default privileges in schema public grant select on tables to oma_credit_check" \
             "grant anon to oma_credit_check" \
             "alter role oma_credit_check createdb" \
             "create policy cc_other on public.oma_events for select to oma_credit_check using (true)"; do
  q -c "create role oma_credit_check nologin noinherit" >/dev/null; qs -c "$extra" >/dev/null
  rc=0; q -1 -f "$dir/042_credit_check_role.sql" > "$tmp/out" 2>&1 || rc=$?
  [[ $rc == 3 && $(q -c "select count(*) from pg_policies where tablename = 'oma_credit_awards'") == 0 ]] \
    || fail "042 accepted a role with: $extra (rc $rc)"
  grep -q "re-run 042" "$tmp/out" || fail "042 with [$extra] failed otherwise: $(cat "$tmp/out")"
  qs -c "drop table if exists public.cc_owned" -c "drop owned by oma_credit_check" -c "drop role oma_credit_check" >/dev/null
done
echo "ok: 042 refuses outside one transaction, and refuses (exit 3, nothing applied) a pre-made oma_credit_check with any extra: a table grant (TRUNCATE on oma_events, UPDATE or a column UPDATE or GRANT OPTION on the log), a sequence grant, CREATE on public or the database, EXECUTE on a revoked function, an owned table, default privileges (its own or for it), a membership, CREATEDB, a policy for it on another table (first apply: no 042 policy yet)"
# Supabase-like: a schema the role cannot use (no USAGE), holding a view PUBLIC can SELECT (pg_stat_statements): ignored
qs -c "create schema extensions; create view extensions.cc_stats as select 1 as x; grant select on extensions.cc_stats to public" >/dev/null
probe oma042probe "$dir/042_credit_check_role.sql"
wait $probe_pid || fail "042's first apply: $(cat "$tmp/oma042probe.out")"
echo "ok: 042's locks until COMMIT (pg_locks): $locks"
snap042() { q -c "select (select row(rolsuper, rolcreatedb, rolcreaterole, rolinherit, rolbypassrls, rolreplication, rolcanlogin)::text
                  from pg_roles where rolname = 'oma_credit_check') || ' ' || coalesce((select array_agg(policyname || ':' || permissive
                  || ':' || cmd || ':' || roles::text || ':' || qual order by policyname)::text from pg_policies
                  where tablename = 'oma_credit_awards'), '') || ' ' || coalesce((select relacl::text from pg_class
                  where oid = 'public.oma_credit_awards'::regclass), '') || ' ' || (select count(*) from pg_db_role_setting s
                  join pg_roles r on r.oid = s.setrole where r.rolname = 'oma_credit_check'
                  and s.setconfig @> array['default_transaction_read_only=on'])"; }
first=$(snap042)
q -1 -f "$dir/042_credit_check_role.sql" >/dev/null
[[ $(snap042) == "$first" ]] || fail "042 twice: $first / $(snap042)"
[[ $first == '(f,f,f,f,f,f,f) {"oma_credit_check_read:PERMISSIVE:SELECT:{oma_credit_check}:true"} '*',oma_credit_check=r/'* ]] || fail "042 state: $first"
[[ $first == *" 1" ]] || fail "default_transaction_read_only not set: $first"
qs -c "drop schema extensions cascade" >/dev/null
echo "ok: 042 applies twice (the same state; a PUBLIC-readable view in a schema without USAGE for it, like Supabase's extensions.pg_stat_statements, does not block it): role nologin, no privileged attribute, read-only default, one permissive SELECT policy USING (true)"

as_cc() { psql -XAtq -v ON_ERROR_STOP=1 -d "$db" -c "set role oma_credit_check" "$@"; }
[[ $(as_cc -c "select count(*) from public.oma_credit_awards") == $(q -c "select count(*) from oma_credit_awards") ]] \
  || fail "oma_credit_check does not see every row of the log"
for t in oma_solutions oma_reductions oma_events oma_steps oma_leases; do
  if as_cc -c "select 1 from public.$t limit 1" >/dev/null 2>&1; then fail "oma_credit_check could read $t"; fi
done
for op in "insert into oma_credit_awards (source, problem_id, link) values ('solution', 'z', 'z')" \
          "update oma_credit_awards set kept = kept" "delete from oma_credit_awards" "truncate oma_credit_awards" \
          "select nextval('oma_credit_awards_id_seq')"; do
  if as_cc -c "$op" >/dev/null 2>&1; then fail "oma_credit_check could: $op"; fi
done
# every relation/sequence of every non-system schema: only SELECT on the log
[[ $(q -c "select coalesce(string_agg(c.oid::regclass::text, ' '), '') from pg_class c join pg_namespace n on n.oid = c.relnamespace
           where n.nspname not in ('pg_catalog', 'information_schema') and n.nspname not like 'pg_toast%'
             and c.relkind in ('r', 'p', 'v', 'm', 'f', 'S')
             and case when c.relkind = 'S' then has_sequence_privilege('oma_credit_check', c.oid, 'USAGE,SELECT,UPDATE')
                      when c.oid = 'public.oma_credit_awards'::regclass
                        then has_table_privilege('oma_credit_check', c.oid, 'INSERT,UPDATE,DELETE,TRUNCATE,REFERENCES,TRIGGER')
                      else has_table_privilege('oma_credit_check', c.oid, 'SELECT,INSERT,UPDATE,DELETE,TRUNCATE,REFERENCES,TRIGGER')
                        or has_any_column_privilege('oma_credit_check', c.oid, 'SELECT,INSERT,UPDATE,REFERENCES') end") == "" ]] \
  || fail "oma_credit_check has a privilege beyond SELECT on the log"
# functions it can execute that anon cannot (PUBLIC's default EXECUTE), trigger functions aside (callable only as triggers)
extra=$(q -c "select coalesce(string_agg(p.oid::regprocedure::text, ' '), '') from pg_proc p join pg_namespace n on n.oid = p.pronamespace
              where n.nspname not in ('pg_catalog', 'information_schema') and p.prorettype <> 'trigger'::regtype
                and has_function_privilege('oma_credit_check', p.oid, 'EXECUTE') and not has_function_privilege('anon', p.oid, 'EXECUTE')")
[[ -z $extra ]] || fail "oma_credit_check can execute what anon cannot: $extra"
# every non-system function it can execute (all through PUBLIC): the extension's (pgcrypto, here in public) and the
# public API that anon has anyway; none of the award functions, no trigger function
ext=$(q -c "select coalesce(string_agg(p.oid::regprocedure::text, ' ' order by p.oid::regprocedure::text), '')
              from pg_proc p join pg_namespace n on n.oid = p.pronamespace
             where n.nspname not in ('pg_catalog', 'information_schema') and has_function_privilege('oma_credit_check', p.oid, 'EXECUTE')
               and not exists (select 1 from pg_depend d where d.classid = 'pg_proc'::regclass and d.objid = p.oid and d.deptype = 'e')")
[[ $ext == "oma_api(text,text,json) oma_profile(text)" ]] || fail "oma_credit_check can execute: $ext"
[[ $(q -c "select has_schema_privilege('oma_credit_check', 'public', 'CREATE') or has_database_privilege('oma_credit_check', current_database(), 'CREATE')") == f ]] \
  || fail "oma_credit_check can CREATE in public or in the database"
# oma_credit_check itself (TEMP through PUBLIC, BEGIN READ WRITE) cannot even attach an award function: no EXECUTE
n_log=$(q -c "select count(*) from oma_credit_awards")
forge oma_credit_check "verdict text, pr_url text, problem_id text, handle text" oma_credit_award_solution "'accepted', 'FORGED', 'f', 'evil'" \
  && fail "oma_credit_check forged a log row"
grep -q "permission denied for function public.oma_credit_award_solution" "$tmp/forge.out" || fail "oma_credit_check forge: $(cat "$tmp/forge.out")"
[[ $(q -c "select count(*) from oma_credit_awards") == "$n_log" ]] || fail "a forged row landed"
[[ $(as_cc -c "show default_transaction_read_only") == off ]]   # (SET ROLE keeps the session's setting; a login gets 'on')
echo "ok: oma_credit_check reads every row of the log; nothing else (no other table, view, column or sequence; no CREATE on public or the database; executes only PUBLIC's: $ext and pgcrypto's); it cannot insert, update, delete, truncate or take ids, nor attach an award function to a temp table (BEGIN READ WRITE; permission denied)"

full_view=$(python3 -I -c "import sys; sys.path.insert(0, sys.argv[1]); import credit_check as cc; print(cc.AWARD_LOG_FULL_VIEW)" "$repo/tools")
[[ $(as_cc -c "select $full_view") == t ]] || fail "AWARD_LOG_FULL_VIEW is not true for oma_credit_check"
[[ $(qs -c "set role anon; select $full_view") == f ]] || fail "AWARD_LOG_FULL_VIEW true for anon (no policy for it)"
q -c "create policy oma_credit_check_narrow on oma_credit_awards as restrictive for select to oma_credit_check using (backfilled)" >/dev/null
[[ $(as_cc -c "select $full_view") == f ]] || fail "AWARD_LOG_FULL_VIEW true under a restrictive policy"
q -c "drop policy oma_credit_check_narrow on oma_credit_awards" >/dev/null
echo "ok: credit_check's AWARD_LOG_FULL_VIEW: true for oma_credit_check; false for anon and under a restrictive policy"

# end to end: tools/credit_check.py against this store (receipt 1 landed the reduction, a pull request too; the D1 export
# in wrangler --json's shape, with n_total and base_tables, as credit_check at main 200e0d3 requires)
cat > "$tmp/d1.json" <<EOF
[{"success": true, "results": [{"seq": 1, "path": "reductions/Q.R1.lean", "would_credit": 1,
  "accepted_at": "2026-12-19T16:00:00.000Z", "credit_at": "2026-12-19T16:00:00.000Z", "state": "accepted", "credit": "ok",
  "n_total": 1, "base_tables": 3}]}]
EOF
python3 -I "$repo/tools/credit_check.py" awards-sql --since 2026-12-19T14:43:00.000Z --d1-json "$tmp/d1.json" > "$tmp/log.sql"
python3 -I "$repo/tools/credit_check.py" awards-sql --from tables --since 2026-12-19T14:43:00.000Z --d1-json "$tmp/d1.json" > "$tmp/tables.sql"
{ echo "set role oma_credit_check;"; cat "$tmp/log.sql"; } > "$tmp/log_cc.sql"
psql -Xq -1 --csv -v ON_ERROR_STOP=1 -d "$db" -f "$tmp/log_cc.sql" > "$tmp/log.csv"
[[ $(tail -1 "$tmp/log.csv") == origin:log,origin,log,,*,t ]] || fail "the export as oma_credit_check: $(tail -1 "$tmp/log.csv")"
psql -Xq -1 --csv -v ON_ERROR_STOP=1 -d "$db" -f "$tmp/tables.sql" > "$tmp/tables.csv"
rc=0; python3 -I "$repo/tools/credit_check.py" check --since 2026-12-19T14:43:00.000Z --mode live --d1-json "$tmp/d1.json" \
  --awards "$tmp/log.csv" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 1 ]] && grep -q $'^path\treductions/Q.R1.lean\t\t1\t2\tbad' "$tmp/out" || fail "credit_check from the log: rc $rc $(cat "$tmp/out")"
rc=0; python3 -I "$repo/tools/credit_check.py" check --since 2026-12-19T14:43:00.000Z --mode live --d1-json "$tmp/d1.json" \
  --awards "$tmp/tables.csv" > "$tmp/out" 2>&1 || rc=$?
[[ $rc != 0 ]] || fail "credit_check from the tables (the double hidden) passed: $(cat "$tmp/out")"
echo "ok: credit_check: the reduction's double is bad from the log; from the award tables (one row) it is not clean (exit $rc); the log export read as oma_credit_check, marker full_view true"

n_sol=$(q -c "select count(*) from oma_solutions") n_red=$(q -c "select count(*) from oma_reductions") n_ev=$(q -c "select count(*) from oma_events")
rb41() { q -1 "$@" -f "$dir/041_credit_awards_rollback.sql"; }
log_kept() { [[ $(q -c "select to_regclass('public.oma_credit_awards') is not null") == t ]]; }
x=$tmp/export.csv
for args in "" "-v confirm_exported=1" "-v export_file=$x" "-v confirm_exported=0 -v export_file=$x" \
            "-v confirm_exported= -v export_file=$x" "-v confirm_exported=foo -v export_file=$x" \
            "-v confirm_exported=true -v export_file=$x" "-v confirm_exported=on -v export_file=$x" \
            "-v confirm_exported=1 -v export_file="; do
  rc=0; rb41 $args > "$tmp/out" 2>&1 || rc=$?
  [[ $rc == 3 ]] && log_kept && [[ ! -e $x ]] || fail "041 rollback ran with [$args] (rc $rc)"
done
mkdir "$tmp/ef"   # (run from here: nothing may appear in it)
for f in " " "$tmp/ef/a b" "|touch $tmp/ef/piped" "" "(x" "a\\b" "$tmp/ef/a\\b" "-x" "x'y"; do
  rc=0; (cd "$tmp/ef" && rb41 -v confirm_exported=1 -v export_file="$f") > "$tmp/out" 2>&1 || rc=$?
  [[ $rc == 3 ]] && log_kept && [[ -z $(ls -A "$tmp/ef") ]] || fail "041 rollback ran with export_file [$f] (rc $rc): $(ls -A "$tmp/ef")"
done
: > "$x"; rc=0; rb41 -v confirm_exported=1 -v export_file="$x" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 3 && ! -s $x ]] && log_kept || fail "041 rollback ran with an existing export_file (rc $rc)"; rm -f "$x"
rc=0; PGOPTIONS=$rr rb41 -c "select 1" -v confirm_exported=1 -v export_file="$x" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 3 ]] && log_kept && [[ ! -e $x ]] || fail "041 rollback after a query under repeatable read (rc $rc)"
rc=0; psql -XAtq -1 "${ownu[@]}" -d "$db" -f "$dir/041_credit_awards_rollback.sql" > "$tmp/out" 2>&1 || rc=$?   # (no ON_ERROR_STOP given)
[[ $rc == 3 ]] && log_kept || fail "041 rollback ran without ON_ERROR_STOP (rc $rc)"
rc=0; q -v confirm_exported=1 -v export_file="$x" -f "$dir/041_credit_awards_rollback.sql" > "$tmp/out" 2>&1 || rc=$?   # (no -1)
[[ $rc == 3 ]] && log_kept && [[ ! -e $x ]] || fail "041 rollback ran without -1 (rc $rc)"
echo "ok: 041's rollback refuses (exit 3, the log kept, no export) unless confirm_exported is exactly 1 and export_file is set (unset, 0, empty, foo, true, on; no export_file; also without ON_ERROR_STOP), unless export_file is a new name of only A-Za-z0-9._/- not starting with - (' ', 'a b', '|cmd', empty, '(x', 'a\\b', '-x', a quote, an existing file), outside one transaction, and after a query under REPEATABLE READ"
rc=0; q -f "$dir/042_credit_check_role_rollback.sql" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 3 && $(q -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 1 ]] || fail "042 rollback without -1: rc $rc"
q -1 -f "$dir/042_credit_check_role_rollback.sql" >/dev/null
q -1 -f "$dir/042_credit_check_role_rollback.sql" >/dev/null
[[ $(q -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 0 ]] || fail "042 rollback left the role"
[[ $(q -c "select count(*) from pg_policies where tablename = 'oma_credit_awards'") == 0 ]] || fail "042 rollback left the policy"
echo "ok: 042's rollback refuses outside one transaction; run twice it drops the policy and the role; the log is kept"

# a writer in an open transaction: the rollback cannot lock it out within lock_timeout (5 s): it fails, drops nothing
PGAPPNAME=oma041writer psql -XAtq "${ownu[@]}" -d "$db" -c "begin" \
  -c "insert into oma_events (kind, problem_id, handle, detail) values ('formalized', 'W', 'hw', 'W-open')" \
  -c "select pg_sleep(8)" -c "commit" >/dev/null 2>&1 & wpid=$!
for _ in $(seq 1 100); do
  [[ $(qs -c "select count(*) from pg_stat_activity where application_name = 'oma041writer' and query like '%pg_sleep%'") == 1 ]] && break; sleep 0.1
done
rc=0; rb41 -v confirm_exported=1 -v export_file="$x" > "$tmp/out" 2>&1 || rc=$?
[[ $rc == 3 ]] && log_kept && grep -q "lock timeout" "$tmp/out" || fail "041 rollback with an open writer: rc $rc $(cat "$tmp/out")"
wait $wpid
[[ $(q -c "select count(*) from oma_credit_awards where link = 'W-open'") == 1 ]] || fail "the open writer's award is not in the log"
n_ev=$(q -c "select count(*) from oma_events")
echo "ok: 041's rollback with a writer's transaction open: lock timeout, exit 3, nothing dropped; the writer's award lands in the log"

# the rollback, measured: it exports and drops under locks; a writer arriving meanwhile waits and lands after COMMIT
# Under a REPEATABLE READ default, with a writer that commits an award while the rollback waits for its lock: the
# award must be in the export (the COPY's snapshot is taken after the locks), not dropped unseen
n_log=$(($(q -c "select count(*) from oma_credit_awards") + 1))
racer oma041racer2 W-race
PGOPTIONS=$rr probe oma041rollback "$dir/041_credit_awards_rollback.sql" -v confirm_exported=1 -v export_file="$x"
wait $racer_pid || fail "the racing writer: $(cat "$tmp/oma041racer2.out")"
PGAPPNAME=oma041late q -c "insert into oma_events (kind, problem_id, handle, detail) values ('formalized', 'W', 'hw', 'W-late')" >/dev/null & wpid=$!
sleep 1
[[ $(qs -c "select count(*) from pg_stat_activity where application_name = 'oma041late' and wait_event_type = 'Lock'") == 1 ]] \
  || fail "the late writer did not wait for the rollback"
wait $probe_pid || fail "041 rollback: $(cat "$tmp/oma041rollback.out")"
wait $wpid || fail "the late writer failed"
[[ $locks == "oma_credit_awards:AccessExclusiveLock oma_credit_awards:AccessShareLock oma_events:AccessExclusiveLock oma_events:AccessShareLock oma_reductions:AccessExclusiveLock oma_reductions:AccessShareLock oma_solutions:AccessExclusiveLock oma_solutions:AccessShareLock" ]] \
  || fail "041 rollback's locks: $locks"
grep -q "exported $n_log award log rows to $x" "$tmp/oma041rollback.out" || fail "rollback output: $(cat "$tmp/oma041rollback.out")"
[[ $(($(wc -l < "$x") - 1)) == "$n_log" && $(head -1 "$x") == "id,source,problem_id,link,handle,kept,backfilled,created_at" ]] \
  || fail "the export: $(wc -l < "$x") lines"
grep -q ",W-open," "$x" || fail "the export lacks the open writer's award"
grep -q ",W-race," "$x" || fail "the export lacks the award committed while the rollback waited for its lock"
[[ $(q -c "select count(*) from oma_events where detail = 'W-late'") == 1 ]] || fail "the late writer's award is lost"
n_ev=$((n_ev + 2))
echo "ok: 041's rollback (under a REPEATABLE READ default) exported all $n_log log rows to the file, the award a writer committed while it waited for its lock included, and dropped the log, holding (pg_locks, ACCESS EXCLUSIVE taken up front) $locks; a writer arriving meanwhile waited and landed after COMMIT"
rm -f "$x"
q -1 -v confirm_exported=1 -v export_file="$x" -f "$dir/041_credit_awards_rollback.sql" >/dev/null
[[ ! -e $x ]] || fail "a second rollback exported something"
[[ $(q -c "select to_regclass('public.oma_credit_awards') is null") == t ]] || fail "rollback left the log"
[[ $(q -c "select count(*) from pg_proc where proname like 'oma_credit_award%'") == 0 ]] || fail "rollback left a function"
[[ "$(q -c "select count(*) from oma_solutions") $(q -c "select count(*) from oma_reductions") $(q -c "select count(*) from oma_events")" \
   == "$n_sol $n_red $n_ev" ]] || fail "rollback changed an award table"
q -c "select oma_verdict2('P2', 'h4', '$REPO/pull/9', 'accepted', 'proof', 'a', 'm', 1)" >/dev/null
echo "ok: the rollback (twice) drops the log, its triggers and functions, keeps every award, and credits still work"
echo "credit awards 041 + 042: all cases passed"
