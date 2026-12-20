#!/usr/bin/env bash
# supabase/pending-review/041_credit_awards.sql (the award log) and 042_credit_check_role.sql (the credit-check cron's
# read-only login) on a PostgreSQL 16 built from supabase/migrations 001, 004 and 035 (isolated database from the PG*
# environment, created and dropped here; the role oma_credit_check is a cluster role: refused if it exists already,
# dropped at the end). Adapted from tests/test_credit_awards_migration.sh (claude/live-reserve-r3 b7ec669).
# 041: applied twice (the same state, the backfill once); every award call is logged once per (source, problem, link),
# the second registration of a reduction that oma_reductions skips (on conflict (id) do nothing) included; an award
# later set to 'rejected' stays in the log; a '#closed' parent credit is source 'closed'; the log refuses update,
# delete and truncate (the owner too); its functions pin search_path; its sequence is not anon's or authenticated's.
# 042: applied twice; oma_credit_check can SELECT the log (every row) and nothing else, cannot write it, and
# tools/credit_check.py's AWARD_LOG_FULL_VIEW is true for it; the cron's awards export read as it is complete.
# Rollbacks: 041's refuses without -v confirm_exported=1 (drops nothing); 042's then 041's (twice each) drop the role,
# the log and its triggers, and keep every award.
# Run: PGHOST=... PGPORT=... PGUSER=<superuser> bash tests/test_credit_awards_041.sh
set -euo pipefail
export PGOPTIONS="${PGOPTIONS:-} -c client_min_messages=warning"
repo=$(cd "$(dirname "$0")/.." && pwd)
db=credit_awards_test_$$
dir=$repo/supabase/pending-review
fail() { echo "FAIL: $* (line ${BASH_LINENO[0]})" >&2; exit 1; }
tmp=$(mktemp -d)
[[ $(psql -XAtq -d postgres -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 0 ]] \
  || { echo "FAIL: the role oma_credit_check exists in this cluster (use a throwaway cluster)" >&2; exit 1; }
cleanup() { dropdb --if-exists "$db" >/dev/null 2>&1 || true
            psql -XAtq -d postgres -c "drop role if exists oma_credit_check" >/dev/null 2>&1 || true; rm -rf "$tmp"; }
trap cleanup EXIT
createdb "$db"
q() { psql -XAtq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
# (Supabase's roles, which the migrations grant to and revoke from: created when missing, as on Supabase)
psql -XAtq -v ON_ERROR_STOP=1 -d "$db" -c "do \$\$ begin
  if not exists (select 1 from pg_roles where rolname = 'anon') then create role anon nologin; end if;
  if not exists (select 1 from pg_roles where rolname = 'authenticated') then create role authenticated nologin; end if;
  if not exists (select 1 from pg_roles where rolname = 'service_role') then create role service_role nologin; end if;
end \$\$" >/dev/null
for m in 001_init.sql 004_pnp_parity.sql 035_events_once.sql; do q -1 -f "$repo/supabase/migrations/$m" >/dev/null; done
SITE=https://lefttosolve.com REPO=https://github.com/example/open-math-agents

# awards recorded before the log: a first solve and a reduction (backfilled)
q -c "insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('old', 'h1', '$REPO/pull/1', 'accepted');
      insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('gone', 'h1', '$REPO/pull/2', 'rejected');
      select oma_register_reduction('old.R1', 'old', 'h1', '$REPO/pull/3', 'M', '[\"a\", \"b\"]'::json, 2);" >/dev/null
q -1 -f "$dir/041_credit_awards.sql" >/dev/null
q -1 -f "$dir/041_credit_awards.sql" >/dev/null
[[ $(q -c "select string_agg(source || ':' || problem_id || ':' || backfilled, ' ' order by source, problem_id) from oma_credit_awards") \
   == "reduction:old.R1:true solution:old:true" ]] || fail "backfill: $(q -c 'table oma_credit_awards')"
echo "ok: 041 applies twice; the awards already recorded are backfilled once (a rejected row is not an award)"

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

for op in "update oma_credit_awards set kept = kept" "delete from oma_credit_awards where false or true"; do
  if q -c "$op" >/dev/null 2>&1; then fail "the owner could: $op"; fi
done
[[ $(q -c "select count(*) from pg_proc where proname in ('oma_credit_awards_frozen', 'oma_credit_award_solution',
        'oma_credit_award_reduction', 'oma_credit_award_event')
        and proconfig @> array['search_path=pg_catalog, public, pg_temp']") == 4 ]] || fail "search_path not pinned"
for r in anon authenticated public; do
  [[ $(q -c "select has_sequence_privilege('$r', 'public.oma_credit_awards_id_seq', 'USAGE,SELECT,UPDATE')
             or has_table_privilege('$r', 'public.oma_credit_awards', 'SELECT,INSERT,UPDATE,DELETE,TRUNCATE')") == f ]] \
    || fail "$r has a privilege on the log or its sequence"
done
echo "ok: 041 hygiene: the owner cannot update or delete either; the 4 functions pin search_path; anon, authenticated and PUBLIC have nothing on the log or its sequence"

# 042: the cron's read-only login
q -1 -f "$dir/042_credit_check_role.sql" >/dev/null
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
echo "ok: 042 applies twice (the same state): role nologin, no privileged attribute, read-only default, one permissive SELECT policy USING (true)"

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
[[ $(as_cc -c "show default_transaction_read_only") == off ]]   # (SET ROLE keeps the session's setting; a login gets 'on')
echo "ok: oma_credit_check reads every row of the log; nothing else (no other table, view, column or sequence; no function anon lacks); it cannot insert, update, delete, truncate or take ids"

full_view=$(python3 -I -c "import sys; sys.path.insert(0, sys.argv[1]); import credit_check as cc; print(cc.AWARD_LOG_FULL_VIEW)" "$repo/tools")
[[ $(as_cc -c "select $full_view") == t ]] || fail "AWARD_LOG_FULL_VIEW is not true for oma_credit_check"
[[ $(q -c "set role anon; select $full_view") == f ]] || fail "AWARD_LOG_FULL_VIEW true for anon (no policy for it)"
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
rc=0; q -1 -f "$dir/041_credit_awards_rollback.sql" > "$tmp/out" 2>&1 || rc=$?
[[ $rc != 0 && $(q -c "select to_regclass('public.oma_credit_awards') is not null") == t ]] || fail "041 rollback ran without confirm_exported (rc $rc)"
rc=0; q -1 -v confirm_exported=0 -f "$dir/041_credit_awards_rollback.sql" > "$tmp/out" 2>&1 || rc=$?
[[ $rc != 0 && $(q -c "select to_regclass('public.oma_credit_awards') is not null") == t ]] || fail "041 rollback ran with confirm_exported=0"
rc=0; psql -XAtq -1 -d "$db" -f "$dir/041_credit_awards_rollback.sql" > "$tmp/out" 2>&1 || rc=$?   # (no ON_ERROR_STOP given)
[[ $rc != 0 && $(q -c "select to_regclass('public.oma_credit_awards') is not null") == t ]] || fail "041 rollback ran without ON_ERROR_STOP"
echo "ok: 041's rollback refuses without -v confirm_exported=1 (also =0, also without ON_ERROR_STOP): exit $rc, the log kept"
q -1 -f "$dir/042_credit_check_role_rollback.sql" >/dev/null
q -1 -f "$dir/042_credit_check_role_rollback.sql" >/dev/null
[[ $(q -c "select count(*) from pg_roles where rolname = 'oma_credit_check'") == 0 ]] || fail "042 rollback left the role"
[[ $(q -c "select count(*) from pg_policies where tablename = 'oma_credit_awards'") == 0 ]] || fail "042 rollback left the policy"
echo "ok: 042's rollback (twice) drops the policy and the role; the log is kept"
q -1 -v confirm_exported=1 -f "$dir/041_credit_awards_rollback.sql" >/dev/null
q -1 -v confirm_exported=1 -f "$dir/041_credit_awards_rollback.sql" >/dev/null
[[ $(q -c "select to_regclass('public.oma_credit_awards') is null") == t ]] || fail "rollback left the log"
[[ "$(q -c "select count(*) from oma_solutions") $(q -c "select count(*) from oma_reductions") $(q -c "select count(*) from oma_events")" \
   == "$n_sol $n_red $n_ev" ]] || fail "rollback changed an award table"
q -c "select oma_verdict2('P2', 'h4', '$REPO/pull/9', 'accepted', 'proof', 'a', 'm', 1)" >/dev/null
echo "ok: the rollback (twice) drops the log and its triggers, keeps every award, and credits still work"
echo "credit awards 041 + 042: all cases passed"
