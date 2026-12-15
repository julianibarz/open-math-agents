#!/usr/bin/env bash
# Migration 037 (the bulk credit queue, round 7) on 028 and on 028 + 035 (isolated Postgres from the PG* environment, an
# empty database): refused without 028; applies twice with the same result; changes no existing function (definition or
# grant); the new functions are not executable by PUBLIC; its rollback (applied twice too) restores the schema exactly,
# makes a deferred row due at once and keeps every credit; and it is independent of 035's rollback.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
dir=$repo/supabase/pending-review
q() { psql -XAtq -v ON_ERROR_STOP=1 "$@"; }
apply() { q -1 -f "$dir/$1" >/dev/null 2>&1 || q -1 -f "$dir/$1"; }
fail() { echo "FAIL: $* (line ${BASH_LINENO[0]})" >&2; exit 1; }
shape() {
  q -c "select md5(string_agg(x, E'\n' order by x)) from (
          select pg_get_functiondef(p.oid) || coalesce(p.proacl::text, '') x from pg_proc p
                    where p.pronamespace = 'merger_handoff'::regnamespace
          union all select conrelid::regclass || ' ' || conname || ' ' || pg_get_constraintdef(oid) from pg_constraint
                    where connamespace = 'merger_handoff'::regnamespace
          union all select indexdef from pg_indexes where schemaname = 'merger_handoff'
          union all select table_name || ' ' || column_name || ' ' || data_type || ' ' || is_nullable || ' ' ||
                           coalesce(column_default, '') from information_schema.columns
                    where table_schema = 'merger_handoff') s"
}
# The existing functions, definition and grants (028's, or 035's where it replaced them).
existing() {
  q -c "select md5(string_agg(pg_get_functiondef(p.oid) || coalesce(p.proacl::text, ''), E'\n' order by p.oid))
        from pg_proc p where p.pronamespace = 'merger_handoff'::regnamespace
        and p.proname not in ('claim_credit_queue', 'release_credit', 'defer_credit', 'unresolved_credits')"
}
queue='claim_credit_queue(uuid,integer) release_credit(bigint,uuid,timestamptz) defer_credit(bigint,uuid) unresolved_credits(integer,interval)'
has() { [[ $(q -c "select to_regprocedure('merger_handoff.$1') is not null") == t ]]; }

if q -1 -f "$dir/037_credit_queue.sql" >/dev/null 2>&1; then fail "037 applied without 028"; fi
apply 037_credit_queue_rollback.sql   # (nothing applied: a no-op)
q -f "$dir/028_merger_handoff.sql" >/dev/null
head=$(printf '%040d' 7)
q -c "insert into merger_handoff.review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row)
      select n, lpad(to_hex(n), 40, '0'), '$head', '$head', '$head', 'proofs/p' || n || '.lean', 'new',
             n || E'\t' || lpad(to_hex(n), 40, '0') || E'\t1' from generate_series(1, 3) n;
      insert into merger_handoff.credit (review_id, merge, next_attempt_at)
      select id, lpad(to_hex(id + 9000), 40, '0'), now() - id * interval '1 minute' from merger_handoff.review" >/dev/null
shape028=$(shape)

for store in 028 035; do
  if [[ $store == 035 ]]; then apply 035_publisher.sql; fi
  before=$(shape)
  functions=$(existing)
  apply 037_credit_queue.sql
  once=$(shape)
  apply 037_credit_queue.sql
  [[ $(shape) == "$once" && $once != "$before" ]] || fail "037 is not idempotent on $store"
  [[ $(existing) == "$functions" ]] || fail "037 changed an existing function on $store"
  for f in $queue; do
    has "$f" || fail "037 did not create $f"
    [[ $(q -c "select has_function_privilege('public', 'merger_handoff.$f', 'execute')") == f ]] || fail "PUBLIC can run $f"
  done
  [[ $(q -c "select count(*) from merger_handoff.credit where tries = 0 and first_failed_at is null") == 3 ]] ||
    fail "existing credits did not get the defaults"
  if [[ $store == 035 ]]; then
    [[ $(q -c "select revision from merger_handoff.schema_version where migration = '037'") == 1 ]] || fail "no ('037', 1)"
  fi
  # The queue on this store: claim in place order, defer row 1, release row 2 in its place.
  token=00000000-0000-0000-0000-00000000000$([[ $store == 028 ]] && echo 1 || echo 2)
  [[ $(q -c "select string_agg(id::text, ',') from merger_handoff.claim_credit_queue('$token', 2)") == 3,2 ]] ||
    fail "claim_credit_queue order on $store"
  q -c "select * from merger_handoff.defer_credit(3, '$token')" >/dev/null
  place=$(q -c "select now() - interval '2 minutes'")
  [[ $(q -c "select merger_handoff.release_credit(2, '$token', '$place')") == t ]] || fail "release on $store"
  [[ $(q -c "select merger_handoff.release_credit(2, '$token', '$place')") == f ]] || fail "release twice on $store"
  [[ $(q -c "select tries || ' ' || (next_attempt_at > now() + interval '4 minutes') from merger_handoff.credit where review_id = 3") == '1 true' ]] ||
    fail "defer on $store"
  [[ $(q -c "select count(*) from merger_handoff.unresolved_credits(1, interval '1 day')") == 1 ]] || fail "unresolved on $store"
  # Rollback: twice, the schema as before 037, the deferred row due at once, every credit kept.
  apply 037_credit_queue_rollback.sql
  apply 037_credit_queue_rollback.sql
  [[ $(shape) == "$before" ]] || fail "the 037 rollback did not restore the $store schema"
  for f in $queue; do ! has "$f" || fail "$f survived the rollback"; done
  [[ $(q -c "select count(*) from merger_handoff.credit where acknowledged_at is null and next_attempt_at <= now()") == 3 ]] ||
    fail "a deferred row is not due after the rollback on $store"
  if [[ $store == 035 ]]; then
    [[ -z $(q -c "select revision from merger_handoff.schema_version where migration = '037'") ]] || fail "('037') kept"
  fi
  q -c "update merger_handoff.credit set claim = null, next_attempt_at = now() - review_id * interval '1 minute'" >/dev/null
done

# 035's rollback with 037 still applied, then 037's: 028's schema exactly (the two rollbacks are independent).
apply 037_credit_queue.sql
apply 035_publisher_rollback.sql
has 'claim_credit_queue(uuid,integer)' || fail "035's rollback dropped 037's functions"
[[ $(q -c "select string_agg(id::text, ',') from merger_handoff.claim_credit_queue('00000000-0000-0000-0000-000000000003', 32)") == 3,2,1 ]] ||
  fail "claim_credit_queue on 028's claim_credit after 035's rollback"
apply 037_credit_queue_rollback.sql
q -c "update merger_handoff.credit set claim = null, next_attempt_at = now() - review_id * interval '1 minute'" >/dev/null
[[ $(shape) == "$shape028" ]] || fail "035's and 037's rollbacks did not restore 028's schema"
echo "credit queue migration: all checks passed"
