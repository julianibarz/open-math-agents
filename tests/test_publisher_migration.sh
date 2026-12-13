#!/usr/bin/env bash
# Migration 034 on top of 028 (isolated Postgres from the PG* environment, an empty database): applies twice with the
# same result, back-fills a 028 row as lane 'pr', and its rollback restores 028's schema exactly (applied twice too).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
q() { psql -XAtq -v ON_ERROR_STOP=1 "$@"; }
apply() { q -1 -f "$repo/supabase/pending-review/$1" >/dev/null 2>&1 || q -1 -f "$repo/supabase/pending-review/$1"; }
shape() {
  q -c "select md5(string_agg(x, E'\n' order by x)) from (
          select pg_get_functiondef(p.oid) x from pg_proc p where p.pronamespace = 'merger_handoff'::regnamespace
          union all select conrelid::regclass || ' ' || conname || ' ' || pg_get_constraintdef(oid) from pg_constraint
                    where connamespace = 'merger_handoff'::regnamespace
          union all select indexdef from pg_indexes where schemaname = 'merger_handoff'
          union all select table_name || ' ' || column_name || ' ' || data_type || ' ' || is_nullable || ' ' ||
                           coalesce(column_default, '') from information_schema.columns
                    where table_schema = 'merger_handoff') s"
}
q -f "$repo/supabase/pending-review/028_merger_handoff.sql" >/dev/null
head=$(printf '%040d' 7)
q -c "insert into merger_handoff.review (pr, head, checked_base, policy_tree, blob, path, mode, queue_row)
      values (19, '$head', '$head', '$head', '$head', 'proofs/a.lean', 'new', E'50\t$head\t1')" >/dev/null
before=$(shape)
apply 034_publisher.sql
once=$(shape)
apply 034_publisher.sql
[[ $(shape) == "$once" && $once != "$before" ]]
[[ $(q -c "select lane || ' ' || ref_key || ' ' || extract(epoch from filing_at)::int || ' ' || parents[1]
           || ' ' || (files->0->>'path') from merger_handoff.review") == "pr 19 19 $head proofs/a.lean" ]]
[[ $(q -c "select path from merger_handoff.review_file") == proofs/a.lean ]]
[[ $(q -c "select pending || ' ' || stage_members || ' ' || credit_stop || ' ' || credit_claim_batch
           from merger_handoff.publisher_limits") == '20000 500 5000 500' ]]
# Batch and site rows must be drained before a rollback; shadow rows are simply dropped.
q -c "select merger_handoff.offer(jsonb_build_object('lane', 'site', 'ref_key', 'c1', 'head', '$head',
        'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
        'files', jsonb_build_array(jsonb_build_object('path', 'proofs/s.lean', 'blob', '$head', 'mode', 'new'))),
        null, true)" >/dev/null
q -c "select merger_handoff.admission(now() + interval '1 minute')" >/dev/null
q -c "select merger_handoff.offer(jsonb_build_object('lane', 'batch', 'ref_key', '5', 'head', '$head',
        'checked_base', '$head', 'filing_at', '2026-12-13T10:00:00Z',
        'files', jsonb_build_array(jsonb_build_object('path', 'proofs/b.lean', 'blob', '$head', 'mode', 'new'))))" >/dev/null
! q -1 -f "$repo/supabase/pending-review/034_publisher_rollback.sql" >/dev/null 2>&1
q -c "delete from merger_handoff.review where lane = 'batch'" >/dev/null
apply 034_publisher_rollback.sql
apply 034_publisher_rollback.sql
[[ $(shape) == "$before" ]]
[[ $(q -c "select count(*) || ' ' || min(pr) from merger_handoff.review") == '1 19' ]]
apply 034_publisher.sql
[[ $(shape) == "$once" ]]
echo 'Migration 034 is idempotent, back-fills 028 rows, and its rollback restores 028 exactly.'
