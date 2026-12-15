-- 037_credit_queue.sql (Phase C, C1b round 7). PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Additive only: two columns, one partial index and four new functions;
-- no existing function, default or grant is changed. Rollback: 037_credit_queue_rollback.sql.
--
-- What: the bulk credit path's retry order (tools/writer_credit.py with OMA_CREDIT_BATCH=1) kept in the store, where it
-- survives a handover, instead of in a state file of the merger's root (round 6's credit-read-state.json, removed).
--   credit.tries, credit.first_failed_at: failed tries of a PR-lane credit in the bulk path, for its alert.
--   claim_credit_queue(token, n): claim_credit(token, n) itself (the same rows, lane, cap and 5-minute lease), returned
--     in queue order (place, id), each row with its place (its next_attempt_at before this claim) and its tries.
--   release_credit(id, token, place): a claimed row this pass did not start (not prepared, or prepared and not sent) is
--     due again at once and keeps its place (next_attempt_at := least(place, now)).
--   defer_credit(id, token): a row that was tried and failed goes behind: next_attempt_at := now + least(5 min x
--     2^tries, 6 h) (the first failure waits 5 minutes, the lease it waited before), tries + 1, first_failed_at kept.
--   unresolved_credits(min_tries, older_than): the unacknowledged rows with min_tries failed tries or more, or whose
--     first failure is older than older_than (writer_credit.py: 6, 24 h; its ALERT and credit-unresolved list).
-- Rows are never dropped: a deferred row is claimed again when it is due, at most 6 hours later.
--
-- Effect with the bulk switch off: none. claim_credit, acknowledge_credit, claim_credit_lane and every other function
-- are untouched, the per-row path never calls the new ones, and the new columns have defaults (tries 0, no failure), so
-- every existing insert and claim behaves as before. With the switch on, writer_credit.py uses the queue only when all
-- four functions exist; on a store without 037 it runs the per-row path (the switch-off behaviour) and says so.
--
-- Why 037: 036 is taken by phasec-c1e-widen's 036_publisher_widen.sql (data only: publisher_limits). This file does not
-- depend on it and touches nothing it touches, so the two apply in either order. It is chained after 035 (applied after
-- 035 where 035 is), but uses only 028's credit and review tables and claim_credit by name, so it also applies to a
-- 028-only store, and claim_credit_queue follows whichever claim_credit is in place (028's, or 035's PR-lane claim with
-- publisher_limits.credit_claim_batch). With 035, it records ('037', 1) in schema_version.
-- After applying, re-run the grant block of docs/durable-publisher.md (grant execute on all functions): the merger role
-- needs the four new functions.
begin;

do $$
begin
    if to_regclass('merger_handoff.credit') is null then
        raise exception '037 needs migration 028 (merger_handoff.credit)';
    end if;
end
$$;

alter table merger_handoff.credit
    add column if not exists tries integer not null default 0 check (tries >= 0),
    add column if not exists first_failed_at timestamptz;

create index if not exists credit_failing on merger_handoff.credit (first_failed_at, review_id)
    where acknowledged_at is null and first_failed_at is not null;

-- The claim itself is claim_credit's (one statement): the lateral read of each claimed row runs in this statement's
-- snapshot, taken before claim_credit's update, so it sees the row's next_attempt_at before the lease: its place. A row
-- this snapshot cannot see (committed between the two) is given the claim's time.
create or replace function merger_handoff.claim_credit_queue(token uuid, batch_size integer)
returns table (id bigint, pr integer, head merger_handoff.oid, merge merger_handoff.oid, place timestamptz,
               tries integer, first_failed_at timestamptz)
language sql set search_path = merger_handoff, pg_catalog as $$
    select q.id, q.pr, q.head, q.merge, coalesce(p.next_attempt_at, statement_timestamp()), coalesce(p.tries, 0),
           p.first_failed_at
    from claim_credit(token, batch_size) q
    left join lateral (select c.next_attempt_at, c.tries, c.first_failed_at from credit c where c.review_id = q.id) p
        on true
    order by 5, 1;
$$;

create or replace function merger_handoff.release_credit(item_id bigint, token uuid, place timestamptz)
returns boolean language sql set search_path = merger_handoff, pg_catalog as $$
    with released as (
        update credit set claim = null,
            next_attempt_at = least(coalesce(place, statement_timestamp()), statement_timestamp())
        where review_id = item_id and claim = token and acknowledged_at is null
        returning review_id
    ) select exists(select from released);
$$;

create or replace function merger_handoff.defer_credit(item_id bigint, token uuid)
returns table (tries integer, first_failed_at timestamptz, next_attempt_at timestamptz)
language sql set search_path = merger_handoff, pg_catalog as $$
    update credit c set claim = null, tries = c.tries + 1,
        first_failed_at = coalesce(c.first_failed_at, statement_timestamp()),
        next_attempt_at = statement_timestamp()
                          + least(interval '5 minutes' * power(2, least(c.tries, 12)), interval '6 hours')
    where c.review_id = item_id and c.claim = token and c.acknowledged_at is null
    returning c.tries, c.first_failed_at, c.next_attempt_at;
$$;

create or replace function merger_handoff.unresolved_credits(min_tries integer, older_than interval)
returns table (id bigint, pr integer, tries integer, first_failed_at timestamptz, next_attempt_at timestamptz)
language sql stable set search_path = merger_handoff, pg_catalog as $$
    select c.review_id, r.pr, c.tries, c.first_failed_at, c.next_attempt_at
    from credit c join review r on r.id = c.review_id
    where c.acknowledged_at is null and c.first_failed_at is not null
      and (c.tries >= min_tries or c.first_failed_at <= statement_timestamp() - older_than)
    order by c.first_failed_at, c.review_id;
$$;

revoke execute on function merger_handoff.claim_credit_queue(uuid, integer) from public;
revoke execute on function merger_handoff.release_credit(bigint, uuid, timestamptz) from public;
revoke execute on function merger_handoff.defer_credit(bigint, uuid) from public;
revoke execute on function merger_handoff.unresolved_credits(integer, interval) from public;

do $$
begin
    if to_regclass('merger_handoff.schema_version') is not null then
        insert into merger_handoff.schema_version (migration, revision) values ('037', 1)
            on conflict (migration) do update
            set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
    end if;
end
$$;
commit;
