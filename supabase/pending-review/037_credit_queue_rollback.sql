-- Rollback of 037_credit_queue.sql. PENDING REVIEW, NOT APPLIED. Run in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent. Drops the four functions, the index and the two columns 037 added, and
-- removes the ('037', 1) schema_version row; nothing else is touched (028's and 035's functions were never changed).
-- Order: first unset OMA_CREDIT_BATCH on the merger (or leave it: writer_credit.py checks for the four functions every
-- pass and, without them, runs the per-row path). A row the bulk path deferred (next_attempt_at up to 6 h ahead) is
-- made due at once, as a failed row is after its 5-minute lease in the per-row path; its failed tries are dropped with
-- the column. Unacknowledged credits are kept, so nothing owed is lost. Independent of 035's and 036's rollbacks: it
-- can run before or after them.
begin;
do $$
begin
    if to_regclass('merger_handoff.credit') is null then
        return;  -- 028 is not applied: nothing of 037 can be there.
    end if;
    if exists (select from information_schema.columns where table_schema = 'merger_handoff' and table_name = 'credit'
               and column_name = 'tries') then
        update merger_handoff.credit set next_attempt_at = least(next_attempt_at, clock_timestamp())
        where acknowledged_at is null and claim is null and tries > 0;
    end if;
    if to_regclass('merger_handoff.schema_version') is not null then
        delete from merger_handoff.schema_version where migration = '037';
    end if;
end
$$;
drop function if exists merger_handoff.claim_credit_queue(uuid, integer);
drop function if exists merger_handoff.release_credit(bigint, uuid, timestamptz);
drop function if exists merger_handoff.defer_credit(bigint, uuid);
drop function if exists merger_handoff.unresolved_credits(integer, interval);
drop index if exists merger_handoff.credit_failing;
alter table if exists merger_handoff.credit drop column if exists tries, drop column if exists first_failed_at;
commit;
