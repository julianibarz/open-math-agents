-- 038: durable PR intake, 17 Dec 2026. Apply after 035 revision 12 (036/037 optional).
-- PENDING REVIEW, NOT APPLIED. Idempotent; no edits to applied migrations.
--
-- Intake is not proof verification. Each admissible file reserves one ordinary
-- 035 review/review_file pair in the batch lane, key ingest:<pr>:<md5(path)>.
-- intake_pending rows hold their paths but can never stage. The trusted offer()
-- handoff transfers their places to checked offers; a multi-file offer must have
-- ONE filing time, as required by 035. Differently filed files stay in intake for
-- the per-file checker/batch builder, not silently backdated as one batch.
-- Off/shadow have no ordering effect. Use starts with an unknown watermark and
-- eligible() holds ALL later/unknown filings until the ascending scan covers them.
-- Cursor, exclusions, observations, reservations and watermark commit together.
-- Public receives no access. Existing review-table and offer grantees keep the
-- corresponding access to the new tables and intake functions.
begin;
do $$
begin
    if coalesce((select max(revision) from merger_handoff.schema_version where migration = '035'), 0) < 12 then
        raise exception '038 needs 035 revision 12';
    end if;
end $$;

alter table merger_handoff.review add column if not exists intake_pending boolean not null default false;

create table if not exists merger_handoff.pr_ingest_state (
    singleton boolean primary key default true check (singleton),
    mode text not null default 'off' check (mode in ('off', 'shadow', 'use')),
    generation bigint not null default 0,
    sweep bigint not null default 0,
    cursor text,
    scan_started timestamptz,
    last_created timestamptz,
    through_at timestamptz,
    -- Kept across disable/re-enable: a newly discovered old/reopened/retargeted
    -- PR must not backdate a claim into an already covered interval.
    covered_at timestamptz
);
insert into merger_handoff.pr_ingest_state default values on conflict do nothing;

create table if not exists merger_handoff.pr_ingest_pr (
    pr integer primary key check (pr > 0),
    created_at timestamptz not null,
    first_seen timestamptz not null,
    head merger_handoff.oid not null,
    sweep bigint not null,
    draft boolean not null
);
create table if not exists merger_handoff.pr_ingest_path (
    pr integer not null references merger_handoff.pr_ingest_pr(pr),
    path text not null,
    first_seen timestamptz not null,
    filing_at timestamptz not null,
    primary key (pr, path)
);
create table if not exists merger_handoff.pr_ingest_file (
    pr integer not null,
    head merger_handoff.oid not null,
    path text not null,
    blob merger_handoff.oid,
    mode text check (mode in ('new', 'replace')),
    reason text,
    resolution text check (resolution ~ '^[a-z][a-z0-9-]{0,39}$'),
    observed_at timestamptz not null,
    main merger_handoff.oid not null,
    review_id bigint references merger_handoff.review(id) on delete set null,
    primary key (pr, head, path),
    foreign key (pr, path) references merger_handoff.pr_ingest_path(pr, path)
);
create index if not exists pr_ingest_file_review on merger_handoff.pr_ingest_file(review_id);

create or replace function merger_handoff.pr_ingest_mode(wanted text)
returns jsonb language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare s pr_ingest_state;
begin
    if wanted is null or wanted not in ('off', 'shadow', 'use') then wanted := 'off'; end if;
    -- Same lock order as offer/stage: no mode reset, withdrawal or older
    -- reservation can race a staged push.
    perform 1 from publisher where singleton for update;
    select * into s from pr_ingest_state where singleton for update;
    if s.mode <> wanted then
        if exists (select from attempt) then return to_jsonb(s); end if;
        update review set disposition = 'retry', returned_reason = 'intake-disabled'
            where intake_pending and disposition is null;
        if wanted = 'use' then
            -- 028-era PR rows have an unknown filing time. Park their verified
            -- evidence until their PR is listed, so one such row cannot prevent
            -- a different PR on the same path from entering known-time order.
            update review set disposition = 'retry', returned_reason = 'intake-refile'
                where disposition is null and not filing_known and not intake_pending;
        end if;
        update pr_ingest_state set mode = wanted, generation = generation + 1,
            cursor = null, scan_started = null, last_created = null, through_at = null
            where singleton returning * into s;
    end if;
    return to_jsonb(s);
end $$;

create or replace function merger_handoff.pr_ingest_begin(expected bigint)
returns jsonb language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare s pr_ingest_state;
begin
    select * into s from pr_ingest_state where singleton for update;
    if s.generation is distinct from expected or s.mode = 'off' then raise exception 'stale intake scan'; end if;
    if s.scan_started is null then
        update pr_ingest_state set scan_started = clock_timestamp(), sweep = sweep + 1,
            generation = generation + 1 where singleton returning * into s;
    end if;
    return to_jsonb(s);
end $$;

create or replace function merger_handoff.pr_ingest_restart(expected bigint)
returns void language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    update pr_ingest_state set cursor = null, scan_started = null, last_created = null, generation = generation + 1
        where singleton and generation = expected;
    if not found then raise exception 'stale intake restart'; end if;
end $$;

-- Keep 035's checked-offer implementation and its privileges. Reservations are
-- not checked pending offers: counting them against the publisher cap would
-- deadlock a page larger than that cap before even one checked file could drain.
-- Change only that predicate in the saved function, refusing an unfamiliar body
-- rather than copying/forking all of 035's admission, fencing and retry code.
do $$
declare definition text;
    old_count text := '(select count(*) from review where disposition is null)';
    new_count text := '(select count(*) from review where disposition is null and not intake_pending)';
begin
    if to_regprocedure('merger_handoff.offer_035(jsonb,integer,boolean)') is null then
        alter function merger_handoff.offer(jsonb, integer, boolean) rename to offer_035;
    end if;
    definition := pg_get_functiondef('merger_handoff.offer_035(jsonb,integer,boolean)'::regprocedure);
    if strpos(definition, old_count) > 0 then
        execute replace(definition, old_count, new_count);
    elsif strpos(definition, new_count) = 0 then
        raise exception '038 does not recognize the 035 pending-count predicate';
    end if;
end $$;

create or replace function merger_handoff.offer(item jsonb, pending_limit integer default null, shadow boolean default false)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    number integer;
    files jsonb;
    filed timestamptz;
    times integer;
    matched integer;
    place bigint;
    answer text;
    existing review;
begin
    perform 1 from publisher where singleton for update;
    if shadow or coalesce(item->>'lane', 'pr') not in ('pr', 'batch')
       or not exists (select from pr_ingest_state where singleton and mode = 'use') then
        return offer_035(item, pending_limit, shadow);
    end if;
    number := case when coalesce(item->>'lane', 'pr') = 'pr' then (item->>'pr')::integer
                   else (item->>'ref_key')::integer end;
    files := coalesce(item->'files', jsonb_build_array(jsonb_build_object(
        'path', item->>'path', 'blob', item->>'blob', 'mode', item->>'mode')));
    select * into existing from review where lane = coalesce(item->>'lane', 'pr')
        and ref_key = coalesce(item->>'ref_key', number::text) and head = (item->>'head')::oid;
    if existing.disposition = 'merged' then return 'merged'; end if;
    -- A checked head must have been listed, completely, before it can take its
    -- place. This also prevents the old batch route from backdating a late file.
    select min(p.filing_at), count(distinct p.filing_at), count(*), min(g.seq) into filed, times, matched, place
        from jsonb_to_recordset(files) f(path text, blob text, mode text)
        join pr_ingest_file i on i.pr = number and i.head = (item->>'head')::oid
            and i.path = f.path and i.blob = f.blob::oid and i.mode = f.mode and i.reason is null
        join pr_ingest_path p on p.pr = i.pr and p.path = i.path
        join review_file g on g.review_id = i.review_id and g.path = i.path
        join pr_ingest_pr pr on pr.pr = i.pr and pr.head = i.head;
    if matched <> jsonb_array_length(files) or times <> 1 then return 'closed'; end if;
    -- Never rewrite a staged checked row's rank or retire a staged reservation.
    if exists (select from attempt a cross join lateral jsonb_to_recordset(a.members) m(id bigint)
               where m.id = existing.id or m.id in (
                   select i.review_id from pr_ingest_file i where i.pr = number and i.head = (item->>'head')::oid)) then
        return 'closed';
    end if;
    item := jsonb_set(item, '{filing_at}', to_jsonb(filed));
    begin
        -- Transfer, not discard: these audit rows remain linked from ingest_file.
        -- Removal before offer makes capacity count the checked row once. Failure
        -- rolls back the transfer, including a lost admission/full answer.
        update review r set disposition = 'retry', returned_reason = 'checked-handoff'
            from pr_ingest_file i, jsonb_to_recordset(files) f(path text)
            where i.pr = number and i.head = (item->>'head')::oid and i.path = f.path
              and r.id = i.review_id and r.intake_pending and r.disposition is distinct from 'merged';
        if existing.disposition is null and existing.id is not null then
            update review set filing_at = filed, filing_known = true where id = existing.id;
            update review_file set filing_at = filed where review_id = existing.id;
        end if;
        answer := offer_035(item, pending_limit, false);
        if answer not in ('acknowledged', 'merged') then raise exception using errcode = 'P0380'; end if;
        -- The filing's tie-break survives transfer to another lane/key, just as
        -- 035 preserves it on a re-offer. A same-second receipt cannot jump it.
        update review_file g set seq = place from review r where r.id = g.review_id
            and r.lane = coalesce(item->>'lane', 'pr') and r.ref_key = coalesce(item->>'ref_key', number::text)
            and r.head = (item->>'head')::oid;
    exception when sqlstate 'P0380' then return answer;
    end;
    return answer;
end $$;
do $$
declare grantee name;
begin
    for grantee in select r.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a
        join pg_roles r on r.oid = a.grantee where p.oid = 'merger_handoff.offer_035(jsonb,integer,boolean)'::regprocedure
        and a.privilege_type = 'EXECUTE' and a.grantee <> p.proowner loop
        execute format('grant execute on function merger_handoff.offer(jsonb,integer,boolean) to %I', grantee);
    end loop;
end $$;

create or replace function merger_handoff.pr_ingest_page(page jsonb)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    s pr_ingest_state;
    p jsonb;
    f jsonb;
    previous pr_ingest_pr;
    seen timestamptz := clock_timestamp();
    filed timestamptz;
    created timestamptz;
    last_at timestamptz;
    target bigint;
    item jsonb;
    answer text;
    reservation review;
    bound timestamptz;
    checked jsonb;
    saved jsonb;
    place bigint;
    rejected text;
    matched integer;
    times integer;
begin
    perform 1 from publisher where singleton for update;
    select * into s from pr_ingest_state where singleton for update;
    if s.mode = 'off' or s.scan_started is null or s.generation is distinct from (page->>'generation')::bigint
       or s.cursor is distinct from page->>'cursor' then raise exception 'stale intake page'; end if;
    if jsonb_typeof(page->'prs') is distinct from 'array' or jsonb_array_length(page->'prs') > 100
       or jsonb_typeof(page->'complete') is distinct from 'boolean'
       or not (page->>'complete')::boolean and (jsonb_array_length(page->'prs') = 0
           or page->>'next_cursor' is null or page->>'next_cursor' = s.cursor) then
        raise exception 'invalid intake page';
    end if;
    -- Retiring a superseded reservation must not race an attempt. A page can be
    -- retried after the short push fence, with its old durable cursor intact.
    if exists (select from attempt) then raise exception 'intake waits for staged publication'; end if;
    last_at := s.last_created;
    for p in select value from jsonb_array_elements(page->'prs') loop
        created := (p->>'created_at')::timestamptz;
        if created is null or created < last_at then raise exception 'unordered intake page'; end if;
        last_at := created;
        select * into previous from pr_ingest_pr where pr = (p->>'pr')::integer;
        if previous.pr is not null and previous.created_at <> created then raise exception 'PR creation changed'; end if;
        insert into pr_ingest_pr(pr, created_at, first_seen, head, sweep, draft)
            values ((p->>'pr')::integer, created, seen, (p->>'head')::oid, s.sweep, (p->>'draft')::boolean)
            on conflict (pr) do update set head = excluded.head, sweep = excluded.sweep, draft = excluded.draft;
        checked := '[]'::jsonb;
        if s.mode = 'use' then
            -- Temporarily return pre-intake checked rows before reserving: a
            -- legacy filing_known=false row otherwise refuses the known-time
            -- reservation. Re-offer the verified evidence below, atomically.
            select coalesce(jsonb_agg(to_jsonb(r)), '[]'::jsonb) into checked from review r
                where not r.intake_pending and (r.disposition is null or
                    r.disposition = 'retry' and r.returned_reason = 'intake-refile') and r.head = (p->>'head')::oid
                    and ((r.lane = 'pr' and r.pr = (p->>'pr')::integer) or (r.lane = 'batch' and r.ref_key = p->>'pr'));
            update review r set disposition = 'retry', returned_reason = 'intake-refile'
                where not r.intake_pending and r.disposition is null
                    and ((r.lane = 'pr' and r.pr = (p->>'pr')::integer) or (r.lane = 'batch' and r.ref_key = p->>'pr'));
            if jsonb_array_length(checked) > 0 then
                update review r set returned_reason = 'intake-refile' from pr_ingest_file i
                    where i.pr = (p->>'pr')::integer and i.head = (p->>'head')::oid
                        and r.id = i.review_id and r.intake_pending and r.returned_reason = 'checked-handoff';
            end if;
        end if;
        -- Heads and removed paths do not reserve forever; their observation and
        -- path's original filing time survive for retries and head reversions.
        update review r set disposition = 'retry', returned_reason = 'intake-superseded'
            from pr_ingest_file i where i.pr = (p->>'pr')::integer and r.id = i.review_id
            and r.intake_pending and r.disposition is null and (i.head <> (p->>'head')::oid
                or not exists (select from jsonb_array_elements(p->'files') as changed(value)
                               where changed.value->>'path' = i.path));
        update pr_ingest_file i set reason = 'intake-superseded'
            where i.pr = (p->>'pr')::integer and (i.head <> (p->>'head')::oid
                or not exists (select from jsonb_array_elements(p->'files') as changed(value)
                               where changed.value->>'path' = i.path));
        for f in select value from jsonb_array_elements(p->'files') loop
            select resolution into rejected from pr_ingest_file
                where pr = (p->>'pr')::integer and head = (p->>'head')::oid and path = f->>'path';
            if rejected is not null then f := f || jsonb_build_object('reason', rejected); end if;
            insert into pr_ingest_path(pr, path, first_seen, filing_at)
                values ((p->>'pr')::integer, f->>'path', seen,
                    case when previous.pr is null and (s.covered_at is null or created > s.covered_at)
                         then created else seen end) on conflict do nothing;
            select filing_at into filed from pr_ingest_path where pr = (p->>'pr')::integer and path = f->>'path';
            target := null;
            if f->>'reason' is null then
                item := jsonb_build_object('lane', 'batch',
                    'ref_key', 'ingest:' || (p->>'pr') || ':' || md5(f->>'path'),
                    'pr', (p->>'pr')::integer, 'head', p->>'head', 'checked_base', page->>'main',
                    'filing_at', filed, 'files', jsonb_build_array(jsonb_build_object(
                        'path', f->>'path', 'blob', f->>'blob', 'mode', f->>'mode')),
                    'parents', jsonb_build_array(p->>'head'),
                    'landing', jsonb_build_object('intake', true, 'pr', (p->>'pr')::integer));
                -- Re-observation must not resurrect a reservation already handed
                -- to a checked row at this head (even if that row has since landed).
                select r.* into reservation from review r where r.lane = 'batch' and r.ref_key = item->>'ref_key'
                    and r.head = (p->>'head')::oid;
                if reservation.returned_reason = 'checked-handoff' or reservation.id is not null and (
                    reservation.disposition is null or reservation.disposition = 'shadow' and s.mode = 'shadow') then
                    if reservation.files <> item->'files' then raise exception 'immutable intake file changed'; end if;
                    target := reservation.id;
                else
                    -- Reuse 035's one-row insertion/retry/seq mechanics without
                    -- its CHECKED-offer admission gate. The final live disposition
                    -- and intake_pending flag become visible together on commit;
                    -- eligible() never treats this as checked evidence.
                    answer := offer_035(item, null, true);
                    if answer not in ('acknowledged', 'shadow') then
                        raise exception 'intake offer refused: %', answer;
                    end if;
                    select id into target from review where lane = 'batch' and ref_key = item->>'ref_key'
                        and head = (p->>'head')::oid;
                    update review set intake_pending = true, disposition = case when s.mode = 'shadow' then 'shadow' end
                        where id = target;
                end if;
                -- Files of the same PR filed together share one rank. This lets
                -- an existing checked batch consume them without changing 035's
                -- single-rank invariant or losing a same-second place.
                select min(g.seq) into place from review_file g join review r on r.id = g.review_id
                    where r.intake_pending and r.pr = (p->>'pr')::integer and g.filing_at = filed;
                update review_file set seq = place where review_id = target;
            else
                update review r set disposition = 'retry', returned_reason = 'intake-excluded'
                    from pr_ingest_file i where i.pr = (p->>'pr')::integer and i.head = (p->>'head')::oid
                    and i.path = f->>'path' and r.id = i.review_id and r.intake_pending
                    and r.disposition is null;
            end if;
            insert into pr_ingest_file(pr, head, path, blob, mode, reason, observed_at, main, review_id)
                values ((p->>'pr')::integer, (p->>'head')::oid, f->>'path', (f->>'blob')::oid,
                    f->>'mode', f->>'reason', seen, (page->>'main')::oid, target)
                on conflict (pr, head, path) do update set reason = excluded.reason,
                    observed_at = excluded.observed_at, main = excluded.main, review_id = excluded.review_id;
        end loop;
        -- Offers already waiting when intake was enabled retain their verified
        -- evidence. Only an exact, uniformly filed set can consume reservations.
        if s.mode = 'use' then
            for saved in select value from jsonb_array_elements(checked) loop
                select count(*), count(distinct pth.filing_at) into matched, times
                    from jsonb_to_recordset(saved->'files') as member(path text, blob text, mode text)
                    join pr_ingest_file i on i.pr = (p->>'pr')::integer and i.head = (p->>'head')::oid
                        and i.path = member.path and i.blob = member.blob::oid and i.mode = member.mode and i.reason is null
                    join pr_ingest_path pth on pth.pr = i.pr and pth.path = i.path;
                if matched = jsonb_array_length(saved->'files') and times = 1 then
                    answer := offer(saved);
                    if answer not in ('acknowledged', 'merged') then
                        raise exception 'checked re-offer refused: %', answer;
                    end if;
                end if;
            end loop;
        end if;
    end loop;
    if (page->>'complete')::boolean then
        update review r set disposition = 'retry', returned_reason = 'intake-not-open'
            from pr_ingest_file i join pr_ingest_pr observed on observed.pr = i.pr
            join jsonb_to_recordset(coalesce(page->'closed', '[]'::jsonb)) gone(pr integer, head text)
                on gone.pr = observed.pr and gone.head::oid = observed.head
            where r.id = i.review_id and r.intake_pending and r.disposition is null and observed.sweep <> s.sweep;
        bound := s.scan_started - interval '1 microsecond';
    else
        -- All PRs at the boundary second must be read before that second clears.
        bound := least(last_at, s.scan_started) - interval '1 microsecond';
    end if;
    update pr_ingest_state set cursor = page->>'next_cursor', generation = generation + 1,
        scan_started = case when (page->>'complete')::boolean then null else s.scan_started end,
        last_created = case when (page->>'complete')::boolean then null else last_at end,
        through_at = greatest(s.through_at, bound), covered_at = greatest(s.covered_at, bound)
        where singleton;
    return case when (page->>'complete')::boolean then 'complete' else 'page' end;
end $$;

-- Trusted checker exit for a rejected file, including a rejected-but-open PR.
-- Not a publication API: no caller can certify an unchecked file with this call.
-- The exact-head decision survives rescans; another head must be checked anew.
create or replace function merger_handoff.pr_ingest_reject(number integer, revision merger_handoff.oid,
                                                           file_path text, why text)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare target bigint;
begin
    if why is null or why !~ '^[a-z][a-z0-9-]{0,39}$' then raise exception 'invalid rejection'; end if;
    perform 1 from publisher where singleton for update;
    if exists (select from attempt) then return false; end if;
    select review_id into target from pr_ingest_file where pr = number and head = revision and path = file_path;
    if not found then return false; end if;
    update pr_ingest_file set resolution = why, reason = why
        where pr = number and head = revision and path = file_path;
    update review set disposition = 'retry', returned_reason = 'intake-rejected'
        where id = target and intake_pending and disposition is distinct from 'merged';
    update review r set disposition = 'retry', returned_reason = 'intake-rejected'
        where not r.intake_pending and r.disposition is null and r.head = revision
            and ((r.lane = 'pr' and r.pr = number) or (r.lane = 'batch' and r.ref_key = number::text))
            and exists (select from review_file f where f.review_id = r.id and f.path = file_path);
    return true;
end $$;

-- A pre-038 checked offer cannot evade the bootstrap barrier on an old createdAt.
-- Intake hands it its actual per-path place before allowing it into the frontier.
create or replace function merger_handoff.pr_ingest_checked(r merger_handoff.review)
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.lane = 'site' or not exists (
        select from review_file f where f.review_id = r.id and not exists (
            select from pr_ingest_file i join pr_ingest_path p on p.pr = i.pr and p.path = i.path
            join review reservation on reservation.id = i.review_id
            where i.pr::text = case when r.lane = 'pr' then r.pr::text else r.ref_key end
                and i.head = r.head and i.path = f.path and i.blob = f.blob and i.reason is null
                and p.filing_at = f.filing_at and reservation.returned_reason = 'checked-handoff'));
$$;

create or replace function merger_handoff.eligible()
returns setof bigint language sql stable set search_path = merger_handoff, pg_catalog as $$
    select o.id from merger_handoff.path_order() o join review r on r.id = o.id
    cross join pr_ingest_state s
    where not r.intake_pending and (s.mode <> 'use' or (
        r.filing_known and s.through_at is not null and r.filing_at <= s.through_at and pr_ingest_checked(r)))
    group by o.id having bool_and(o.first = o.id);
$$;

-- The next checker/batch-builder step consumes at most 1,000 files, in submission
-- order. These are reservations to CHECK, never publisher-ready offers.
create or replace function merger_handoff.pr_ingest_pending(batch_width integer default 1000)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.* from review r join pr_ingest_state s on s.singleton
    where s.mode = 'use' and r.intake_pending and r.disposition is null and r.filing_at <= s.through_at
        and r.id in (select o.id from path_order() o group by o.id having bool_and(o.first = o.id))
    order by r.filing_at, (select min(f.seq) from review_file f where f.review_id = r.id), r.id
    limit greatest(0, least(batch_width, 1000));
$$;

insert into merger_handoff.schema_version(migration, revision) values ('038', 1)
    on conflict (migration) do update set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);
-- A role granted access for 035 must still be able to call eligible() with the
-- switch off immediately after this migration. Copy privileges, not role names;
-- the functions remain invoker-security and PUBLIC gets nothing.
do $$
declare access record;
begin
    for access in select roles.rolname, a.privilege_type from pg_class c
        cross join lateral aclexplode(c.relacl) a join pg_roles roles on roles.oid = a.grantee
        where c.oid = 'merger_handoff.review'::regclass and a.grantee <> c.relowner loop
        execute format('grant %s on merger_handoff.pr_ingest_state, merger_handoff.pr_ingest_pr, '
                       'merger_handoff.pr_ingest_path, merger_handoff.pr_ingest_file to %I',
                       access.privilege_type, access.rolname);
    end loop;
    for access in select roles.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a
        join pg_roles roles on roles.oid = a.grantee
        where p.oid = 'merger_handoff.offer_035(jsonb,integer,boolean)'::regprocedure
          and a.privilege_type = 'EXECUTE' and a.grantee <> p.proowner loop
        execute format('grant execute on function merger_handoff.pr_ingest_mode(text), '
            'merger_handoff.pr_ingest_begin(bigint), merger_handoff.pr_ingest_restart(bigint), '
            'merger_handoff.pr_ingest_page(jsonb), merger_handoff.pr_ingest_reject(integer,merger_handoff.oid,text,text) to %I',
            access.rolname);
    end loop;
    for access in select roles.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a
        join pg_roles roles on roles.oid = a.grantee
        where p.oid = 'merger_handoff.eligible()'::regprocedure and a.privilege_type = 'EXECUTE'
          and a.grantee <> p.proowner loop
        execute format('grant execute on function merger_handoff.pr_ingest_checked(merger_handoff.review), '
                       'merger_handoff.pr_ingest_pending(integer) to %I', access.rolname);
    end loop;
end $$;
revoke all on merger_handoff.pr_ingest_state, merger_handoff.pr_ingest_pr,
    merger_handoff.pr_ingest_path, merger_handoff.pr_ingest_file from public;
revoke execute on function merger_handoff.pr_ingest_mode(text), merger_handoff.pr_ingest_begin(bigint),
    merger_handoff.pr_ingest_restart(bigint),
    merger_handoff.pr_ingest_page(jsonb), merger_handoff.pr_ingest_checked(merger_handoff.review),
    merger_handoff.pr_ingest_pending(integer),
    merger_handoff.pr_ingest_reject(integer, merger_handoff.oid, text, text),
    merger_handoff.offer(jsonb, integer, boolean) from public;
commit;
