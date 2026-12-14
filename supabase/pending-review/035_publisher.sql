-- 035: one durable decision store for every publication lane (Phase B, PB1).
-- PENDING REVIEW, NOT APPLIED. Applies on top of 028_merger_handoff.sql in one transaction
-- (psql -1 -v ON_ERROR_STOP=1 -f). Idempotent: running it twice changes nothing.
-- Rollback: 035_publisher_rollback.sql.
-- Upgrade note (round 8): landing ownership. The lanes take a [batch]/[site] commit on main as the sole publisher's only
-- when it ends with "Published-by: oma-sole-publisher" (tools/batch_lib.sh publisher_line), and only then ask this store
-- (publisher_landings); without the line it is a lane's own push and no store call is made. Every publisher build since
-- round 5 writes the line, and the publisher refuses to start unless it does (tools/writer_publish.py
-- published_by_guard). No publisher has run live, so no landing without the line exists; never point a pre-round-5 build
-- at this store. Upgrading a store at revision 7: credits acknowledged before revision 8 have no final_paths (their D1
-- side unknown); the rollback refuses until they are finalized (see the rollback's notes).
--
-- What it does:
-- * review gains lane ('pr'|'batch'|'site'), ref_key (PR number or site claim id), filing_at, files
--   ([{path,blob,mode}]), receipts, parents and offered_at. The unique key becomes (lane, ref_key, head).
--   Existing rows are back-filled as lane 'pr' with ref_key = pr. Their filing time (the PR's createdAt) is not
--   in 028, so they get filing_known = false and filing_at = to_timestamp(pr) (PR-number order, which is createdAt
--   order: GitHub numbers PRs in creation order). The same holds for a PR-lane offer that gives no filing_at.
--   An unknown filing time is never compared with a real one: offer() answers 'closed' while an undecided row of
--   the other kind is on one of the offered paths. So on every path the undecided rows are either all unknown (PR
--   rows, PR-number order) or all known (real filing times), and no lane row is ever ordered behind a 1970 time.
-- * review_file(review_id, path, blob, mode, filing_at): one row per landed file, with that file's own filing time
--   (files[].filing_at of the offer, else the row's). Same-path order across lanes is (path, file filing_at, id) over
--   undecided rows, in review_state(), pending(), frontier() and stage(): a [site] row whose receipts were filed at
--   different times is ordered on each path by that path's receipt, never by the row's earliest.
-- * publisher_limits singleton holds the sole publisher's limits: pending 20000, stage members 500,
--   unacknowledged-credit stop 5000, credit claim batch 500, cool-down 90 s, admission window up to 15 min.
--   They apply only while in_use, which only the sole publisher sets (admission(window_end, true), PB3
--   .github/merger-publisher use). Until then, and again after any admission(NULL) or 028-style admission(window_end)
--   (switch off, drain, the dedicated writer), effective_limits() answers 028's constants exactly: pending 512,
--   stage members 64, credit stop 256, claim batch 32, cool-down 90 s, admission window 75 s, release hold 90 s.
--   Applying 035 with the switch off therefore changes no limit.
-- * admission is open while publisher.admit_until > now().
--   An offer of a row that already exists (pending, merged or retry) is answered even when closed.
-- * disposition 'shadow': written by `writer_admission.py offer --shadow`. A shadow row is never pending,
--   never staged, never credited, never blocks a same-path review and is not part of teardown.
--   A later real offer of the same (lane, ref_key, head) turns the shadow row into a pending row.
-- * Integration (phaseb-integrated): landing (the lane's commit, message, objects_ref) and returned_reason columns;
--   frontier(width) and stage(plan, gap_seconds) for the sole publisher; return_lane(ids, reason); site_duplicate(id);
--   claim_credit_lane(lane, token, n, ref_key, head) for one row; a returned batch/site row is replaced by the next
--   offer of its key; admission is capped at 15 min (admit_window_seconds <= 900); release_fenced holds >= 310 s.
-- * credit.merge is no longer unique: one aggregated [site] commit settles many site claims. stage()
--   still requires a distinct merge per member for the pr and batch lanes.
-- * Round 8 (phaseb-integrated): per-file resolution. eligible() is the rows first on every one of their paths (no head
--   override: each path keeps its own filing order); crossed() names, per [batch]/[site] row whose filing orders cross
--   another's, the one file the sole publisher returns to its lane ('crossed <path>'), which offers the rest again.
--   credit.final_paths: the files whose credit the lane has also recorded at the site (D1); the rollback refuses while
--   a lane credit is not both settled here and final there. schema_version ('035', 8).
-- * Round 9 (phaseb-integrated): a row split for crossing (split_crossed(hold_seconds)) keeps its reservation on every
--   one of its paths (review.split_until) until its lane's re-offer replaces it or the hold expires (then it is returned
--   whole: 'split-expired'), so no later filing lands on a path while the earlier one is being offered again.
--   schema_version ('035', 9).
-- * Round 10 (phaseb-integrated): a hold never ends by time (review_file.held: every file of a split row, the given-back
--   one too, until the lane's offer of that same filing takes it over, or release_held(); split_until only marks the row
--   'split-expired'); review_file.seq keeps a re-offered file's same-second tie-break; crossed() returns files on real
--   cycles only (waits to each path's first row; a held first is a sink), and splits [site] rows only while a cycle has
--   one (no cycle consists of [pr]/[batch] rows alone). schema_version ('035', 10).
-- * Round 7 (phaseb-integrated): eligible() (frontier, frontier_by_lane, pending, both stage()): deadlock-free when
--   per-file filing orders of multi-file rows cross; schema_version ('035', 7) names this schema for the lanes.
-- * Round 6 (phaseb-integrated): publisher_landings(commits): which commits are the sole publisher's batch/site
--   landings (confirmed, or staged and not yet confirmed), the lanes' sweeps' record of ownership.
-- * Round 4 (phaseb-integrated): a returned reason may name a file of any length the store accepts (review_file's
--   path has no cap; 9702379 capped the stem at 200 and return_lane raised for a longer one).
-- * Round 3 (phaseb-integrated): the 3-argument review_state never compares a PR row of unknown filing time
--   (filing_known false) with a real one; return_lane's reason may name the one file it is about.
-- * Round 2 (phaseb-integrated): review.decided_at (set by a trigger when a row is decided) lets the rollback refuse
--   within 72 h of a decided lane row; attempt.sole marks a sole-publisher attempt, whose release_fenced hold is
--   greatest(310, cooldown) even after the switch went off; a returned PR row is replaced by its next offer while
--   in_use (off: 028's 'retry'); stage() refuses a member without a merge (a [site] member too); frontier_by_lane(width)
--   gives each lane its own share; credit.settled_paths / created_at and settle_lane_items(lane, commit, paths)
--   settle a lane row per credited file (acknowledged once every file of the row is), and credit_stop counts lane
--   credits for 72 h only.
-- Fencing (attempt singleton, stage/confirm/release_fenced) and teardown (cooled_down, waiting,
-- replay, completed) keep 028's semantics; completed() and claim_credit() stay PR-lane only, so
-- writer_credit.py and the ordinary journal restore see exactly what they saw before.
begin;

create table if not exists merger_handoff.publisher_limits (
    singleton boolean primary key default true check (singleton),
    pending integer not null default 20000 check (pending between 1 and 1000000),
    stage_members integer not null default 500 check (stage_members between 1 and 10000),
    credit_stop integer not null default 5000 check (credit_stop between 1 and 1000000),
    credit_claim_batch integer not null default 500 check (credit_claim_batch between 1 and 10000),
    cooldown_seconds integer not null default 90 check (cooldown_seconds between 0 and 3600),
    admit_window_seconds integer not null default 900 check (admit_window_seconds between 1 and 900),
    -- Set by the sole publisher's admission only (see effective_limits).
    in_use boolean not null default false
);
insert into merger_handoff.publisher_limits default values on conflict do nothing;

-- The limits in force: publisher_limits while the sole publisher is in use, otherwise 028's constants.
create or replace function merger_handoff.effective_limits()
returns merger_handoff.publisher_limits language sql stable set search_path = merger_handoff, pg_catalog as $$
    select row(l.singleton,
               case when l.in_use then l.pending else 512 end,
               case when l.in_use then l.stage_members else 64 end,
               case when l.in_use then l.credit_stop else 256 end,
               case when l.in_use then l.credit_claim_batch else 32 end,
               case when l.in_use then l.cooldown_seconds else 90 end,
               case when l.in_use then l.admit_window_seconds else 75 end,
               l.in_use)::publisher_limits
    from publisher_limits l where l.singleton;
$$;

-- Immutable helpers for the row checks below.
create or replace function merger_handoff.oids_ok(items text[])
returns boolean language sql immutable set search_path = merger_handoff, pg_catalog as $$
    select coalesce(bool_and(x ~ '^[0-9a-f]{40}$'), false) from unnest(items) x;
$$;

alter table merger_handoff.review
    add column if not exists lane text not null default 'pr',
    add column if not exists ref_key text,
    add column if not exists filing_at timestamptz,
    add column if not exists files jsonb,
    add column if not exists receipts jsonb,
    add column if not exists parents text[],
    add column if not exists offered_at timestamptz,
    -- false: filing_at is a stand-in (to_timestamp(pr)), never compared with a real filing time (offer).
    add column if not exists filing_known boolean not null default true,
    -- Lane extras the publisher needs to land a row: {commit, message, objects_ref, author, claim, pr}
    -- ([batch]: the message verbatim and refs/pull/<n>/head; [site]: Receipt:/Submitted-by: lines and the staging tag).
    add column if not exists landing jsonb,
    -- Why the publisher returned a batch or site row (return_lane); `wait` answers "returned <reason>".
    add column if not exists returned_reason text,
    -- Round 9: a [batch]/[site] row returned 'crossed <path>' (split_crossed) keeps its place on every one of its paths
    -- until then (path_order): its lane offers the rest again asynchronously, and no later filing may land on those
    -- paths meanwhile. Cleared by the re-offer of its (lane, ref_key), or expired (returned whole: 'split-expired').
    add column if not exists split_until timestamptz,
    -- When the row was decided (merged or returned; trigger review_decided). The rollback refuses within 72 h of it:
    -- the lanes' `wait` (and their outboxes' replay) read decided rows for that long.
    add column if not exists decided_at timestamptz;

-- A sole-publisher attempt (stage(plan, gap_seconds)) is held by release_fenced for >= 310 s whatever in_use says now: a
-- switch-off between the stage and its push must not shorten the push kill's fence to 028's 90 s.
alter table merger_handoff.attempt add column if not exists sole boolean not null default false;
-- Lane credits are settled per landed file (settle_lane_items): settled_paths holds the files the lane has credited; the
-- row is acknowledged once every file is in it. created_at: unsettled lane credits older than 72 h (a runner lost with
-- its outbox) no longer count toward credit_stop.
alter table merger_handoff.credit
    add column if not exists settled_paths text[] not null default '{}',
    add column if not exists created_at timestamptz not null default clock_timestamp(),
    -- Round 8: the files whose credit the lane has also recorded at the site (D1: a [site] receipt's credit state, a
    -- [batch] file's credit and paid marker). settled_paths is this store's side; the rollback refuses while a lane
    -- credit has a file not in both (finalize_lane_items; a [batch] settle is final already: that lane settles only
    -- files the site has credited).
    add column if not exists final_paths text[] not null default '{}';

update merger_handoff.review set
    ref_key = pr::text,
    filing_at = to_timestamp(pr),
    filing_known = false,
    files = jsonb_build_array(jsonb_build_object('path', path, 'blob', blob, 'mode', mode)),
    parents = array[head::text]
where ref_key is null;

alter table merger_handoff.review
    alter column ref_key set not null,
    alter column filing_at set not null,
    alter column files set not null,
    alter column parents set not null,
    alter column pr drop not null,
    alter column policy_tree drop not null,
    alter column blob drop not null,
    alter column path drop not null,
    alter column mode drop not null,
    alter column queue_row drop not null,
    drop constraint if exists review_pr_head_key,
    drop constraint if exists review_disposition_check,
    drop constraint if exists review_lane_check,
    drop constraint if exists review_ref_key_check,
    drop constraint if exists review_pr_lane_check,
    drop constraint if exists review_files_check,
    drop constraint if exists review_receipts_check,
    drop constraint if exists review_parents_check,
    drop constraint if exists review_lane_ref_key_head_key,
    drop constraint if exists review_landing_check,
    drop constraint if exists review_returned_reason_check;

alter table merger_handoff.review
    add constraint review_disposition_check check (disposition in ('merged', 'retry', 'shadow')),
    add constraint review_lane_check check (lane in ('pr', 'batch', 'site')),
    add constraint review_ref_key_check check (ref_key ~ '^[A-Za-z0-9][A-Za-z0-9_.:-]{0,127}$'),
    -- The PR lane keeps every 028 field, so the ordinary journal can always restore it.
    add constraint review_pr_lane_check check (lane <> 'pr' or (
        pr is not null and ref_key = pr::text and policy_tree is not null and blob is not null
        and path is not null and mode is not null and queue_row is not null)),
    add constraint review_files_check check (
        jsonb_typeof(files) = 'array' and jsonb_array_length(files) between 1 and 10000),
    add constraint review_receipts_check check (
        receipts is null or jsonb_typeof(receipts) in ('array', 'object')),
    -- A [site] row lands as one single-parent commit on main: no parents of its own.
    add constraint review_parents_check check (
        (lane = 'site' and cardinality(parents) = 0)
        or (cardinality(parents) between 1 and 64 and merger_handoff.oids_ok(parents))),
    add constraint review_landing_check check (landing is null or jsonb_typeof(landing) = 'object'),
    add constraint review_returned_reason_check check (
        returned_reason is null or returned_reason ~ '^[a-z][a-z0-9-]{0,39}( (proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean)?$'),
    add constraint review_lane_ref_key_head_key unique (lane, ref_key, head);

create or replace function merger_handoff.review_decided()
returns trigger language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    if new.disposition is distinct from old.disposition then
        new.decided_at := case when new.disposition in ('merged', 'retry') then clock_timestamp() end;
    end if;
    return new;
end;
$$;
drop trigger if exists review_decided on merger_handoff.review;
create trigger review_decided before update of disposition on merger_handoff.review
    for each row execute function merger_handoff.review_decided();

create table if not exists merger_handoff.review_file (
    review_id bigint not null references merger_handoff.review (id) on delete cascade,
    path text not null check (path ~ '^(proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean$'),
    blob merger_handoff.oid not null,
    mode text not null check (mode in ('new', 'replace') and (mode = 'new' or path like 'proofs/%')),
    filing_at timestamptz not null,
    primary key (review_id, path)
);
-- Round 10: seq, the per-path tie-break among files filed in the same second (producers file whole seconds:
-- tools/site_batch.sh, GitHub's createdAt). A file offered again keeps its first seq (offer: a [pr]/[batch] row the
-- earliest seq of its (lane, ref_key); a [site] file the earliest of the same claim and path, or of the same receipt: path,
-- blob and filing time, under any claim), so a re-offer, which gets a new id, never loses a tie it held. held: the file
-- of a row split for crossing (split_crossed) keeps its place on its path until its lane's offer of the same filing
-- takes it over (offer), or release_held(); given_back: the one file the split gave back (its receipt comes back under a
-- later claim, so the re-offer of the rest under the same claim does not release it).
alter table merger_handoff.review_file
    add column if not exists seq bigint,
    add column if not exists held boolean not null default false,
    add column if not exists given_back boolean not null default false;
insert into merger_handoff.review_file (review_id, path, blob, mode, filing_at, seq)
    select id, path, blob, mode, filing_at, id from merger_handoff.review r
    where r.lane = 'pr' and not exists (select from merger_handoff.review_file f where f.review_id = r.id);
update merger_handoff.review_file set seq = review_id where seq is null;
alter table merger_handoff.review_file alter column seq set not null;

drop index if exists merger_handoff.review_waiting;
drop index if exists merger_handoff.review_file_order;
create index review_file_order on merger_handoff.review_file (path, filing_at, seq, review_id);
create index if not exists review_file_held on merger_handoff.review_file (review_id) where held;
-- Upgrading a revision-9 store: its split rows (split_until set) hold every file again, the given-back one included.
do $do$
begin
    if to_regclass('merger_handoff.schema_version') is null then
        return;   -- (a store before revision 7: no split rows)
    end if;
    if exists (select from merger_handoff.schema_version where migration = '035' and revision < 10) then
        update merger_handoff.review_file f set held = true, given_back = (r.returned_reason = 'crossed ' || f.path)
            from merger_handoff.review r
            where r.id = f.review_id and r.disposition = 'retry' and r.split_until is not null;
    end if;
end;
$do$;
create index if not exists review_undecided on merger_handoff.review (filing_at, id) where disposition is null;
create index if not exists review_pr_head on merger_handoff.review (pr, head) where lane = 'pr';
-- Entry-hash lookups for the never-twice rule across site claims (site_duplicate).
create index if not exists review_site_receipts on merger_handoff.review using gin (receipts jsonb_path_ops)
    where lane = 'site';

alter table merger_handoff.credit drop constraint if exists credit_merge_key;
create index if not exists credit_merge on merger_handoff.credit (merge);

-- True when an undecided row on one of this row's paths is filed earlier on that path (path, file filing_at, id).
create or replace function merger_handoff.has_older(item bigint)
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select exists (
        select from review_file f
        join review_file g on g.path = f.path and g.review_id <> f.review_id
        join review o on o.id = g.review_id and o.disposition is null
        where f.review_id = item and (g.filing_at, g.seq, g.review_id) < (f.filing_at, f.seq, f.review_id));
$$;

-- Round 8: per-file resolution. Every file of an undecided row is ordered on its own path by (path, file filing_at, id),
-- and only the earliest undecided filing on a path may land there (path_order: each file with the row first on its
-- path). Round 7 let the HEAD row (earliest by its own filing_at) publish its whole file set when its wait could not end
-- by itself: a [site] row S {x 10:00, y 10:30} and a [batch] row B {x, y 10:10} landed S.y ahead of B's earlier y (B was
-- then returned path-on-main), a crossed pair away from the head starved while an earlier row waited, and the head's
-- global order cut across frontier_by_lane's per-lane isolation. Now:
--   eligible(): the rows that are first on EVERY one of their paths (ok). They land whole; no row is ever ahead of an
--     earlier filing on any of its paths, so each path keeps exactly its own filing order.
--   crossed(): for a [batch] or [site] row that is first on at least one of its paths and not on another, one file p
--     where it is not first AND the row first on p is not in ok (so that row cannot land before this one gives way: their
--     orders cross, directly or through a longer cycle). The sole publisher returns that ONE file to the row's lane
--     (return_lane(id, 'crossed <p>'): the lanes' existing per-file return, tools/batch_pr.sh lane_returned_file and
--     tools/site_batch.sh lane_site_returned), and the lane offers the rest again at once (a [site] file keeps its place
--     in the site's queue and its receipt's filing time; a [batch] file is sent again by its author). Every other row
--     not in ok is HELD: a row first on none of its paths, or one whose every earlier filing belongs to an ok row (which
--     lands first, in the per-path order).
-- Progress. Let (r0, p0) be the earliest undecided filing of all, by (filing_at, id). r0 is first on p0. If some row is
-- in ok, it is eligible and lands (or is returned for a reason of its own): a decision. If none is, r0 is not in ok, so
-- it holds a path p where it is not first, and the row first on p is not in ok (none is): r0 is crossed, and loses one
-- file it could not land; its lane offers the rest (fewer files, r0 still first on p0). After at most |files of r0| - 1
-- such returns r0 is first on every path it still holds: in ok, eligible. So while rows wait, every turn either lands a
-- row, returns a crossed file, or holds only rows behind ok rows, which land; nothing waits for ever on a cycle, and no
-- cycle needs the global head: a crossed pair is split wherever it is, whatever lane backlog is ahead of it elsewhere.
-- Order. A file lands only when its row is first on that file's path (ok), so on every path files land in their own
-- filing order; a returned file is decided (not on its path) until its lane offers it again with its own filing time.
-- Round 9: a row returned 'crossed <p>' is being SPLIT (split_until in the future): its lane offers the rest again, which
-- takes a GitHub read (batch) or a restage (site), so it arrives turns later, or never. Returned outright (round 8), the
-- row dropped out of path_order at once and the publisher selected again: with S {x 10:00, y 10:30} and B {x, y 10:10}
-- both split, C {x 10:40} was first on x and landed before S offered its earlier x again (S then path-on-main, C the
-- first solve). Now a splitting row keeps its reservation on every one of its paths but the file it gave back
-- (reserves()): it is in path_order (live false),
-- never eligible nor crossed itself, and a row behind it on a path is HELD (not crossed: the split row is about to come
-- back as an ok row, or to expire). The hold ends when its lane's next offer of the same (lane, ref_key) is taken
-- (offer: the reservation passes to the re-offered row, with its own per-file filing times), or when it expires
-- (split_crossed: returned whole, 'split-expired'). Progress: as below, with each hold finite.
-- Round 10 (both reviewers). (1) A hold never ends by time alone: round 9 returned a split row whole after 900 s and its
-- paths went to later filings (S/B/C: S's lane restarted or its landing budget ended, C landed x first, S was then
-- path-on-main). Now every file of a split row, the given-back one too, keeps its place (review_file.held) until the
-- lane's offer of that same filing takes it over (offer: the same claim or PR, or the same receipt under a later claim:
-- path, blob and filing time), or release_held() (the switch going off: drain; an operator). split_until is now only
-- the time the lane is told again: past it split_crossed() marks the row 'split-expired' (its lane's sweep, or a later
-- claim, offers its receipts again, in their own filing order: same filing times, same seq), and the files stay held.
-- (2) crossed() names only rows on a real cycle: waits go to the first row of a path (only it can land there next), a
-- held first is a sink (its lane offers it again), and a row returns a file only when the row first on that path leads
-- back to it through such waits. A row that merely waits behind others is held (round 9 returned A.x in
-- P {w 09:00}, B {w 10:00, x 10:00}, A {x 10:10, y 10:10}, and tools/batch_pr.sh rejected that valid file).
-- (3) Only [site] rows are split while a cycle has one. Every [pr] and [batch] row has one place on all of its paths
-- (one filing time, one seq: offer), so two of them always compare the same way on every path they share and no cycle
-- consists of them alone: each cycle holds a row whose files are filed at different times, a [site] row. A [batch] row
-- is split only if no [site] row is on any cycle (a batch request that gave its files different filing times);
-- tools/batch_pr.sh then offers it whole again, never rejecting the file.
-- True when row r holds file_path in the per-path order: undecided, or that file held for a split.
create or replace function merger_handoff.reserves(r merger_handoff.review, file_path text)
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.disposition is null
        or exists (select from review_file h where h.review_id = r.id and h.path = file_path and h.held);
$$;

drop function if exists merger_handoff.path_order();
create function merger_handoff.path_order()
returns table (id bigint, path text, filing_at timestamptz, seq bigint, first bigint, live boolean)
language sql stable set search_path = merger_handoff, pg_catalog as $$
    select g.review_id, g.path, g.filing_at, g.seq,
           first_value(g.review_id) over (partition by g.path order by g.filing_at, g.seq, g.review_id),
           r.disposition is null
    from review_file g join review r on r.id = g.review_id
    where r.disposition is null or g.held;
$$;

create or replace function merger_handoff.eligible()
returns setof bigint language sql stable set search_path = merger_handoff, pg_catalog as $$
    select o.id from merger_handoff.path_order() o group by o.id having bool_and(o.live and o.first = o.id);
$$;

create or replace function merger_handoff.crossed()
returns table (id bigint, path text) language sql stable set search_path = merger_handoff, pg_catalog as $$
    with recursive o as materialized (
        select * from merger_handoff.path_order()
    ), ok as materialized (
        select o.id from o group by o.id having bool_and(o.live and o.first = o.id)
    ), lead as materialized (
        -- (live rows first on some path and not free to land: the only rows a wait can lead to)
        select distinct o.id from o where o.live and o.first = o.id and o.id not in (select ok.id from ok)
    ), w as materialized (
        -- each wait of a live row: a path it is not first on, whose first row is one of those (an ok first lands first;
        -- a held first is offered again by its lane: neither is part of a cycle)
        select o.id, o.path, o.filing_at, o.seq, o.first from o
        where o.live and o.first <> o.id and o.first in (select l.id from lead l)
    ), reach (origin, via, node) as (
        select w.id, w.path, w.first from w where w.id in (select l.id from lead l)
        union
        select r.origin, r.via, w.first from reach r join w on w.id = r.node where r.node <> r.origin
    ), cand as (
        select w.id, w.path, w.filing_at, w.seq, v.lane
        from (select distinct r.origin, r.via from reach r where r.node = r.origin) c
        join w on w.id = c.origin and w.path = c.via
        join review v on v.id = c.origin and v.lane <> 'pr'
    )
    -- (one file per row and turn: the latest-filed of its files on a cycle)
    select distinct on (c.id) c.id, c.path from cand c
    where c.lane = 'site' or not exists (select from cand s where s.lane = 'site')
    order by c.id, c.filing_at desc, c.seq desc, c.path;
$$;

-- The sole publisher's split, one call per turn, atomic: rows whose split_until has passed are marked 'split-expired'
-- (still held), then every crossed() row gives back its one file ('crossed <path>', as return_lane) and every file of it
-- is held (round 10). Answers each split row with its file and all its paths (the publisher selects none of those paths
-- again in this turn). Nothing during a push.
create or replace function merger_handoff.split_crossed(hold_seconds integer)
returns table (id bigint, path text, paths text[]) language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    if hold_seconds is null or hold_seconds not between 1 and 3600 then
        raise exception 'invalid split hold';
    end if;
    perform 1 from publisher where singleton for update;
    if exists (select from attempt) then
        return;
    end if;
    update review r set split_until = null, returned_reason = 'split-expired'
        where r.split_until is not null and r.split_until <= clock_timestamp() and r.disposition = 'retry';
    return query
    with c as materialized (
        select x.id, x.path from merger_handoff.crossed() x
    ), done as (
        update review r set disposition = 'retry', returned_reason = 'crossed ' || c.path,
                            split_until = clock_timestamp() + make_interval(secs => hold_seconds)
        from c where r.id = c.id and r.disposition is null and r.lane <> 'pr'
        returning r.id, c.path
    ), kept as (
        update review_file f set held = true, given_back = (f.path = d.path)
        from done d where f.review_id = d.id
        returning f.review_id
    )
    select d.id, d.path, array(select f.path from review_file f where f.review_id = d.id order by f.path)
    from done d order by d.id;   -- (kept runs whatever reads it: a data-modifying CTE always does)
end;
$$;

-- Round 10: a lane (or the operator) gives up the held places of its split rows: lane_name and key, or every hold when
-- lane_name is null (the sole publisher's drain: the switch is off and the lanes push themselves). Answers how many files
-- were released.
create or replace function merger_handoff.release_held(lane_name text, key text)
returns integer language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    released integer;
begin
    perform 1 from publisher where singleton for update;
    update review_file f set held = false, given_back = false
        from review r
        where r.id = f.review_id and f.held
          and (lane_name is null or (r.lane = lane_name and (key is null or r.ref_key = key)));
    get diagnostics released = row_count;
    update review r set split_until = null
        where r.split_until is not null
          and not exists (select from review_file f where f.review_id = r.id and f.held);
    return released;
end;
$$;

-- offer() changes signature, so it is dropped and re-created: keep the EXECUTE grants it had (other roles than its
-- owner; PUBLIC is revoked below anyway) instead of relying on the operator to re-run the grant block.
create temp table if not exists offer_grantees (role name primary key) on commit drop;
insert into offer_grantees
    select r.rolname from pg_proc p cross join lateral aclexplode(p.proacl) a join pg_roles r on r.oid = a.grantee
    where p.pronamespace = 'merger_handoff'::regnamespace and p.proname = 'offer' and a.privilege_type = 'EXECUTE'
      and a.grantee <> p.proowner
    on conflict do nothing;
drop function if exists merger_handoff.offer(jsonb, integer);
drop function if exists merger_handoff.offer(jsonb, integer, boolean);
-- pending_limit (optional) can only tighten publisher_limits.pending. shadow writes disposition 'shadow'
-- and bypasses admission and limits; it never changes a real (pending, merged or retry) row.
create function merger_handoff.offer(item jsonb, pending_limit integer default null, shadow boolean default false)
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    incoming review := jsonb_populate_record(null::review, item);
    existing review;
    limits publisher_limits;
    single jsonb;
    target bigint;
    staged jsonb;
    row_seq bigint;
begin
    select * into limits from effective_limits();
    if pending_limit is not null and pending_limit not between 1 and limits.pending then
        raise exception 'invalid pending limit';
    end if;
    incoming.lane := coalesce(incoming.lane, 'pr');
    if incoming.lane = 'pr' then
        single := jsonb_build_array(jsonb_build_object('path', incoming.path, 'blob', incoming.blob, 'mode', incoming.mode));
        if incoming.files is not null and incoming.files <> single then
            raise exception 'a PR-lane review lands exactly its checked file';
        end if;
        incoming.files := single;
        incoming.ref_key := coalesce(incoming.ref_key, incoming.pr::text);
        incoming.filing_known := incoming.filing_at is not null;
        incoming.filing_at := coalesce(incoming.filing_at, to_timestamp(incoming.pr));
    else
        incoming.filing_known := true;
    end if;
    incoming.parents := coalesce(incoming.parents,
        case when incoming.lane = 'site' then '{}'::text[] else array[incoming.head::text] end);
    perform 1 from publisher where singleton for update;
    select * into existing from review
        where lane = incoming.lane and ref_key = incoming.ref_key and head = incoming.head;
    if found and existing.disposition is distinct from 'shadow'
       and not (existing.disposition is not distinct from 'retry' and (existing.lane <> 'pr' or limits.in_use)) then
        -- Already decided: answered whatever admission is doing. (A returned row is not final: a batch or site lane
        -- plans again and offers the same key with new inputs, and under the sole publisher (in_use) a PR row it gave
        -- back to review (return_to_review) is offered again by the re-review; either replaces the row below. With the
        -- switch off a PR row's retry stays retry, as in 028.)
        if existing.disposition is not null then
            return existing.disposition;
        end if;
        if (existing.checked_base, existing.policy_tree, existing.blob, existing.path, existing.mode,
            existing.queue_row, existing.filing_at, existing.files, existing.receipts, existing.parents)
               is not distinct from
           (incoming.checked_base, incoming.policy_tree, incoming.blob, incoming.path, incoming.mode,
            incoming.queue_row, incoming.filing_at, incoming.files, incoming.receipts, incoming.parents) then
            return 'acknowledged';
        end if;
        return 'conflict';
    end if;
    if not shadow then
        if not exists (select from publisher where singleton and admit_until > clock_timestamp()) then
            return 'closed';
        end if;
        -- A staged younger member on the same path would publish first.
        if exists (select from attempt a join lateral jsonb_to_recordset(a.members) m(id bigint) on true
            join review_file f on f.review_id = m.id
            join jsonb_to_recordset(incoming.files) i(path text, filing_at timestamptz) on i.path = f.path
            where coalesce(i.filing_at, incoming.filing_at) < f.filing_at) then
            return 'closed';
        end if;
        -- An unknown filing time (a 028-era row, or a PR offer without createdAt) and a real one never share a
        -- path while undecided: the later offer waits until the other row is decided.
        if exists (select from jsonb_to_recordset(incoming.files) i(path text)
            join review_file f on f.path = i.path
            join review r on r.id = f.review_id and r.disposition is null and r.id is distinct from existing.id
            where r.filing_known <> incoming.filing_known) then
            return 'closed';
        end if;
        if ((select count(*) from review where disposition is null)
                >= coalesce(least(pending_limit, limits.pending), limits.pending) or
            (select count(*) from credit c join review r on r.id = c.review_id
             where c.acknowledged_at is null
               and (r.lane = 'pr' or c.created_at > clock_timestamp() - interval '72 hours')) >= limits.credit_stop) then
            return 'full';
        end if;
    end if;
    -- Round 10: each file's seq (the same-second tie-break), read before the row is replaced: the earliest this filing
    -- already had. [pr]/[batch]: one for the whole row, the earliest of its (lane, ref_key) (one place on every path, as
    -- its one filing time). [site]: per file, the earliest of the same claim on that path, or of the same receipt (path,
    -- blob and filing time) under any claim. None: the row's own id (below).
    if incoming.lane <> 'site' then
        select min(g.seq) into row_seq from review_file g join review o on o.id = g.review_id
            where o.lane = incoming.lane and o.ref_key = incoming.ref_key;
    end if;
    select coalesce(jsonb_agg(jsonb_build_object(
               'path', f.path, 'blob', f.blob, 'mode', f.mode, 'filing_at', coalesce(f.filing_at, incoming.filing_at),
               'seq', case when incoming.lane <> 'site' then row_seq else (
                   select min(g.seq) from review_file g join review o on o.id = g.review_id
                   where o.lane = 'site' and g.path = f.path
                     and (o.ref_key = incoming.ref_key
                          or (g.blob = f.blob and g.filing_at = coalesce(f.filing_at, incoming.filing_at)))) end)),
           '[]'::jsonb)
        into staged
        from jsonb_to_recordset(incoming.files) f(path text, blob text, mode text, filing_at timestamptz);
    if existing.id is not null then
        target := existing.id;
        update review set pr = incoming.pr, checked_base = incoming.checked_base,
            policy_tree = incoming.policy_tree, blob = incoming.blob, path = incoming.path, mode = incoming.mode,
            queue_row = incoming.queue_row, filing_at = incoming.filing_at, filing_known = incoming.filing_known,
            files = incoming.files,
            receipts = incoming.receipts, parents = incoming.parents, offered_at = clock_timestamp(),
            landing = incoming.landing, returned_reason = null, split_until = null,
            disposition = case when shadow then 'shadow' end
        where id = target;
        delete from review_file where review_id = target;
    else
        insert into review (lane, ref_key, pr, head, checked_base, policy_tree, blob, path, mode, queue_row,
                            filing_at, filing_known, files, receipts, parents, offered_at, landing, disposition)
        values (incoming.lane, incoming.ref_key, incoming.pr, incoming.head, incoming.checked_base,
                incoming.policy_tree, incoming.blob, incoming.path, incoming.mode, incoming.queue_row,
                incoming.filing_at, incoming.filing_known, incoming.files, incoming.receipts, incoming.parents, clock_timestamp(),
                incoming.landing, case when shadow then 'shadow' end)
        returning id into target;
    end if;
    insert into review_file (review_id, path, blob, mode, filing_at, seq)
        select target, f.path, f.blob, f.mode, f.filing_at, coalesce(f.seq, target)
        from jsonb_to_recordset(staged) f(path text, blob text, mode text, filing_at timestamptz, seq bigint);
    -- Round 10: the lane's offer takes over the places its split rows hold (round 9: the whole hold of the same
    -- (lane, ref_key), and a hold that ended by time). Released: a held file of the same filing on a path this row holds
    -- now (the same ref_key, or the same blob and filing time: a receipt given back and offered by a later claim); and
    -- every other held file of the same (lane, ref_key) except the given-back one (the lane offered its rest without it
    -- on purpose: landed meanwhile, or no longer its; the given-back file comes back under a later claim).
    if not shadow then
        update review_file h set held = false, given_back = false
            from review o
            where o.id = h.review_id and h.held and o.id <> target and o.lane = incoming.lane
              and ((o.ref_key = incoming.ref_key and not h.given_back)
                   or exists (select from review_file n where n.review_id = target and n.path = h.path
                              and (o.ref_key = incoming.ref_key or (n.blob = h.blob and n.filing_at = h.filing_at))));
        update review r set split_until = null
            where r.split_until is not null and r.lane = incoming.lane
              and not exists (select from review_file f where f.review_id = r.id and f.held);
    end if;
    return case when shadow then 'shadow' else 'acknowledged' end;
end;
$$;
do $do$
declare
    grantee name;
begin
    for grantee in select role from offer_grantees loop
        execute format('grant execute on function merger_handoff.offer(jsonb, integer, boolean) to %I', grantee);
    end loop;
end;
$do$;

-- sole = true (the sole publisher, under .github/merger-publisher use): publisher_limits apply (in_use), and one call
-- opens admission for up to admit_window_seconds; the publisher refreshes it at most once a minute. Any other call
-- (a close, a drain, the dedicated writer's 028-style admission(window_end)) clears in_use: 028's limits and 75 s.
create or replace function merger_handoff.admission(window_end timestamptz, sole boolean)
returns boolean language sql set search_path = merger_handoff, pg_catalog as $$
    with mode as (
        update publisher_limits set in_use = coalesce(sole, false) and window_end is not null
        where singleton and in_use is distinct from (coalesce(sole, false) and window_end is not null)
        returning in_use
    ), changed as (
        update publisher set admit_until = case when window_end is not null
            then least(window_end, clock_timestamp() + make_interval(secs => (
                select case when coalesce(sole, false) then admit_window_seconds else 75 end
                from publisher_limits where singleton))) end
        where singleton
        returning singleton
    ) select exists(select from changed);
$$;

-- 028 signature (the dedicated writer): 028's 75 s window and limits.
create or replace function merger_handoff.admission(window_end timestamptz)
returns boolean language sql set search_path = merger_handoff, pg_catalog as $$
    select merger_handoff.admission(window_end, false);
$$;

-- 028 signature, PR lane. PR-lane rows still order by PR number; a row of another lane blocks when it was
-- filed before this PR's own durable row (or, with no such row yet, whenever it is undecided on the path). A PR row
-- whose filing time is not known (filing_known false: a 028-era row, or an offer without createdAt, kept at
-- to_timestamp(pr)) is never compared by time with a real one: every undecided row of another lane blocks it, as when
-- it has no row at all (round 3).
create or replace function merger_handoff.review_state(
    number integer, revision merger_handoff.oid, file_path text
) returns text language sql stable set search_path = merger_handoff, pg_catalog as $$
    select case
        when exists (select from review where lane = 'pr' and pr = number and head = revision and disposition = 'merged') then 'merged'
        when exists (select from review where lane = 'pr' and pr = number and head = revision and disposition is null) then 'pending'
        when exists (select from review_file f join review r on r.id = f.review_id
                     where f.path = file_path and merger_handoff.reserves(r, f.path) and (
                        (r.lane = 'pr' and r.pr < number) or
                        (r.lane <> 'pr' and f.filing_at < coalesce(
                            (select case when o.filing_known then o.filing_at end
                             from review o where o.lane = 'pr' and o.pr = number and o.head = revision),
                            'infinity'::timestamptz)))) then 'blocked'
        else 'ordinary'
    end;
$$;

-- Any lane: (path, filing_at, id) order.
create or replace function merger_handoff.review_state(
    lane_name text, key text, revision merger_handoff.oid, file_path text, filed timestamptz
) returns text language sql stable set search_path = merger_handoff, pg_catalog as $$
    select case
        when exists (select from review where lane = lane_name and ref_key = key and head = revision and disposition = 'merged') then 'merged'
        when exists (select from review where lane = lane_name and ref_key = key and head = revision and disposition is null) then 'pending'
        when exists (select from review_file f join review r on r.id = f.review_id
                     where f.path = file_path and f.filing_at < filed and merger_handoff.reserves(r, f.path)) then 'blocked'
        else 'ordinary'
    end;
$$;

-- For `writer_admission.py wait`.
create or replace function merger_handoff.outcome(lane_name text, key text, revision merger_handoff.oid)
returns text language sql stable set search_path = merger_handoff, pg_catalog as $$
    select coalesce((
        select case when r.disposition = 'merged' then 'merged ' || coalesce(c.merge::text, 'unknown')
                    when r.disposition is null then 'pending'
                    else 'returned ' || coalesce(r.returned_reason, r.disposition) end
        from review r left join credit c on c.review_id = r.id
        where r.lane = lane_name and r.ref_key = key and r.head = revision), 'returned missing');
$$;

create or replace function merger_handoff.waiting()
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from review where disposition is null order by filing_at, id;
$$;

create or replace function merger_handoff.replay()
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select * from review where disposition is null or disposition = 'retry' order by filing_at, id;
$$;

create or replace function merger_handoff.completed()
returns table (pr integer, head merger_handoff.oid, merge merger_handoff.oid, queue_row text)
language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.pr, r.head, c.merge, r.queue_row from review r join credit c on c.review_id = r.id
    where r.lane = 'pr' order by r.id;
$$;

-- The oldest undecided row of each path, all lanes, in filing order (eligible(): first on every one of its paths, round 8).
create or replace function merger_handoff.pending(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.* from review r
    where r.disposition is null and r.id in (select merger_handoff.eligible())
    order by r.filing_at, r.id
    limit greatest(0, least(batch_width, (select stage_members from effective_limits())));
$$;

create or replace function merger_handoff.stage(plan jsonb)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_attempt timestamptz;
    member_count integer;
    limits publisher_limits;
begin
    select greatest(attempted_at, settled_at) into last_attempt from publisher where singleton for update;
    select * into limits from effective_limits();
    if last_attempt + make_interval(secs => limits.cooldown_seconds) > clock_timestamp()
       or exists (select from attempt) then
        return false;
    end if;
    member_count := jsonb_array_length(proposed.members);
    if member_count is null or member_count not between 1 and limits.stage_members or
       proposed.members -> -1 ->> 'merge' is distinct from proposed.main_after then
        return false;
    end if;
    if not (select count(distinct r.id) = member_count and count(*) = member_count
                   and count(m.merge) = member_count
                   -- pr and batch members each have their own merge; site members may share one commit.
                   and count(distinct m.merge) filter (where r.lane <> 'site') = count(*) filter (where r.lane <> 'site')
                   and not exists (select from jsonb_to_recordset(proposed.members) s(id bigint, merge oid)
                                   join review rs on rs.id = s.id and rs.lane = 'site'
                                   join jsonb_to_recordset(proposed.members) o(id bigint, merge oid) on o.merge = s.merge
                                   join review ro on ro.id = o.id and ro.lane <> 'site')
                   and bool_and(r.id in (select merger_handoff.eligible()))
              from jsonb_to_recordset(proposed.members) m(id bigint, head oid, merge oid)
              join review r on r.id = m.id and r.head = m.head and r.disposition is null) then
        return false;
    end if;
    -- Each file lands once per push.
    if exists (select from jsonb_to_recordset(proposed.members) m(id bigint)
               join review_file f on f.review_id = m.id group by f.path having count(*) > 1) then
        return false;
    end if;
    insert into attempt (main_before, main_after, journal_before, journal_after, owner_before, owner_after, members)
    values (proposed.main_before, proposed.main_after, proposed.journal_before, proposed.journal_after,
            proposed.owner_before, proposed.owner_after, proposed.members);
    update publisher set attempted_at = clock_timestamp() where singleton;
    return true;
end;
$$;

-- The sole publisher's selection (PB3): the earliest-filed undecided row of each path across lanes, by (filing_at, id).
-- A row is in the frontier only when it is eligible() (first on every one of its paths: round 8), so frontier rows never
-- share a path; a row whose filing orders cross another's is split by the publisher (crossed()), never held for ever.
create or replace function merger_handoff.frontier(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    select r.* from review r
    where r.disposition is null and r.id in (select merger_handoff.eligible())
    order by r.filing_at, r.id
    limit greatest(0, least(batch_width, (select stage_members from effective_limits())));
$$;

-- The sole publisher's stage: a start-based gap (gap_seconds after the previous attempt started, and never before it
-- settled) instead of the cool-down; members as stage(plan). The one-argument stage stays for the dedicated writer.
create or replace function merger_handoff.stage(plan jsonb, gap_seconds integer)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    proposed attempt := jsonb_populate_record(null::attempt, plan);
    last_start timestamptz;
    last_settle timestamptz;
    member_count integer;
    limits publisher_limits;
begin
    if gap_seconds is null or gap_seconds not between 0 and 3600 then
        raise exception 'invalid push gap';
    end if;
    select attempted_at, settled_at into last_start, last_settle from publisher where singleton for update;
    select * into limits from effective_limits();
    if last_start + make_interval(secs => gap_seconds) > clock_timestamp() or last_settle > clock_timestamp()
       or exists (select from attempt) then
        return false;
    end if;
    member_count := jsonb_array_length(proposed.members);
    if member_count is null or member_count not between 1 and limits.stage_members or
       proposed.members -> -1 ->> 'merge' is distinct from proposed.main_after then
        return false;
    end if;
    if not (select count(distinct r.id) = member_count and count(*) = member_count
                   -- every member, a [site] one too, names the commit it lands in (confirm() credits that merge).
                   and count(m.merge) = member_count
                   and count(distinct m.merge) filter (where r.lane <> 'site') = count(*) filter (where r.lane <> 'site')
                   and not exists (select from jsonb_to_recordset(proposed.members) s(id bigint, merge oid)
                                   join review rs on rs.id = s.id and rs.lane = 'site'
                                   join jsonb_to_recordset(proposed.members) o(id bigint, merge oid) on o.merge = s.merge
                                   join review ro on ro.id = o.id and ro.lane <> 'site')
                   and bool_and(r.id in (select merger_handoff.eligible()))
              from jsonb_to_recordset(proposed.members) m(id bigint, head oid, merge oid)
              join review r on r.id = m.id and r.head = m.head and r.disposition is null) then
        return false;
    end if;
    if exists (select from jsonb_to_recordset(proposed.members) m(id bigint)
               join review_file f on f.review_id = m.id group by f.path having count(*) > 1) then
        return false;
    end if;
    insert into attempt (main_before, main_after, journal_before, journal_after, owner_before, owner_after, members, sole)
    values (proposed.main_before, proposed.main_after, proposed.journal_before, proposed.journal_after,
            proposed.owner_before, proposed.owner_after, proposed.members, true);
    update publisher set attempted_at = clock_timestamp() where singleton;
    return true;
end;
$$;

-- The publisher gives a batch or site row back to its lane, with a reason `wait` answers ("returned <reason>"). The
-- lane plans again and offers the same key, which replaces the row (offer). Never during a push.
create or replace function merger_handoff.return_lane(items bigint[], why text)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
begin
    -- A reason, and the file it is about when it is about one file ("lint proofs/x.lean"): the lane plans again
    -- without that file (round 3), instead of offering the same row until its tries run out.
    if why is null or why !~ '^[a-z][a-z0-9-]{0,39}( (proofs|statements|reductions)/[A-Za-z0-9_.''-]+[.]lean)?$' then
        raise exception 'invalid return reason';
    end if;
    perform 1 from publisher where singleton for update;
    if exists (select from attempt) then
        return false;
    end if;
    update review set disposition = 'retry', returned_reason = why
        where id = any(items) and disposition is null and lane <> 'pr';
    return true;
end;
$$;

-- Never land a receipt (its entry hash) twice across site claims: true when another site row carrying one of this
-- row's entry hashes is merged, or undecided and filed earlier.
create or replace function merger_handoff.site_duplicate(item bigint)
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select exists (
        select from review r
        cross join lateral jsonb_array_elements(case when jsonb_typeof(r.receipts) = 'array'
                                                     then r.receipts else '[]'::jsonb end) e
        join review o on o.lane = 'site' and o.id <> r.id
                     and o.receipts @> jsonb_build_array(jsonb_build_object('entry', e ->> 'entry'))
        where r.id = item and r.lane = 'site' and coalesce(e ->> 'entry', '') <> ''
          and (o.disposition = 'merged' or (o.disposition is null and (o.filing_at, o.id) < (r.filing_at, r.id))));
$$;

-- A lane that has credited one landed row itself settles that row's credit (claim, then acknowledge_credit), so
-- batch and site credits never pile up to credit_stop. Unlike the batch claim, this one row is claimed whatever its
-- retry time.
create or replace function merger_handoff.claim_credit_lane(
    lane_name text, token uuid, batch_size integer, key text, revision merger_handoff.oid
) returns table (id bigint, lane text, ref_key text, head merger_handoff.oid, merge merger_handoff.oid, receipts jsonb)
language sql set search_path = merger_handoff, pg_catalog as $$
    with selected as (
        select c.review_id from credit c
        join review r on r.id = c.review_id and r.lane = lane_name and r.ref_key = key and r.head = revision
        where c.acknowledged_at is null and batch_size >= 1
        for update of c
    ), claimed as (
        update credit c set claim = token, next_attempt_at = statement_timestamp() + interval '5 minutes'
        from selected s where c.review_id = s.review_id and token is not null
        returning c.review_id, c.merge
    )
    select r.id, r.lane, r.ref_key, r.head, c.merge, r.receipts
    from claimed c join review r on r.id = c.review_id order by r.id;
$$;

-- The sole publisher's selection, per lane: frontier(batch_width)'s rows (first on every one of their paths across
-- lanes), the earliest batch_width of EACH lane. A deep backlog of one lane (thousands of PR rows during a drain) never
-- keeps the other lanes' rows out of the publisher's view; the publisher shares its width between them.
create or replace function merger_handoff.frontier_by_lane(batch_width integer)
returns setof merger_handoff.review language sql stable set search_path = merger_handoff, pg_catalog as $$
    with eligible as (
        select r.id, row_number() over (partition by r.lane order by r.filing_at, r.id) n
        from review r
        where r.disposition is null and r.id in (select merger_handoff.eligible())
    )
    select r.* from review r join eligible e on e.id = r.id
    where e.n <= greatest(0, least(batch_width, (select stage_members from effective_limits())))
    order by r.filing_at, r.id;
$$;

-- A batch or site lane settles the store's credit of the files it has actually credited, by the commit they landed in
-- and their paths (it knows both after a crash, a sweep or a claim that changed hands; never the whole row at once).
-- A row is acknowledged once every one of its files is settled. 'settled': every named file matched a landed row and
-- each such row is now acknowledged; 'partial': some of those rows still have files to settle; 'none': nothing matched.
create or replace function merger_handoff.settle_lane_items(lane_name text, landed_in merger_handoff.oid, items text[])
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    matched integer;
    open_rows integer;
begin
    if lane_name is null or lane_name not in ('batch', 'site') or items is null then
        raise exception 'invalid settle';
    end if;
    perform 1 from credit c join review r on r.id = c.review_id and r.lane = lane_name
        where c.merge = landed_in for update of c;
    update credit c set settled_paths = array(select distinct p from unnest(c.settled_paths || t.paths) p order by 1),
        -- ([batch]: the lane settles a file only once its credit is recorded at the site (tools/batch_pr.sh: CREDIT ok or
        -- "credited at merge", the paid marker), so its settle is final too. [site] settles first, then records the
        -- receipts' credit states at the site, then finalize_lane_items)
        final_paths = case when lane_name = 'batch'
                           then array(select distinct p from unnest(c.final_paths || t.paths) p order by 1)
                           else c.final_paths end
    from (select f.review_id, array_agg(f.path) paths
          from review_file f join review r on r.id = f.review_id and r.lane = lane_name
          join credit k on k.review_id = r.id and k.merge = landed_in
          where f.path = any(items) group by f.review_id) t
    where c.review_id = t.review_id and c.acknowledged_at is null;
    select count(distinct c.review_id) into matched
    from credit c join review r on r.id = c.review_id and r.lane = lane_name
    join review_file f on f.review_id = r.id and f.path = any(items)
    where c.merge = landed_in;
    update credit c set acknowledged_at = clock_timestamp(), claim = null
    from review r
    where r.id = c.review_id and r.lane = lane_name and c.merge = landed_in and c.acknowledged_at is null
      and not exists (select from review_file f where f.review_id = c.review_id and f.path <> all(c.settled_paths));
    select count(distinct c.review_id) into open_rows
    from credit c join review r on r.id = c.review_id and r.lane = lane_name
    join review_file f on f.review_id = r.id and f.path = any(items)
    where c.merge = landed_in and c.acknowledged_at is null;
    return case when matched = 0 then 'none' when open_rows = 0 then 'settled' else 'partial' end;
end;
$$;

-- Round 8: the lane has recorded these files' credit at the site (D1) too: a [site] run or sweep calls this after the
-- site's queue took the receipts' credit states (tools/site_batch.sh), with the commit they landed in and their paths, as
-- settle_lane_items. 'final': every matched row has every file final; 'partial': some still have files that are not;
-- 'none': nothing matched (unknown commit, or a row of the other lane). The 035 rollback refuses while a batch or site
-- credit is not acknowledged here AND final there: a receipt whose site credit is still owed after a rollback would be
-- postponed by every later sweep (a 028 store cannot name the publisher's landings), so a rollback must find none.
create or replace function merger_handoff.finalize_lane_items(lane_name text, landed_in merger_handoff.oid, items text[])
returns text language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    matched integer;
    open_rows integer;
begin
    if lane_name is null or lane_name not in ('batch', 'site') or items is null then
        raise exception 'invalid finalize';
    end if;
    perform 1 from credit c join review r on r.id = c.review_id and r.lane = lane_name
        where c.merge = landed_in for update of c;
    update credit c set final_paths = array(select distinct p from unnest(c.final_paths || t.paths) p order by 1)
    from (select f.review_id, array_agg(f.path) paths
          from review_file f join review r on r.id = f.review_id and r.lane = lane_name
          join credit k on k.review_id = r.id and k.merge = landed_in
          where f.path = any(items) group by f.review_id) t
    where c.review_id = t.review_id;
    select count(distinct c.review_id) into matched
    from credit c join review r on r.id = c.review_id and r.lane = lane_name
    join review_file f on f.review_id = r.id and f.path = any(items)
    where c.merge = landed_in;
    select count(distinct c.review_id) into open_rows
    from credit c join review r on r.id = c.review_id and r.lane = lane_name
    join review_file f on f.review_id = r.id and f.path = any(items)
    where c.merge = landed_in
      and exists (select from review_file g where g.review_id = c.review_id and g.path <> all(c.final_paths));
    return case when matched = 0 then 'none' when open_rows = 0 then 'final' else 'partial' end;
end;
$$;

-- Round 6: the durable record that a commit on main is the sole publisher's [batch] or [site] landing is this store, not a
-- GitHub read (7695359 read the publisher's journal ref, cached per run; a stale cache, a cold sweep and pre-trailer
-- landings each lost settlements). publisher_landings(commits): every one of these commits that a batch or site row
-- landed in, with its state: 'confirmed' (confirm() ran: the row's credit names it, settle_lane_items settles it) or
-- 'staged' (the merge of a batch or site member of the staged attempt: pushed perhaps, and confirm() not run yet, so
-- settle_lane_items answers 'none' until it has: the lanes keep that credit owed). Any other commit is not returned. The
-- lanes ask once per sweep for every commit they are about to credit (tools/batch_lib.sh publisher_landings_load).
create or replace function merger_handoff.publisher_landings(commits text[])
returns table (landing text, state text) language sql stable set search_path = merger_handoff, pg_catalog as $$
    select distinct c.merge::text, 'confirmed'
    from credit c join review r on r.id = c.review_id and r.lane in ('batch', 'site')
    where c.merge = any(commits)
    union
    select distinct m.merge, 'staged'
    from attempt a cross join lateral jsonb_to_recordset(a.members) m(id bigint, merge text)
    join review r on r.id = m.id and r.lane in ('batch', 'site')
    where m.merge = any(commits);
$$;

create or replace function merger_handoff.release_fenced(owner_tip merger_handoff.oid, journal_tip merger_handoff.oid)
returns boolean language plpgsql set search_path = merger_handoff, pg_catalog as $$
declare
    last_attempt timestamptz;
    sole_attempt boolean;
begin
    select attempted_at into last_attempt from publisher where singleton for update;
    select sole into sole_attempt from attempt where singleton;
    -- A sole-publisher attempt (staged by stage(plan, gap_seconds)), or any attempt while in use: hold at least the sole
    -- publisher's push kill (150 s, at most 300 s) plus margin, as a push may still land until then, even when the
    -- switch went off (admission(NULL) clears in_use) after the stage. Otherwise 028's 90 s.
    if owner_tip is null or last_attempt is null or last_attempt
           + make_interval(secs => (select case when in_use or coalesce(sole_attempt, false)
                                                then greatest(310, cooldown_seconds) else 90 end
                                    from effective_limits())) > clock_timestamp() then
        return false;
    end if;
    delete from attempt where singleton and owner_before <> owner_tip and owner_after <> owner_tip
        and journal_before is not distinct from journal_tip;
    if not found then
        return false;
    end if;
    update publisher set settled_at = clock_timestamp() where singleton;
    return true;
end;
$$;

-- 028 signature: PR-lane credits only (writer_credit.py credits PRs through credit.sh).
create or replace function merger_handoff.claim_credit(token uuid, batch_size integer)
returns table (id bigint, pr integer, head merger_handoff.oid, merge merger_handoff.oid)
language sql set search_path = merger_handoff, pg_catalog as $$
    with selected as (
        select c.review_id from credit c join review r on r.id = c.review_id and r.lane = 'pr'
        where c.acknowledged_at is null and c.next_attempt_at <= statement_timestamp()
        order by c.next_attempt_at, c.review_id
        limit greatest(0, least(batch_size, (select credit_claim_batch from effective_limits())))
        for update of c skip locked
    ), claimed as (
        update credit c set claim = token, next_attempt_at = statement_timestamp() + interval '5 minutes'
        from selected s where c.review_id = s.review_id and token is not null
        returning c.review_id, c.merge
    )
    select r.id, r.pr, r.head, c.merge from claimed c join review r on r.id = c.review_id order by r.id;
$$;

-- Credits of the batch and site lanes, settled with acknowledge_credit() like the PR lane.
create or replace function merger_handoff.claim_credit_lane(lane_name text, token uuid, batch_size integer)
returns table (id bigint, lane text, ref_key text, head merger_handoff.oid, merge merger_handoff.oid, receipts jsonb)
language sql set search_path = merger_handoff, pg_catalog as $$
    with selected as (
        select c.review_id from credit c join review r on r.id = c.review_id and r.lane = lane_name
        where c.acknowledged_at is null and c.next_attempt_at <= statement_timestamp()
        order by c.next_attempt_at, c.review_id
        limit greatest(0, least(batch_size, (select credit_claim_batch from effective_limits())))
        for update of c skip locked
    ), claimed as (
        update credit c set claim = token, next_attempt_at = statement_timestamp() + interval '5 minutes'
        from selected s where c.review_id = s.review_id and token is not null
        returning c.review_id, c.merge
    )
    select r.id, r.lane, r.ref_key, r.head, c.merge, r.receipts
    from claimed c join review r on r.id = c.review_id order by r.id;
$$;

create or replace function merger_handoff.cooled_down()
returns boolean language sql stable set search_path = merger_handoff, pg_catalog as $$
    select coalesce(greatest(attempted_at, settled_at)
                    + make_interval(secs => (select cooldown_seconds from effective_limits()))
                    <= statement_timestamp(), true)
        and not exists (select from attempt)
    from publisher where singleton;
$$;

-- Shadow rows are measurement only. Drop those older than the given age.
create or replace function merger_handoff.prune_shadow(older_than interval)
returns bigint language sql set search_path = merger_handoff, pg_catalog as $$
    with gone as (
        delete from review r where r.disposition = 'shadow' and r.offered_at < clock_timestamp() - older_than
            and not exists (select from credit c where c.review_id = r.id)
        returning 1
    ) select count(*) from gone;
$$;

-- Round 7: the store's schema, named explicitly (tools/writer_admission.py publisher-landings reads it; a store with 035's
-- tables but no row here, or an older revision, is an earlier 035 whose answers the lanes do not trust: unknown, never
-- "028"). Revision 7: publisher_landings(commits) and eligible() are present. Revision 8: per-file eligible() and
-- crossed(), credit.final_paths and finalize_lane_items() (the D1 side of a lane credit, which the rollback requires).
-- Revision 9: review.split_until and split_crossed() (a split row keeps its reservations until it is offered again).
-- Revision 10: review_file.seq / held / given_back, release_held(), cycle-only crossed() (holds never end by time).
create table if not exists merger_handoff.schema_version (
    migration text primary key check (migration ~ '^[0-9]{3}$'),
    revision integer not null check (revision >= 1)
);
insert into merger_handoff.schema_version (migration, revision) values ('035', 10)
    on conflict (migration) do update set revision = greatest(merger_handoff.schema_version.revision, excluded.revision);

revoke all on all tables in schema merger_handoff from public;
revoke all on all sequences in schema merger_handoff from public;
revoke execute on all functions in schema merger_handoff from public;

commit;
