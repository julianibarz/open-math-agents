"""Optional 038 store regressions; requires OMA_TEST_HANDOFF_DB=1 and an applied 038.

Every case uses one transaction and rolls it back, including fixture resets and
identity restarts. An assertion/psql failure disconnects and rolls back as well.
No migrations, network requests, Git operations or permanent fixture writes.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from writer_admission import database_environment, literal

PSQL = ['psql', '-XAtq', '-v', 'ON_ERROR_STOP=1']
FILED = '2000-01-01T00:00:00Z'


def oid(number):
    return f'{number:040x}'


def wire(value):
    return literal(json.dumps(value)) + '::jsonb'


def file(path='proofs/a.lean', blob=10, **extra):
    return dict(path=path, blob=oid(blob), mode='new', **extra)


def pr(number=7, head=10, files=None, created=FILED):
    return dict(pr=number, head=oid(head), created_at=created, draft=False,
                files=[file()] if files is None else files)


FIXTURE = f"""
BEGIN;
SET LOCAL lock_timeout = '2s';
SET LOCAL statement_timeout = '20s';
SET LOCAL search_path = merger_handoff, pg_catalog;
TRUNCATE merger_handoff.review, merger_handoff.attempt,
         merger_handoff.pr_ingest_pr RESTART IDENTITY CASCADE;
UPDATE publisher SET attempted_at = NULL, settled_at = NULL,
                     admit_until = clock_timestamp() + interval '10 minutes';
UPDATE publisher_limits SET pending = 20000, stage_members = 500,
    credit_stop = 5000, in_use = true;
UPDATE pr_ingest_state SET mode = 'off', generation = 0, sweep = 0, cursor = NULL,
    scan_started = NULL, last_created = NULL, through_at = NULL, covered_at = NULL;

CREATE FUNCTION pg_temp.require(ok boolean, message text) RETURNS void
LANGUAGE plpgsql AS $$ BEGIN
    IF ok IS DISTINCT FROM true THEN RAISE EXCEPTION '%', message; END IF;
END $$;

-- Use the real scan/CAS/page API; only request construction is shared here.
CREATE FUNCTION pg_temp.ingest(prs jsonb, complete boolean DEFAULT true,
                              next_cursor text DEFAULT NULL, main text DEFAULT '{oid(1)}',
                              closed jsonb DEFAULT '[]'::jsonb)
RETURNS text LANGUAGE plpgsql AS $$
DECLARE s merger_handoff.pr_ingest_state;
BEGIN
    SELECT * INTO s FROM merger_handoff.pr_ingest_state;
    IF s.scan_started IS NULL THEN
        PERFORM merger_handoff.pr_ingest_begin(s.generation);
        SELECT * INTO s FROM merger_handoff.pr_ingest_state;
    END IF;
    RETURN merger_handoff.pr_ingest_page(jsonb_build_object(
        'generation', s.generation, 'cursor', s.cursor, 'main', main,
        'prs', prs, 'complete', complete, 'next_cursor', next_cursor, 'closed', closed));
END $$;

CREATE FUNCTION pg_temp.site(path text, filed timestamptz, receipt integer DEFAULT 1)
RETURNS text LANGUAGE sql AS $$
    SELECT merger_handoff.offer(jsonb_build_object(
        'lane', 'site', 'ref_key', 'c1:' || receipt::text, 'head', '{oid(90)}',
        'checked_base', '{oid(1)}', 'filing_at', filed, 'parents', '[]'::jsonb,
        'files', jsonb_build_array(jsonb_build_object('path', path, 'blob', '{oid(90)}', 'mode', 'new')),
        'landing', jsonb_build_object('claim', 'c1')));
$$;

CREATE FUNCTION pg_temp.checked(number integer, revision text, files jsonb)
RETURNS text LANGUAGE sql AS $$
    SELECT merger_handoff.offer(jsonb_build_object(
        'lane', 'batch', 'ref_key', number::text, 'head', revision,
        'checked_base', '{oid(1)}', 'filing_at', '{FILED}',
        'parents', jsonb_build_array(revision), 'files', files,
        'landing', jsonb_build_object('pr', number, 'author', 'fixture',
            'objects_ref', 'refs/pull/' || number::text || '/head',
            'message', '[batch] ' || jsonb_array_length(files)::text ||
                ' files from @fixture (#' || number::text || ')')));
$$;
"""


@unittest.skipUnless(os.environ.get('OMA_TEST_HANDOFF_DB') == '1', 'set OMA_TEST_HANDOFF_DB=1 for PostgreSQL tests')
class IngestStoreTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if shutil.which('psql') is None:
            raise unittest.SkipTest('psql unavailable')
        try:
            result = subprocess.run(PSQL, input="SELECT to_regprocedure('merger_handoff.pr_ingest_page(jsonb)') "
                                    "IS NOT NULL;", text=True, capture_output=True,
                                    env=database_environment(), timeout=8)
        except (OSError, ValueError, subprocess.SubprocessError):
            raise unittest.SkipTest('PostgreSQL fixture unavailable')
        if result.returncode or result.stdout.strip() != 't':
            raise unittest.SkipTest('PostgreSQL fixture with migration 038 unavailable')

    def check(self, body):
        result = subprocess.run(PSQL, input=FIXTURE + body + '\nROLLBACK;\n',
                                text=True, capture_output=True, env=database_environment(), timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_modes_watermark_and_unchecked_reservations(self):
        self.check(f"""
SELECT pg_temp.require(pg_temp.site('proofs/a.lean', '2001-01-01') = 'acknowledged', 'site offer');
SELECT pg_temp.require((SELECT count(*) = 1 FROM eligible()), 'off preserves existing eligibility');
SELECT pr_ingest_mode('shadow');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE intake_pending AND disposition = 'shadow'),
                       'shadow reservation is visible');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM pr_ingest_pending()), 'shadow is not checker work');
SELECT pg_temp.require((SELECT count(*) = 1 FROM eligible()), 'shadow must not block a site receipt');
SELECT pr_ingest_mode('use');
SELECT pg_temp.require((SELECT through_at IS NULL FROM pr_ingest_state), 'use starts with no watermark');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM eligible()), 'unknown watermark holds later receipts');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE intake_pending AND disposition IS NULL),
                       'shadow becomes live');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM eligible()), 'unchecked PR reserves but never publishes');
SELECT pg_temp.require((SELECT count(*) = 1 FROM pr_ingest_pending()), 'covered reservation is checker work');
SELECT pg_temp.require(pg_temp.site('proofs/other.lean', '2001-01-01', 2) = 'acknowledged', 'unrelated receipt');
SELECT pg_temp.require((SELECT count(*) = 1 FROM eligible()), 'covered unrelated receipt can proceed');
SELECT pr_ingest_mode('malformed');
SELECT pg_temp.require((SELECT mode = 'off' FROM pr_ingest_state), 'malformed means off');
SELECT pg_temp.require((SELECT count(*) = 2 FROM eligible()), 'off retires live reservations');
""")

    def test_boundary_second_waits_for_next_page_and_tail_uses_scan_start(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr()])}, false, 'cursor-1');
SELECT pg_temp.require((SELECT cursor = 'cursor-1' AND through_at = '{FILED}'::timestamptz - interval '1 microsecond'
                        FROM pr_ingest_state), 'cursor and conservative timestamp commit together');
SELECT pg_temp.site('proofs/site.lean', '{FILED}');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM eligible()), 'boundary-second receipt waits');
SELECT pg_temp.ingest({wire([pr(8, 11, [file('proofs/b.lean', 11)])])}, false, 'cursor-2');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM eligible()), 'another PR in the boundary second does not clear it');
CREATE TEMP TABLE sweep_start AS SELECT scan_started FROM pr_ingest_state;
SELECT pg_temp.ingest('[]'::jsonb);
SELECT pg_temp.require((SELECT cursor IS NULL AND scan_started IS NULL AND through_at =
    (SELECT scan_started FROM sweep_start) - interval '1 microsecond' FROM pr_ingest_state), 'tail covers scan start only');
SELECT pg_temp.require((SELECT count(*) = 1 FROM eligible()), 'completed scan releases the covered receipt');
""")

    def test_late_path_has_first_seen_time_across_heads_and_removed_paths_retire(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.ingest({wire([pr(head=11, files=[file(), file('proofs/b.lean', 11)])])});
SELECT pg_temp.require((SELECT filing_at = '{FILED}' FROM pr_ingest_path WHERE path = 'proofs/a.lean'),
                       'original path keeps PR creation time');
SELECT pg_temp.require((SELECT filing_at = first_seen AND filing_at > '{FILED}' FROM pr_ingest_path
                        WHERE path = 'proofs/b.lean'), 'new path cannot backdate');
CREATE TEMP TABLE late_filing AS SELECT filing_at FROM pr_ingest_path WHERE path = 'proofs/b.lean';
SELECT pg_temp.ingest({wire([pr(head=11, files=[file('proofs/b.lean', 11)])])});
SELECT pg_temp.require((SELECT filing_at = (SELECT filing_at FROM late_filing) FROM pr_ingest_path
                        WHERE path = 'proofs/b.lean'), 'rescan preserves first seen');
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE disposition IS NULL), 'only remaining current file holds');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM review WHERE head = '{oid(10)}' AND disposition IS NULL),
                       'superseded head cannot hold a path');
""")

    def test_rescan_keeps_reservation_when_main_changes(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr()])});
CREATE TEMP TABLE original AS SELECT r.id, r.checked_base, g.seq FROM review r
    JOIN review_file g ON g.review_id = r.id WHERE r.intake_pending;
SELECT pg_temp.ingest({wire([pr()])}, true, NULL, '{oid(2)}');
SELECT pg_temp.require((SELECT count(*) = 1 FROM review), 'rescan must not duplicate the row');
SELECT pg_temp.require((SELECT (r.id, r.checked_base, g.seq) = (o.id, o.checked_base, o.seq)
    FROM review r JOIN review_file g ON g.review_id = r.id CROSS JOIN original o), 'reservation identity is stable');
SELECT pg_temp.require((SELECT main = '{oid(2)}' FROM pr_ingest_file), 'dedupe observation records current main');
""")

    def test_restart_keeps_coverage_and_only_positive_closure_releases(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.ingest({wire([pr()])}, false, 'resume-here');
CREATE TEMP TABLE coverage AS SELECT through_at, covered_at FROM pr_ingest_state;
SELECT pr_ingest_restart((SELECT generation FROM pr_ingest_state));
SELECT pg_temp.require((SELECT cursor IS NULL AND scan_started IS NULL AND
    (through_at, covered_at) = (SELECT through_at, covered_at FROM coverage)
    FROM pr_ingest_state), 'restart discards cursor but never invents coverage');
SELECT pg_temp.ingest('[]'::jsonb);
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE disposition IS NULL),
                       'absence from a listing is not positive closure');
SELECT pg_temp.ingest('[]'::jsonb, true, NULL, '{oid(1)}', {wire([dict(pr=7, head=oid(99))])});
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE disposition IS NULL),
                       'closure of a different head cannot release this reservation');
SELECT pg_temp.ingest('[]'::jsonb, true, NULL, '{oid(1)}', {wire([dict(pr=7, head=oid(10))])});
SELECT pg_temp.require(NOT EXISTS (SELECT FROM review WHERE disposition IS NULL),
                       'positive closure releases the exact reservation');
""")

    def test_checked_batch_preserves_shared_rank_ahead_of_same_second_site(self):
        files = [file(), file('proofs/b.lean', 11)]
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr(files=files)])});
SELECT pg_temp.require((SELECT count(DISTINCT seq) = 1 FROM review_file), 'co-filed PR paths have one shared rank');
CREATE TEMP TABLE reserved_rank AS SELECT min(seq) AS seq FROM review_file;
SELECT pg_temp.site('proofs/a.lean', '{FILED}');
SELECT pg_temp.require(pg_temp.checked(7, '{oid(10)}', {wire(files)}) = 'acknowledged', 'checked batch handoff');
SELECT pg_temp.require((SELECT bool_and(g.seq = (SELECT seq FROM reserved_rank)) FROM review_file g
    JOIN review r ON r.id = g.review_id WHERE NOT r.intake_pending AND r.lane = 'batch'), 'handoff preserves tie-break');
SELECT pg_temp.require((SELECT count(*) = 1 FROM eligible() e JOIN review r ON r.id = e
    WHERE r.lane = 'batch' AND NOT r.intake_pending), 'checked batch wins the same-second tie');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM eligible() e JOIN review r ON r.id = e WHERE r.lane = 'site'),
                       'site cannot overtake during transfer');
SELECT pg_temp.ingest({wire([pr(files=files)])}, true, NULL, '{oid(2)}');
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE NOT intake_pending AND lane = 'batch'
                        AND disposition IS NULL), 'rescan retains accepted evidence');
SELECT pg_temp.require((SELECT bool_and(g.seq = (SELECT seq FROM reserved_rank)) FROM review_file g
    JOIN review r ON r.id = g.review_id WHERE NOT r.intake_pending AND r.lane = 'batch'), 'rescan keeps transferred rank');
""")

    def test_cas_and_invalid_file_do_not_advance_or_partially_ingest(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pr_ingest_begin((SELECT generation FROM pr_ingest_state));
CREATE TEMP TABLE before_state AS SELECT to_jsonb(s) AS value FROM pr_ingest_state s;
DO $$ BEGIN
    BEGIN
        PERFORM pr_ingest_page(jsonb_build_object('generation', -1, 'cursor', NULL,
            'main', '{oid(1)}', 'prs', {wire([pr()])}, 'complete', true, 'next_cursor', NULL));
        RAISE EXCEPTION 'stale page unexpectedly succeeded';
    EXCEPTION WHEN OTHERS THEN
        IF SQLERRM <> 'stale intake page' THEN RAISE; END IF;
    END;
END $$;
DO $$ BEGIN
    BEGIN
        PERFORM pg_temp.ingest({wire([pr(files=[file(), dict(path='statements/b.lean', blob=oid(11), mode='replace')])])});
        RAISE EXCEPTION 'invalid file unexpectedly succeeded';
    EXCEPTION WHEN check_violation THEN NULL;
    END;
END $$;
SELECT pg_temp.require((SELECT to_jsonb(s) = (SELECT value FROM before_state) FROM pr_ingest_state s),
                       'failed page must keep its cursor and watermark');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM pr_ingest_pr) AND NOT EXISTS (SELECT FROM review),
                       'failed page has no observations or rows');
SELECT pg_temp.require(pg_temp.ingest({wire([pr()])}) = 'complete', 'retry succeeds from the same durable cursor');
""")

    def test_closed_admission_allows_intake_but_not_checked_handoff(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
UPDATE publisher SET admit_until = NULL;
SELECT pg_temp.require(pg_temp.ingest({wire([pr()])}) = 'complete', 'intake must work before publisher admission opens');
SELECT pg_temp.require(pg_temp.checked(7, '{oid(10)}', {wire([file()])}) = 'closed',
                       'checked offers still honor admission');
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE intake_pending AND disposition IS NULL),
                       'closed handoff preserves the reservation');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM review WHERE NOT intake_pending), 'closed handoff stores no checked row');
UPDATE publisher SET admit_until = clock_timestamp() + interval '10 minutes';
SELECT pg_temp.require(pg_temp.checked(7, '{oid(10)}', {wire([file()])}) = 'acknowledged',
                       'same checked offer can retry when admission opens');
""")

    def test_raw_reservations_do_not_consume_checked_offer_capacity(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
UPDATE publisher_limits SET pending = 1;
SELECT pg_temp.require(pg_temp.ingest({wire([pr(), pr(8, 11, [file('proofs/b.lean', 11)])])}) = 'complete',
                       'two raw reservations exceed the checked limit without stalling intake');
SELECT pg_temp.require((SELECT count(*) = 2 FROM review WHERE intake_pending AND disposition IS NULL),
                       'both raw files are durably queued');
SELECT pg_temp.require(pg_temp.checked(7, '{oid(10)}', {wire([file()])}) = 'acknowledged',
                       'raw siblings do not occupy checked capacity');
SELECT pg_temp.require(pg_temp.checked(8, '{oid(11)}', {wire([file('proofs/b.lean', 11)])}) = 'full',
                       'a second checked offer still hits the limit');
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE NOT intake_pending AND disposition IS NULL),
                       'checked limit permits only one owner');
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE intake_pending AND pr = 8 AND disposition IS NULL),
                       'full checked handoff leaves its raw reservation intact');
""")

    def test_failed_checked_rescan_preserves_the_pending_owner(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.checked(7, '{oid(10)}', {wire([file()])});
SELECT pr_ingest_begin((SELECT generation FROM pr_ingest_state));
CREATE TEMP TABLE before_state AS SELECT to_jsonb(s) AS value FROM pr_ingest_state s;
UPDATE publisher SET admit_until = NULL;
DO $$ BEGIN
    BEGIN
        PERFORM pg_temp.ingest({wire([pr()])});
        RAISE EXCEPTION 'closed rescan unexpectedly succeeded';
    EXCEPTION WHEN OTHERS THEN
        IF SQLERRM <> 'checked re-offer refused: closed' THEN RAISE; END IF;
    END;
END $$;
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE NOT intake_pending AND disposition IS NULL),
                       'failed refile cannot lose the pending checked owner');
SELECT pg_temp.require((SELECT returned_reason = 'checked-handoff' FROM review WHERE intake_pending),
                       'failed refile keeps its prior transfer');
SELECT pg_temp.require((SELECT to_jsonb(s) = (SELECT value FROM before_state) FROM pr_ingest_state s),
                       'failed refile does not advance');
""")

    def test_legacy_unknown_time_is_transferred_without_bootstrap_deadlock(self):
        checked = dict(pr=7, head=oid(10), checked_base=oid(1), policy_tree=oid(2),
                       path='proofs/a.lean', blob=oid(10), mode='new',
                       queue_row=f'1\t{oid(10)}\t1\turl\ttime\tsuccess\tcheck-proof #7')
        self.check(f"""
SELECT pg_temp.require(offer_035({wire(checked)}) = 'acknowledged', 'legacy checked offer');
SELECT pg_temp.require((SELECT NOT filing_known FROM review), 'legacy fixture has unknown filing time');
SELECT pr_ingest_mode('use');
SELECT pg_temp.require(pg_temp.ingest({wire([pr()])}) = 'complete', 'bootstrap can consume the legacy row');
SELECT pg_temp.require((SELECT disposition IS NULL AND filing_known AND filing_at = '{FILED}'
                        FROM review WHERE lane = 'pr'), 'legacy checked evidence keeps its real place');
SELECT pg_temp.require((SELECT count(*) = 1 FROM eligible()), 'legacy row is publishable after coverage');
""")

    def test_shadow_pruning_preserves_observation_and_rescan_recreates_row(self):
        self.check(f"""
SELECT pr_ingest_mode('shadow');
SELECT pg_temp.ingest({wire([pr()])});
UPDATE review SET offered_at = clock_timestamp() - interval '1 day';
SELECT pg_temp.require(prune_shadow(interval '1 hour') = 1, '035 shadow pruning remains compatible');
SELECT pg_temp.require((SELECT review_id IS NULL FROM pr_ingest_file), 'observation survives shadow pruning');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE disposition = 'shadow'), 'rescan recreates shadow row');
SELECT pg_temp.require((SELECT filing_at = '{FILED}' FROM pr_ingest_path), 'prune never resets filing time');
""")

    def test_rejection_is_exact_head_and_survives_rescan(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.require(NOT pr_ingest_reject(7, '{oid(99)}', 'proofs/a.lean', 'lint'), 'wrong head cannot reject');
SELECT pg_temp.require(pr_ingest_reject(7, '{oid(10)}', 'proofs/a.lean', 'lint'), 'known file can be rejected');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.require((SELECT reason = 'lint' AND resolution = 'lint' FROM pr_ingest_file),
                       'rescan does not forget a checker rejection');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM review WHERE disposition IS NULL), 'rejected file no longer holds');
SELECT pg_temp.ingest({wire([pr(head=11, files=[file(blob=11)])])});
SELECT pg_temp.require((SELECT reason IS NULL AND resolution IS NULL FROM pr_ingest_file WHERE head = '{oid(11)}'),
                       'another head requires a new decision');
SELECT pg_temp.require((SELECT count(*) = 1 FROM review WHERE disposition IS NULL), 'new head reserves its place');
""")

    def test_exclusions_record_reason_and_retire_a_checked_owner(self):
        self.check(f"""
SELECT pr_ingest_mode('use');
SELECT pg_temp.ingest({wire([pr()])});
SELECT pg_temp.checked(7, '{oid(10)}', {wire([file()])});
SELECT pg_temp.ingest({wire([pr(files=[file(reason='path-on-main')])])}, true, NULL, '{oid(2)}');
SELECT pg_temp.require((SELECT reason = 'path-on-main' AND review_id IS NULL FROM pr_ingest_file),
                       'dedupe records the reason and does not queue the file');
SELECT pg_temp.require(NOT EXISTS (SELECT FROM review WHERE disposition IS NULL), 'deduped checked owner cannot block forever');
SELECT pg_temp.site('proofs/a.lean', '2001-01-01');
SELECT pg_temp.require((SELECT count(*) = 1 FROM eligible()), 'later receipt has no hidden stale owner');
""")


if __name__ == '__main__':
    unittest.main()
