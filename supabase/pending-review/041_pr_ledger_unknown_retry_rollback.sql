-- Disable OMA_LEDGER_UNKNOWN_PATHS and let enabled runs finish before rolling back 041.
-- Drops only retry scheduling; all observations, paths and publication holds remain intact.
begin;
drop table if exists merger_handoff.pr_ingest_unknown_retry;
commit;
