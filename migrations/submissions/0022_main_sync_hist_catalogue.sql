-- main_sync_hist.catalogue: the tree ids of content/proposals and content/physics/problems per published commit of main
-- (tools/main_sync.py facts "catalogue"; lib/mainindex.ts MAIN_CATALOGUE_DIRS), read by the accept lane's admission
-- (lib/acceptadmit.ts catalogue_changed / catalogue_unknown). Rows from before: NULL (unknown: the admission defers).
-- Also added by lib/submitstore.ts init (HIST_COLUMNS) when missing; apply once: ALTER fails if the column exists.
ALTER TABLE main_sync_hist ADD COLUMN catalogue TEXT;
