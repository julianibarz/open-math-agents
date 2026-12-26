-- The submissions database (production: oma-submissions, binding SUBMISSIONS): main_sync_between, the commits of main
-- strictly between two published commits (a delta's "between", tools/main_sync.py), each with the published commit before
-- and after it and the load_gen it was written under, read by the accept lane's admission (lib/acceptadmit.ts betweenRow)
-- only while OMA_ACCEPT_BETWEEN is "2". Number: take the next free one. Apply only on the owner's yes.
--
-- Not needed for anything: lib/submitstore.ts mainBetween creates it (CREATE ... IF NOT EXISTS) on its first write, which
-- happens only once OMA_ACCEPT_BETWEEN is "1" or "2"; init never does. Safe in any order, any number of times.
CREATE TABLE IF NOT EXISTS main_sync_between (commit_sha TEXT PRIMARY KEY, before_sha TEXT NOT NULL, after_sha TEXT NOT NULL,
  load_gen INTEGER NOT NULL) WITHOUT ROWID;
