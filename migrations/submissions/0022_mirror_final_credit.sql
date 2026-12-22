-- Build C, default off. Schema marker only, following migration 0015:
-- D1 has no ADD COLUMN IF NOT EXISTS, and the accept action may upgrade before migrations run.
-- lib/acceptshadow.ts ensureAcceptCreditSchema (enabled only) owns these idempotent, additive column upgrades:
--   credit_stage TEXT CHECK (credit_stage IN ('provisional', 'final', 'revoked'))
--   credit_reason TEXT (withdrawal's fixed reason)
-- All default NULL; legacy rows retain their existing rules. No award is backfilled or revoked.
-- This migration is safe in either order with the runtime upgrade, including repeat application.
SELECT 1 WHERE 0;
