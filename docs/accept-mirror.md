# Mirror-final credit (build C)

`OMA_MIRROR_FINAL_CREDIT` defaults to `0`. Requested enablement is refused, with a
fixed log message and legacy credit behavior retained, unless build F is enabled
(`OMA_PUBLISHER_MIRROR=1`) and deployment explicitly asserts exclusive main ownership
(`OMA_MAIN_WRITER=sole-publisher`). The latter must only be set after other main
writers are fenced; the Worker cannot inspect repository permissions.

Enabled live accepts carry PROVISIONAL credit with no points or expiry. A verified,
correctly attributed landing transitions credit to FINAL, and the existing sweep
pays it. Explicit abandonment/conflict or an enabled mismatching recheck can revoke
only provisional credit. Final credit and earned points never decrease.

Build F is the only finalization producer. It owns a durable pre-accept handoff,
post-push notifications, restoration of Git objects, and restart recovery from its
own journal. C supplies `tools/accept_mirror.py::finalize_landed` and
`tools/accept_mirror.sh finalize`. Each receipt is independent; receipt bytes are
read by Git blob ID, and correctly attributed historical landings remain eligible
after replacement on main. C never reads working-tree receipt bytes or publishes.

F must persist `push_confirmed_main: L` after its push result or immediate
`ls-remote` confirms that remote `refs/heads/main` became exactly L. C requires
that confirmation and checks that L remains an ancestor of the indexed tip U,
without a commit-count or age cutoff. Unconfirmed entries remain retryable;
side-branch reachability alone cannot establish a landing.

The full function/CLI schema, commit attribution format, acknowledgement/retry
rules, authorization and deployment requirements are in
[NOTES.md — Finalization interface (for the publisher, build F)](../NOTES.md#finalization-interface-for-the-publisher-build-f).
This supersedes round 2's path/blob/commit-only input and `prepare`/`reconcile` commands.

There are no C finalization hooks in `site_batch.sh` or workflows. Those files are
restored to `dc3e425`. With C off, legacy acceptance/recheck does not create or read
C's lifecycle columns, and legacy response shapes are preserved. Previously
persisted provisional/revoked records remain unpayable on rollback. Keep the
standalone credit audit's explicit C mode when inspecting such records; the audit
workflow itself retains its baseline configuration.
