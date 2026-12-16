#!/usr/bin/env bash
# 16 Dec: live refs through GraphQL first (.github/merger-api-refs) and no PR head / merge ref Git reads while GitHub
# refuses them (.github/merger-git-reads 'auto', verdict_one.sh git_reads_paused).
set -u
cd "$(dirname "$0")/.."
fail=0; ok() { echo "ok: $*"; }; bad() { echo "FAIL: $*"; fail=1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
# --- verify_writer_head.py api_refs: same lines as a Git ref read, only for a live open head
python3 -I - <<'PY' || fail=1
import json, sys
sys.path.insert(0, "tools")
from verify_writer_head import api_refs
H = "a" * 40; M = "b" * 40; O = "https://github.com/o/r"
def pr(n, **kw):
    d = dict(number=n, state="OPEN", isDraft=False, baseRefName="main", headRefOid=H, headRefName="x",
             headRef=dict(name="x", target=dict(__typename="Commit", oid=H)))
    d.update(kw); return d
def reply(**prs):
    return lambda body: json.dumps({"data": {"repository": dict(nameWithOwner="o/r",
        main=dict(name="main", target=dict(__typename="Commit", oid=M)), **prs)}})
def check(name, cond):
    print(("ok: " if cond else "FAIL: ") + name)
    if not cond: sys.exit(1)
r = api_refs(O, "o/r", ["refs/heads/main", "refs/pull/7/head"], run=reply(p7=pr(7)))
check("open head and main listed", r == {"refs/heads/main": M, "refs/pull/7/head": H})
check("closed PR omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, state="CLOSED"))) == {})
check("draft omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, isDraft=True))) == {})
check("branch moved past headRefOid omitted", api_refs(O, "o/r", ["refs/pull/7/head"],
      run=reply(p7=pr(7, headRef=dict(name="x", target=dict(__typename="Commit", oid="c" * 40))))) == {})
check("deleted head branch omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, headRef=None))) == {})
check("other base omitted", api_refs(O, "o/r", ["refs/pull/7/head"], run=reply(p7=pr(7, baseRefName="dev"))) == {})
for name, run in [("errors", lambda b: json.dumps({"errors": [{"message": "x"}], "data": None})),
                  ("other repo", lambda b: json.dumps({"data": {"repository": {"nameWithOwner": "x/y"}}})),
                  ("not json", lambda b: "<html>")]:
    try:
        api_refs(O, "o/r", ["refs/heads/main"], run=run); check(name + " raises", False)
    except (ValueError, KeyError, TypeError):
        check(name + " raises", True)
for refs in (["refs/pull/7/merge"], ["refs/heads/dev"], []):
    try:
        api_refs(O, "o/r", refs, run=reply()); check("bad ref %r refused" % refs, False)
    except ValueError:
        check("bad ref %r refused" % refs, True)
try:
    api_refs("https://evil/o/r", "o/r", ["refs/heads/main"], run=reply()); check("origin mismatch refused", False)
except ValueError:
    check("origin mismatch refused", True)
PY
# --- git_reads_paused
eval "$(sed -n '/^git_read_note() {/,/^}/p;/^git_reads_paused() {/,/^}/p' tools/verdict_one.sh)"
WS=$T/ws; mkdir -p "$WS/base/.github"; echo auto > "$WS/base/.github/merger-git-reads"
F=$T/git-reads.tsv
paused() { ( export GITHUB_WORKSPACE=$WS OMA_GITREAD_FILE=$F PR=${1:-123}; git_reads_paused ) && echo yes || echo no; }
now=$(date -u +%s)
printf '%s F\n%s F\n' $((now-20)) $((now-10)) > "$F"
[[ $(paused) == no ]] && ok "2 failures: Git reads go on" || bad "paused after 2"
printf '%s F\n' $((now-5)) >> "$F"; rm -f "$F.probe"
[[ $(paused) == no ]] && ok "3 failures: the first review is the probe (Git)" || bad "no probe"
[[ $(paused) == yes ]] && ok "3 failures: next review skips Git" || bad "not paused"
[[ $(paused 120) == no ]] && ok "PR ending in 0 keeps Git (comparison group)" || bad "control group paused"
touch -d "@$((now-100))" "$F.probe"
[[ $(paused) == no && $(paused) == yes ]] && ok "probe again after 90 s, then paused" || bad "probe timing"
( export OMA_GITREAD_FILE=$F; git_read_note S )
[[ $(paused) == no ]] && ok "a success after the last failure ends the pause" || bad "success ignored"
printf '%s F\n%s F\n%s F\n' $((now-400)) $((now-390)) $((now-380)) > "$F"
[[ $(paused) == no ]] && ok "failures older than 300 s do not count" || bad "old failures counted"
printf '%s F\n%s F\n%s F\n' $((now-3)) $((now-2)) $((now-1)) > "$F"; touch "$F.probe"
[[ $(paused) == yes ]] && ok "fresh failures: paused" || bad "fresh"
echo off > "$WS/base/.github/merger-git-reads"; [[ $(paused) == no ]] && ok "switch off: Git as before" || bad "switch off"
rm -f "$WS/base/.github/merger-git-reads"; [[ $(paused) == no ]] && ok "switch absent: Git as before" || bad "switch absent"
# --- wiring
grep -q 'if (( GIT_READS_PAUSED )); then' tools/verdict_one.sh && grep -q 'elif (( ! GIT_READS_PAUSED )) &&' tools/verdict_one.sh &&
  grep -q 'git_reads_paused && GIT_READS_PAUSED=1' tools/verdict_one.sh && ok "verdict_one: both fetches skipped while paused" || bad "verdict wiring"
grep -q -- '--api-refs "refs/pull/$PR/head"' tools/git_merge.sh && grep -q -- '--api-refs "${group_refs\[@\]}" > gm_live_refs' tools/git_merge.sh &&
  grep -q 'timeout -k 5 "${GM_HEAD_FETCH_TIMEOUT:-60}" $G fetch -q --no-tags --depth 1 origin "refs/pull/$PR/head"' tools/git_merge.sh &&
  ok "git_merge: API head check, API live refs fallback, bounded head fetch" || bad "git_merge wiring"
grep -q -- '--api-refs refs/heads/main' tools/merger_loop.sh && grep -q 'OMA_GITREAD_FILE="$ROOT/git-reads.tsv"' tools/merger_loop.sh &&
  ok "merger_loop: refresh asks the API whether main moved; workers get the read log" || bad "loop wiring"
# --- git_merge verify_current_head: an API match returns before any Git read
mkdir -p "$T/gm/base/tools" "$T/gm/base/.github"; echo on > "$T/gm/base/.github/merger-api-refs"
cat > "$T/gm/base/tools/verify_writer_head.py" <<'PY'
import os, sys
print(os.environ["FAKE"] + "\trefs/pull/" + os.environ["PR"] + "/head") if sys.argv[1] == "--api-refs" else sys.exit(1)
PY
eval "$(sed -n '/^api_refs_on() {/,/^}/p;/^verify_current_head() {/,/^}/p' tools/git_merge.sh)"
G="false"
r=$(cd "$T/gm"; GITHUB_WORKSPACE=$T/gm PR=5 HEAD_SHA=$(printf 'd%.0s' {1..40}) FAKE=$(printf 'd%.0s' {1..40}) verify_current_head 2>/dev/null; echo $?)
[[ $r == 0 ]] && ok "API match: head confirmed without Git" || bad "api match rc $r"
r=$(cd "$T/gm"; GITHUB_WORKSPACE=$T/gm PR=5 HEAD_SHA=$(printf 'd%.0s' {1..40}) FAKE=$(printf 'e%.0s' {1..40}) verify_current_head 2>/dev/null; echo $?)
[[ $r != 0 ]] && ok "API disagreement: Git decides (here unreadable -> not confirmed)" || bad "api mismatch accepted"
(( fail == 0 )) && echo "merger api refs: all checks passed"
exit $fail
