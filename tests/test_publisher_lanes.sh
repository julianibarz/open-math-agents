#!/usr/bin/env bash
# PB4 (.github/publisher-lanes): the lanes' shared pieces in tools/batch_lib.sh, against a stubbed decision-store CLI
# (tools/writer_admission.py offer-lane / wait): the control file's reading, an offer and its wait (merged, returned,
# timeout, a refused offer, conflict and a store that fails for a moment), the [site] subject of the publisher's
# aggregated commit, and the site handoff's outbox (written before the offer, replayed idempotently by claim and entry
# hash, a lost reply from the site sent again, compaction). Run: bash tests/test_publisher_lanes.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d); trap 'rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
WS="$fx/ws"; BC="$fx/bc"; ROOT=$here; mkdir -p "$BC"
git init -q -b main "$WS"; echo x > "$WS/x"; git -C "$WS" add -A; git -C "$WS" commit -qm base
source "$here/tools/batch_lib.sh"

# --- the control file -------------------------------------------------------------------------------------------------
ctl() { mkdir -p "$WS/.github"; if [[ $1 == none ]]; then git -C "$WS" rm -q -f --ignore-unmatch .github/publisher-lanes; else printf '%s\n' "$1" > "$WS/.github/publisher-lanes"; git -C "$WS" add -A; fi; git -C "$WS" commit -qm ctl --allow-empty; }
ctl none;                                    ! publisher_lanes_on HEAD || fail "no control file: on"
ctl "use $(( $(date +%s) + 3600 ))";         publisher_lanes_on HEAD || fail "use <future>: off"
ctl "use $(( $(date +%s) - 1 ))";            ! publisher_lanes_on HEAD || fail "use <past>: on"
ctl "off $(( $(date +%s) + 3600 ))";         ! publisher_lanes_on HEAD || fail "off: on"
ctl "shadow $(( $(date +%s) + 3600 ))";      ! publisher_lanes_on HEAD || fail "shadow: on"
ctl "use soon";                              ! publisher_lanes_on HEAD || fail "use <garbage>: on"
! publisher_lanes_on "" || fail "no commit: on"

# --- offer and wait, with a scripted CLI --------------------------------------------------------------------------------
# $fx/offer: offer-lane's answer; $fx/waits: one answer per wait (none left: timeout); every call logged
cat > "$fx/cli.sh" <<EOF
#!/usr/bin/env bash
echo "\$*" >> "$fx/calls"
case \$1 in
  offer-lane) [[ -f \$6 ]] || { echo "no request" >&2; exit 2; }; cat "$fx/offer" ;;
  wait) a=\$(head -1 "$fx/waits" 2>/dev/null); sed -i 1d "$fx/waits" 2>/dev/null; [[ \$a == FAIL ]] && exit 1; echo "\${a:-timeout}" ;;
esac
EOF
chmod +x "$fx/cli.sh"; export PUBLISHER_CLI="bash $fx/cli.sh" LANE_WAIT_SLICE=1
echo '{"files": []}' > "$fx/req.json"
ow() { : > "$fx/calls"; printf '%s\n' "$1" > "$fx/offer"; printf '%s' "$2" > "$fx/waits"; lane_offer_wait batch 7 "$(printf 'a%.0s' {1..40})" 2026-12-01T00:00:00Z "$fx/req.json" "${3:-30}"; }
M=$(printf 'b%.0s' {1..40}); M=${M//b/0}; M=1${M:1}
[[ $(ow acknowledged "merged $M"$'\n') == "merged $M" ]] || fail "merged: $(ow acknowledged "merged $M"$'\n')"
grep -q "^offer-lane batch 7 a\{40\} 2026-12-01T00:00:00Z $fx/req.json$" "$fx/calls" || fail "offer-lane arguments: $(cat "$fx/calls")"
grep -q "^wait batch 7 a\{40\} 1$" "$fx/calls" || fail "wait arguments (slice): $(cat "$fx/calls")"
[[ $(ow acknowledged $'returned inputs: proofs/x.lean on main\n') == "returned inputs: proofs/x.lean on main" ]] || fail "returned"
[[ $(ow acknowledged $'timeout\ntimeout\n' 2) == timeout ]] || fail "timeout"
(( $(grep -c '^wait ' "$fx/calls") >= 2 )) || fail "timeout: the budget is waited for in slices: $(cat "$fx/calls")"
[[ $(ow acknowledged "timeout"$'\n'"merged $M"$'\n') == "merged $M" ]] || fail "merged after a slice timed out"
[[ $(ow acknowledged $'FAIL\ngarbage\n'"merged $M"$'\n' 30) == "merged $M" ]] || fail "a failing store is asked again within the budget"
for d in full closed retry; do [[ $(ow "$d" "") == "refused $d" ]] || fail "offer $d"; ! grep -q '^wait' "$fx/calls" || fail "offer $d: waited"; done
[[ $(ow "" "") == "refused error" ]] || fail "offer printing nothing"
[[ $(ow conflict "merged $M"$'\n') == "merged $M" ]] || fail "conflict: the stored row is waited for"
[[ $(ow merged "merged $M"$'\n') == "merged $M" ]] || fail "decided already: its commit read by wait"
[[ $(ow acknowledged $'merged nonsense\n'"merged $M"$'\n') == "merged $M" ]] || fail "a merged line without a commit id is not believed"

# --- the publisher's aggregated [site] subject ---------------------------------------------------------------------------
[[ $(site_subject_claims '[site] 3 files (claim c12)') == c12 ]] || fail "one claim"
[[ $(site_subject_claims '[site] 9 files (claims c12 c13 c140)') == c12,c13,c140 ]] || fail "several claims"
[[ -z $(site_subject_claims '[site] 9 files (claims c12 x13)') && -z $(site_subject_claims 'fix (#12)') && -z $(site_subject_claims '[site] 2 files (claim c1) extra') ]] ||
  fail "not a landing subject"

# --- the outbox -------------------------------------------------------------------------------------------------------------
export SITE_OUTBOX="$fx/outbox.tsv"
E1=$(printf 'e1' | sha256sum | cut -d' ' -f1); E2=$(printf 'e2' | sha256sum | cut -d' ' -f1); E3=$(printf 'e3' | sha256sum | cut -d' ' -f1)
K1=$(printf '%040d' 1); K2=$(printf '%040d' 2)
# (the publisher's commit the store names: in this clone, with each receipt's Receipt: line and file, as the replay
# checks them there before it believes a landing (round 4))
mkdir -p "$WS/statements" "$WS/proofs"; echo a > "$WS/statements/a.lean"; echo pa > "$WS/proofs/a.lean"
git -C "$WS" add statements/a.lean proofs/a.lean
git -C "$WS" commit -qm "[site] 2 files (claims c1 c3)"$'\n\n'"Receipt: 11 statements/a.lean h $E1"$'\n'"Receipt: 12 proofs/a.lean h $E2"$'\n'"Receipt: 21 statements/a.lean h $E1"$'\n'"Receipt: 22 proofs/a.lean h $E2"
M=$(git -C "$WS" rev-parse HEAD)
printf '%s\n' "11 $E1 statements/a.lean" "12 $E2 proofs/a.lean" | outbox_put offered c1 "$K1" - || fail "outbox_put"
printf '%s\n' "13 $E3 proofs/b.lean" | outbox_put offered c2 "$K2" - || fail "outbox_put c2"
[[ $(outbox_offered_elsewhere c9 "$E1") == "c1 $K1" ]] || fail "offered elsewhere: $(outbox_offered_elsewhere c9 "$E1")"
[[ -z $(outbox_offered_elsewhere c1 "$E1") ]] || fail "offered by the same claim is not elsewhere"
[[ -z $(outbox_offered_elsewhere c9 -) ]] || fail "no entry hash: nothing matched"
# the site (queue_api, the caller's): $fx/site: "lost" (the reply lost: no answer, the report applied), else answers
# ok true for every seq, except the seqs in $fx/gone (no longer held by that claim: ok false). Applied reports in sitelog.
queue_api() {
  local m; m=$(head -1 "$fx/site" 2>/dev/null); sed -i 1d "$fx/site" 2>/dev/null
  jq -c '.' <<< "$1" >> "$fx/sitelog"
  [[ $m == lost ]] && return 1
  jq -c --slurpfile g <(cat "$fx/gone" 2>/dev/null) '{results: [.results[] | {seq, ok: (.seq as $s | $g | any(. == $s) | not)}]}' <<< "$1"
}
: > "$fx/gone"; : > "$fx/sitelog"
# c1's row merged in the store, c2's not decided yet; the first report's reply is lost
printf '%s\n' "merged $M" timeout > "$fx/waits"; echo lost > "$fx/site"
outbox_replay 1
[[ $(outbox_latest | awk -F'\t' '$3 == "c1" { print $2 }' | sort -u) == merged ]] || fail "replay 1: c1 merged, not yet acknowledged: $(outbox_latest)"
[[ $(outbox_latest | awk -F'\t' '$3 == "c2" { print $2 }') == offered ]] || fail "replay 1: c2 still offered"
[[ $(jq -c 'select(.claim == "c1") | .results' "$fx/sitelog") == "[{\"seq\":11,\"outcome\":\"landed\",\"sha\":\"$M\"},{\"seq\":12,\"outcome\":\"landed\",\"sha\":\"$M\"}]" ]] ||
  fail "the landing reported under its claim: $(cat "$fx/sitelog")"
# replay 2: the same report again (the site answers ok to the same landing), c2 returned by the store
printf '%s\n' "returned filed later" > "$fx/waits"; : > "$fx/site"; : > "$fx/sitelog"
outbox_replay 1
grep -q "	reported	c1	" "$SITE_OUTBOX" 2>/dev/null && fail "replay 2: compaction left a reported row"
[[ -z $(outbox_latest | awk -F'\t' '$3 == "c1"') ]] || fail "replay 2: c1 still open: $(outbox_latest)"
[[ $(wc -l < "$fx/sitelog") == 1 ]] || fail "replay 2: one report"
# compacted: nothing open is left, and a third replay asks nothing of anyone
[[ ! -s $SITE_OUTBOX ]] || fail "compaction: $(cat "$SITE_OUTBOX")"
: > "$fx/calls"; : > "$fx/sitelog"; outbox_replay 1
[[ ! -s $fx/calls && ! -s $fx/sitelog ]] || fail "replay 3 did something: $(cat "$fx/calls" "$fx/sitelog")"
# the same (claim, entry) offered twice (an offer repeated after a lost answer) is one row; merged under one claim, a seq
# the site no longer holds there is handed to the claim that holds it now (ok false), never reported twice
printf '%s\n' "21 $E1 statements/a.lean" | outbox_put offered c3 "$K1" -
printf '%s\n' "21 $E1 statements/a.lean" | outbox_put offered c3 "$K1" -
printf '%s\n' "22 $E2 proofs/a.lean" | outbox_put merged c3 "$K1" "$M"
[[ $(outbox_latest | wc -l) == 2 ]] || fail "one row per (claim, seq, entry): $(outbox_latest)"
echo 22 > "$fx/gone"; printf '%s\n' "merged $M" > "$fx/waits"; : > "$fx/site"; : > "$fx/sitelog"; : > "$fx/calls"
outbox_replay 1
[[ $(grep -c '^wait site c3 ' "$fx/calls") == 1 ]] || fail "one wait per (claim, key): $(cat "$fx/calls")"
[[ $(outbox_latest | wc -l) == 0 && $(grep -c . "$fx/sitelog") == 1 ]] || fail "handed / reported: $(outbox_latest) / $(cat "$fx/sitelog")"
[[ $(tail -2 "$SITE_OUTBOX" 2>/dev/null | wc -l) == 0 ]] || fail "compaction after handing"
# an offered row the store cannot answer for is kept, then expires after SITE_OUTBOX_HOURS
printf '%s\n' "31 $E3 proofs/c.lean" | outbox_put offered c4 "$K2" -
: > "$fx/waits"; outbox_replay 1
[[ $(outbox_latest | awk -F'\t' '{ print $2 }') == offered ]] || fail "undecided: kept"
sed -i "s/^[0-9]*\t/1\t/" "$SITE_OUTBOX"; outbox_replay 1
[[ ! -s $SITE_OUTBOX ]] || fail "expired: $(cat "$SITE_OUTBOX")"

# tools/site_split.sh's release reads the claims a landing names on main: the publisher's aggregated
# "[site] N files (claims c1 c2 ...)" names each of its claims, as "(claim c...)" names its one.
rel=$(
  BOT_NAME='github-actions[bot]' BOT_EMAIL='41898282+github-actions[bot]@users.noreply.github.com'
  BC="$fx/rel"; mkdir -p "$BC"; git init -q --bare -b main "$BC/rel.git"
  log() { :; }; die() { exit 9; }
  # shellcheck source=/dev/null
  source "$here/tools/site_split.sh"
  t=$(git -C "$BC/rel.git" mktree < /dev/null)
  bot() { GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
            git -C "$BC/rel.git" commit-tree "$t" "$@"; }
  a=$(bot -m base); b=$(bot -p "$a" -m '[site] 2 files (claim c20261213100000001)')
  c=$(bot -p "$b" -m '[site] 3 files (claims c20261213100000002 c20261213100000003)')
  d=$(bot -p "$c" -m '[site] 1 files (claim c20261213100000004 c20261213100000005)')   # (not a landing subject)
  git -C "$BC/rel.git" update-ref refs/heads/main "$d"
  split_site_commits | while read -r h cl; do
    printf '%s %s\n' "$([[ $h == "$b" ]] && echo b || { [[ $h == "$c" ]] && echo c || echo other; })" "$cl"; done
)
[[ $rel == $'c c20261213100000002\nc c20261213100000003\nb c20261213100000001' ]] || fail "split_site_commits: $rel"

# Every step of batch-pr.yml that lands a [batch] or [site] row can reach the decision store: the owner secret
# OMA_WRITER_PG_URL and the CA variable in its env, the CA written to a file of its own (the site_land job included).
python3 -I - "$here/.github/workflows/batch-pr.yml" <<'PY' || fail "batch-pr.yml: a landing step without the store's URL or CA"
import sys, yaml
jobs = yaml.safe_load(open(sys.argv[1]))['jobs']
bad = []
for name, job in jobs.items():
    for step in job.get('steps', []):
        run, env = step.get('run', ''), step.get('env', {}) or {}
        lands = 'tools/batch_pr.sh' in run or ('tools/site_batch.sh' in run and 'SITE_SPLIT=land' in run)
        if lands and not ('OMA_WRITER_PG_URL' in env and 'OMA_WRITER_PG_CA_PEM' in env and 'OMA_WRITER_PG_CA_FILE' in run):
            bad.append(f"{name}: {step.get('name')}")
print('\n'.join(bad), file=sys.stderr)
sys.exit(1 if bad else 0)
PY

# Round 3: one wait call is never longer than the CLI takes (3600 s, tools/writer_admission.py wait): a slice of 99999
# and a budget of 5000 s asked for 5000 s, which the real CLI refuses, so the lane asked again every 5 s for the budget.
: > "$fx/calls"; echo acknowledged > "$fx/offer"; printf 'merged %s\n' "$M" > "$fx/waits"
r=$(LANE_WAIT_SLICE=99999 lane_offer_wait batch 7 "$(printf 'a%.0s' {1..40})" 2026-12-01T00:00:00Z "$fx/req.json" 5000)
w=$(awk '$1 == "wait" { print $5 }' "$fx/calls" | head -1)
[[ $r == "merged $M" && $w =~ ^[0-9]+$ ]] && (( w <= 3600 )) || fail "wait slice: one wait of ${w}s ($r)"

# Round 4: every wait of a lane goes through lane_wait (sliced, believed only with a commit id): the pending row's
# recovery in tools/site_batch.sh asked `wait` for its whole budget at once (SITE_LANE_WAIT may exceed the CLI's 3600 s,
# which the CLI refuses, so the row was read as undecided) and took any "merged ..." line.
: > "$fx/calls"; printf 'merged nonsense\nmerged %s\n' "$M" > "$fx/waits"
r=$(LANE_WAIT_SLICE=99999 lane_wait site c1 "$(printf 'a%.0s' {1..40})" 5000)
w=$(awk '$1 == "wait" { print $5 }' "$fx/calls" | head -1)
[[ $r == "merged $M" && $w =~ ^[0-9]+$ ]] && (( w <= 3600 )) || fail "lane_wait: one wait of ${w}s ($r)"
for f in site_batch.sh batch_pr.sh batch_lib.sh; do
  n=$(grep -c 'lane_cli wait' "$here/tools/$f")
  [[ $f == batch_lib.sh && $n == 1 || $f != batch_lib.sh && $n == 0 ]] || fail "$f: a wait outside lane_wait ($n)"
done
# (the row this run offered and that was not decided is waited for before the switch is read: with the switch off the
# publisher may still land it, so its files are never pushed meanwhile)
awk '/^land_accepted\(\) \{/ { on = 1 } on && /lane_pending_site \|\| lpr/ { p = NR } on && /if publisher_lanes_on "\$LIVE"; then/ { s = NR; exit } END { exit !(p && s && p < s) }' "$here/tools/site_batch.sh" ||
  fail "site_batch.sh: the pending row is not resolved before the switch is read"

# Round 5: an offer whose answer is lost ("refused error": the CLI failed, the row may be stored) is this run's pending
# row (LANE_PEND_KEY), as a timeout is: the next wave waits for its decision before it reads the switch (above), so a
# switch-off in between never has these files pushed while the publisher may still land them (de36253 kept nothing).
awk '/^lane_land_site\(\) \{/ { on = 1 } on && /^      "refused error"\)/ { e = 1 } e && /LANE_PEND_KEY=\$key; LANE_PEND_IDX="\$\{LANDED\[\*\]\}"/ { k = 1 }
     e && /lane_stopped/ { s = 1; exit } END { exit !(e && k && s) }' "$here/tools/site_batch.sh" ||
  fail "site_batch.sh: an offer whose answer was lost is not kept as the pending row"
# (and the pending row's recovery takes a row the store never had, "returned missing", as returned: planned again)
grep -q "'returned missing'" "$here/supabase/pending-review/035_publisher.sql" || fail "035 outcome: an unknown row is not 'returned missing'"
# the publisher's own line, the same in the lanes and the publisher
[[ $(sed -nE "s/^PUBLISHED_BY = '(.*)'\$/\1/p" "$here/tools/writer_publish.py") == "$PUBLISHED_BY" ]] || fail "PUBLISHED_BY differs between batch_lib.sh and writer_publish.py"

# Round 4: publisher_landing <commit>: the publisher's journal (refs/heads/merger-writer-receipts, its lane receipts'
# "Landed: <commit>" lines) decides whether a landing is the publisher's, never .github/publisher-lanes: a row it lands
# after the switch went off carries the switch off in its tree (9702379's publisher_lanes_at skipped its settle).
# 0 named, 1 not named (or no journal at all), 2 the journal not readable.
# Round 5: the journal is read only for a commit carrying the publisher's own line ($PUBLISHED_BY): any other commit is
# 1 from the commit alone, with no remote call at all, even with origin unreachable (de36253 ran ls-remote and
# fetched the whole journal on every sweep, and an unreachable GitHub turned a lane's own landing into 2); the journal
# is fetched once per run (PUBLISHER_JOURNAL_DIR), shallow, into a repository of its own (this clone never shallow).
ctl "off $(( $(date +%s) + 3600 ))"
printf 'y\n' > "$WS/y"; git -C "$WS" add -A; git -C "$WS" commit -qm "[site] 1 files (claim c1)"$'\n\n'"Receipt: 1 y alice"$'\n'"$PUBLISHED_BY"
L=$(git -C "$WS" rev-parse HEAD); O=$(git -C "$WS" rev-parse HEAD^)
git init -q --bare "$fx/jo.git"; git -C "$WS" remote add origin "$fx/jo.git"
jr() { rm -rf "$fx/jd"; PUBLISHER_JOURNAL=""; PUBLISHER_JOURNAL_DIR="$fx/jd"; }
jr; publisher_landing "$L"; [[ $? == 1 ]] || fail "publisher_landing: no journal: not 1"
e=$(git -C "$WS" hash-object -t tree -w --stdin < /dev/null)
j1=$(git -C "$WS" commit-tree "$e" -m 'Merger writer receipt')
j2=$(git -C "$WS" commit-tree "$e" -p "$j1" -m "Merger lane receipt"$'\n\n'"Landed: $L")
git -C "$WS" push -q origin "$j2:refs/heads/merger-writer-receipts"
jr; publisher_landing "$L" || fail "publisher_landing: a landing the journal names, made with the switch off: not the publisher's"
publisher_landing "$O"; [[ $? == 1 ]] || fail "publisher_landing: a commit the journal does not name: not 1"
[[ $(git -C "$WS" rev-parse --is-shallow-repository) == false && ! -e $WS/.git/shallow ]] || fail "publisher_landing: the clone made shallow"
[[ -d $fx/jd/git ]] || fail "publisher_landing: the journal not read into a repository of its own"
# (a commit that names itself the publisher's, not in the journal: 1 all the same)
git -C "$WS" commit -q --allow-empty -m "[batch] 1 files from @x (#9)"$'\n\n'"$PUBLISHED_BY"; F=$(git -C "$WS" rev-parse HEAD)
publisher_landing "$F"; [[ $? == 1 ]] || fail "publisher_landing: a commit carrying the line, not in the journal: not 1"
git -C "$WS" remote set-url origin "$fx/nowhere.git"
publisher_landing "$L" || fail "publisher_landing: the run's copy of the journal not reused"
jr; publisher_landing "$L"; [[ $? == 2 ]] || fail "publisher_landing: the journal unreadable: not 2"
# (no line: 1 with origin unreachable, and no git call that reaches a remote)
mkdir -p "$fx/gitlog"; real_git=$(command -v git)
printf '#!/bin/sh\necho "$*" >> "%s/gitlog/calls"\nexec "%s" "$@"\n' "$fx" "$real_git" > "$fx/gitlog/git"; chmod +x "$fx/gitlog/git"
jr; : > "$fx/gitlog/calls"
PATH="$fx/gitlog:$PATH" publisher_landing "$O"; rc=$?
[[ $rc == 1 ]] || fail "publisher_landing: a commit without the line, origin unreachable: $rc, not 1"
! grep -qE '(^| )(fetch|ls-remote|remote|clone|push)( |$)' "$fx/gitlog/calls" || fail "publisher_landing: a remote call for a commit without the line: $(cat "$fx/gitlog/calls")"
[[ ! -e $fx/jd ]] || fail "publisher_landing: the journal's copy made for a commit without the line"
git -C "$WS" remote remove origin; PUBLISHER_JOURNAL=""; unset PUBLISHER_JOURNAL_DIR
! grep -q 'publisher_lanes_at' "$here/tools/batch_pr.sh" "$here/tools/site_batch.sh" || fail "a sweep still decides by the switch"

# Round 3: the site claim size is decided at every claim (tools/batch_pr.sh site_pass), not latched when the workflow
# starts: batch-pr.yml no longer reads .github/publisher-lanes itself, and hands both sizes to the loop.
y="$here/.github/workflows/batch-pr.yml"
! grep -q '< .github/publisher-lanes' "$y" || fail "batch-pr.yml reads the lanes' switch once at its start"
grep -q 'export SITE_BATCH_MAX_LANES=200 SITE_BATCH_MAX_OFF=10' "$y" || fail "batch-pr.yml: no per-claim sizes"
grep -q 'publisher_lanes_on "$(git -C "$WS" rev-parse -q --verify refs/batch/main 2>/dev/null)" && smax=$SITE_BATCH_MAX_LANES' "$here/tools/batch_pr.sh" ||
  fail "batch_pr.sh site_pass: the claim size not decided per claim"

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "test_publisher_lanes: ok"
