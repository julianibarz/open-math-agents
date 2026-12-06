#!/usr/bin/env bash
# The site's index of main, the batch job's side (tools/site_batch.sh main_sync, tools/main_sync.py) against a local
# origin, a blob-less clone and the mock site (tests/mock_site.py, whose main_state and main_sync keep the store's rules):
# a full load (--main-sync only: a claim run never sends one; every regular statements/, reductions/, proofs/ file, its
# blob, normLen for proofs as tools/prooflen.py counts it, added_at the first-parent commit that first added it; a
# symlink is never in the index); deltas from the recorded commit (added, replaced, removed; a replaced proof keeps its
# first time; a path removed and added again keeps its first time, across syncs and across a full load, in first-parent
# order even when the commit dates go back); an unchanged main confirms the index in one call; chunks (reset first, more
# until the last, one sync id, numbered), a 400 KB chunk sent (never in a command's arguments), a chunk whose answer is
# lost sent again and not applied twice; the record read through main_state, never taken for "none" when unreadable; a
# site's commit not in the clone: main fetched again, then left alone while recent, a full load once stale; a site's
# commit newer than main: left alone; a site's commit reached through a merge's second parent: a full load; another
# job's sync in progress left alone, a stale one taken over; the time budget (SITE_MAIN_SYNC_SECONDS, SITE_DEADLINE);
# normLen from a full clone too, cached by blob, a blob read short never counted; SITE_MAIN_SYNC=0 sends nothing.
# Run: bash tests/test_main_sync.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
echo true > "$MOCK_SITE/live"

git init -q --bare -b main "$fx/origin.git"
git -C "$fx/origin.git" config uploadpack.allowFilter true
git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
git init -q -b main "$fx/seed"; mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/reductions" "$fx/seed/data"
commit() {   # <ISO time> <message>: everything in the seed, committed at that time and pushed
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="$1" GIT_AUTHOR_DATE="$1" git -C "$fx/seed" commit -qm "$2" &&
    git -C "$fx/seed" push -q "file://$fx/origin.git" main
}
echo "theorem s1 : True" > "$fx/seed/statements/s1.lean"
echo "theorem s2 : True" > "$fx/seed/statements/s2.lean"
echo "theorem g1 : True" > "$fx/seed/statements/g1.lean"   # (removed before the first full load, added again after it)
printf 'theorem p1 : True := by\n  -- a comment\n  trivial /- block /- nested -/ -/\n  exact "-- not a comment"\n' > "$fx/seed/proofs/s1.lean"
echo "{}" > "$fx/seed/data/catalog.json"; echo "x" > "$fx/seed/statements/README.md"
ln -s s1.lean "$fx/seed/statements/link.lean"   # a symlink: never in the index
commit 2026-11-01T00:00:00Z one
echo "reduction" > "$fx/seed/reductions/s2.R1.lean"
printf 'theorem p2 : True := by\r\n  trivial -- done\r\n' > "$fx/seed/proofs/s2.lean"
git -C "$fx/seed" rm -q statements/g1.lean
commit 2026-11-02T00:00:00Z two
# a merge on main: its first-parent time is when its files reached main, not the side branch's commit time
git -C "$fx/seed" checkout -q -b side
echo "theorem s3 : True" > "$fx/seed/statements/s3.lean"; commit 2026-10-01T00:00:00Z side
side1=$(git -C "$fx/seed" rev-parse HEAD)
git -C "$fx/seed" checkout -q main
GIT_COMMITTER_DATE=2026-11-03T00:00:00Z GIT_AUTHOR_DATE=2026-11-03T00:00:00Z git -C "$fx/seed" merge -q --no-ff -m merge side
git -C "$fx/seed" push -q "file://$fx/origin.git" main
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
[[ $(git -C "$fx/ws" config --get remote.origin.promisor) == true ]] || fail "the test clone is not a partial clone"
mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/main_sync.py" "$here/tools/prooflen.py" "$fx/repo/tools/"

run() { RC=0; WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
runm() { run --main-sync; }
calls() { [[ -f $MOCK_SITE/main_sync.log ]] && wc -l < "$MOCK_SITE/main_sync.log" || echo 0; }
f() { jq -r --arg p "$1" ".[\$p].$2" "$MOCK_SITE/main_files.json"; }
plen() { git -C "$fx/seed" show "main:$1" > "$fx/len.lean"; python3 -I "$here/tools/prooflen.py" "$fx/len.lean"; }
now_iso() { date -u +%Y-%m-%dT%H:%M:%SZ; }
record() {   # <commit> [observedAt] [pending] [pendingAt]: the site's record
  jq -nc --arg c "$1" --arg o "${2:-$(now_iso)}" --arg p "${3:-}" --arg pa "${4:-}" \
    '{commit: $c, syncedAt: $o, observedAt: $o, gen: 7, pending: (if $p == "" then null else $p end), pendingAt: (if $pa == "" then null else $pa end), syncId: null, seq: 0}' > "$MOCK_SITE/main.json"
}

# 0. a claim run with no index: no full load (left to --main-sync); the record read through main_state
run
[[ $(calls) == 0 ]] && grep -q "a full load is needed: left to the next --main-sync run" "$fx/err" || fail "a claim run sent a full load: $(grep 'main index' "$fx/err")"
grep -q '"action": "main_state"' "$MOCK_SITE/requests.log" || fail "the record was not read through main_state"

# 1. a full load (--main-sync)
runm
grep -q "main index: .* (full load, 1 call(s))" "$fx/err" || fail "no full load: $(grep 'main index' "$fx/err")"
main1=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main1" ]] || fail "the recorded commit is not main"
[[ $(jq -r 'keys | join(" ")' "$MOCK_SITE/main_files.json") == "proofs/s1.lean proofs/s2.lean reductions/s2.R1.lean statements/s1.lean statements/s2.lean statements/s3.lean" ]] ||
  fail "files (a symlink in?): $(jq -c keys "$MOCK_SITE/main_files.json")"
[[ $(f proofs/s1.lean blob) == $(git -C "$fx/seed" rev-parse main:proofs/s1.lean) ]] || fail "blob of proofs/s1.lean"
[[ $(f proofs/s1.lean normLen) == $(plen proofs/s1.lean) ]] || fail "normLen of proofs/s1.lean: $(f proofs/s1.lean normLen) vs $(plen proofs/s1.lean)"
[[ $(f proofs/s2.lean normLen) == $(plen proofs/s2.lean) ]] || fail "normLen of proofs/s2.lean (CRLF): $(f proofs/s2.lean normLen) vs $(plen proofs/s2.lean)"
[[ $(f statements/s1.lean normLen) == null ]] || fail "a statement has a normLen"
[[ $(f statements/s1.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "addedAt s1: $(f statements/s1.lean addedAt)"
[[ $(f reductions/s2.R1.lean addedAt) == 2026-11-02T00:00:00Z ]] || fail "addedAt s2.R1: $(f reductions/s2.R1.lean addedAt)"
[[ $(f statements/s3.lean addedAt) == 2026-11-03T00:00:00Z ]] || fail "addedAt of a merged file is not the merge's: $(f statements/s3.lean addedAt)"
[[ $(jq -r '.["statements/g1.lean"]' "$MOCK_SITE/main_gone.json") == 2026-11-01T00:00:00Z ]] || fail "a path removed before the full load: its first time not sent (gone)"
jq -e 'select(.reset == true and .base == null and .more == false and .seq == 1 and .expect == null and (.syncId | test("^[A-Za-z0-9_-]{8,64}$")))' "$MOCK_SITE/main_sync.log" > /dev/null || fail "the full load is not one reset call"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg t "$(now_iso)" '.observedAt <= $t and .observedAt > "2026-01-01"' > /dev/null || fail "observedAt: $(tail -1 "$MOCK_SITE/main_sync.log")"
ls "$fx"/ws/.git/oma-normlen.*.tsv > /dev/null 2>&1 || fail "no normLen cache"
[[ ! -e $fx/bc/main_sync ]] || fail "the sync's work dir was left behind"

# 2. main unchanged: one empty call confirms it (a claim run)
n=$(calls); run
[[ $(calls) == $((n + 1)) ]] || fail "unchanged main: $(( $(calls) - n )) calls"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg c "$main1" '.base == $c and .commit == $c and .added == 0 and .removed == 0 and .reset == false' > /dev/null ||
  fail "unchanged main: $(tail -1 "$MOCK_SITE/main_sync.log")"

# 3. a delta (a claim run): a shorter proof replaces one, a statement removed, a new proof, a file outside the index, a
# symlink become a file, the statement removed before the full load added again
printf 'theorem p1 : True := trivial\n' > "$fx/seed/proofs/s1.lean"
git -C "$fx/seed" rm -q statements/s2.lean
echo "theorem p3 : True := trivial" > "$fx/seed/proofs/s3.lean"
echo "y" > "$fx/seed/data/other.json"
rm "$fx/seed/statements/link.lean"; echo "theorem link : True" > "$fx/seed/statements/link.lean"
echo "theorem g1 : True" > "$fx/seed/statements/g1.lean"
commit 2026-11-04T00:00:00Z three
main2=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(calls); run
grep -q "main index: .* (from ${main1:0:12}, 1 call(s))" "$fx/err" || fail "no delta: $(grep 'main index' "$fx/err")"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg b "$main1" --arg c "$main2" '.base == $b and .commit == $c and .added == 4 and .removed == 1' > /dev/null ||
  fail "delta: $(tail -1 "$MOCK_SITE/main_sync.log")"
[[ $(f statements/s2.lean blob) == null ]] || fail "a removed statement is still in the index"
[[ $(f proofs/s1.lean normLen) == $(plen proofs/s1.lean) ]] || fail "the replaced proof's normLen"
[[ $(f proofs/s1.lean blob) == $(git -C "$fx/seed" rev-parse main:proofs/s1.lean) ]] || fail "the replaced proof's blob"
[[ $(f proofs/s1.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "the replaced proof lost its first time: $(f proofs/s1.lean addedAt)"
[[ $(f proofs/s3.lean addedAt) == 2026-11-04T00:00:00Z ]] || fail "the new proof's time: $(f proofs/s3.lean addedAt)"
[[ $(f proofs/s3.lean normLen) == $(plen proofs/s3.lean) ]] || fail "the new proof's normLen"
[[ $(f statements/link.lean blob) == $(git -C "$fx/seed" rev-parse main:statements/link.lean) ]] || fail "a symlink become a file is not in the index"
[[ $(f statements/g1.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "a path removed before the full load and added again lost its first time: $(f statements/g1.lean addedAt)"

# 3b. removed and added again across syncs, the dates going back: the first first-parent addition's time is kept
git -C "$fx/seed" rm -q statements/s3.lean; commit 2026-11-05T00:00:00Z four
run
[[ $(f statements/s3.lean blob) == null ]] || fail "s3 removed: still in the index"
echo "theorem s3 : True -- again" > "$fx/seed/statements/s3.lean"; echo "theorem s9 : True" > "$fx/seed/statements/s9.lean"
commit 2026-10-20T00:00:00Z "five (a committer date that goes back)"
run
[[ $(f statements/s3.lean addedAt) == 2026-11-03T00:00:00Z ]] || fail "removed and added again: $(f statements/s3.lean addedAt) (expected its first time)"
[[ $(f statements/s9.lean addedAt) == 2026-10-20T00:00:00Z ]] || fail "s9: $(f statements/s9.lean addedAt)"
main3=$(git --git-dir="$fx/origin.git" rev-parse main)
# (a full load says the same: the first addition in first-parent order, from the whole history)
cp "$MOCK_SITE/main_files.json" "$fx/expected.json"
record "$main3" 2026-01-01T00:00:00Z "$main3" 2026-01-01T00:00:00Z   # (a stale sync in progress: taken over)
runm
grep -q "(full load" "$fx/err" || fail "a stale sync was not taken over: $(grep 'main index' "$fx/err")"
cmp -s <(jq -S . "$fx/expected.json") <(jq -S . "$MOCK_SITE/main_files.json") ||
  fail "the full load's index differs from the deltas': $(diff <(jq -S . "$fx/expected.json") <(jq -S . "$MOCK_SITE/main_files.json") | head -5)"

# 4. chunks: a full load in calls of 2 entries (reset only first, more until the last, one sync id, seq 1..n); a lost
# answer (chunk 2 applied, answered 500) sent again, not applied twice; the same index
echo '{}' > "$MOCK_SITE/main.json"; echo 2 > "$MOCK_SITE/main_drop_answer"
n=$(calls); MAIN_SYNC_CHUNK=2 runm
k=$(( $(calls) - n ))
grep -q "main index: .* (full load, [0-9]* call(s))" "$fx/err" || fail "no chunked full load: $(grep 'main index' "$fx/err")"
tail -"$k" "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .seq]' | grep -q '^\[1,2,2,3,' || fail "chunk 2 not sent again: $(tail -"$k" "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .seq]')"
tail -"$k" "$MOCK_SITE/main_sync.log" | jq -se 'map(.syncId) | unique | length == 1' > /dev/null || fail "chunks of one load with several ids"
tail -"$k" "$MOCK_SITE/main_sync.log" | jq -se '(.[0].reset == true) and (map(select(.reset)) | length == 1) and (.[-1].more == false) and (.[:-1] | all(.more))' > /dev/null ||
  fail "chunks: $(tail -"$k" "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | [.seq, .reset, .more]]')"
cmp -s <(jq -S . "$fx/expected.json") <(jq -S . "$MOCK_SITE/main_files.json") || fail "the chunked full load differs from the deltas' index"
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] || fail "after the chunks: $(cat "$MOCK_SITE/main.json")"

# 5. another job's sync in progress: left to it; one of unreadable age: left alone too
record "$main1" "" "$main2" "$(now_iso)"
n=$(calls); runm
[[ $(calls) == "$n" ]] && grep -q "another job's sync" "$fx/err" || fail "a sync in progress was not left alone"
record "$main1" "" "$main2" ""
runm
[[ $(calls) == "$n" ]] && grep -q "unreadable age" "$fx/err" || fail "a sync in progress with no time: $(grep 'main index' "$fx/err")"

# 6. the record cannot be read (main_state 503): nothing sent, never a full load
record "$main3"; : > "$MOCK_SITE/main_state_error"
n=$(calls); runm
[[ $(calls) == "$n" ]] && grep -q "record could not be read: nothing sent" "$fx/err" || fail "an unreadable record: $(grep 'main index' "$fx/err")"
rm -f "$MOCK_SITE/main_state_error"

# 7. the site's commit is not in the clone (nor on main once fetched again): recent, left alone; stale, a full load
# (expect: the record it replaces)
fake=0123456789012345678901234567890123456789
record "$fake"; n=$(calls); runm
[[ $(calls) == "$n" ]] && grep -q "not on main as fetched, and recent: left alone" "$fx/err" || fail "an unknown recent commit: $(grep 'main index' "$fx/err")"
git -C "$fx/ws" rev-parse -q --verify refs/batch/main-sync > /dev/null || fail "main was not fetched again"
record "$fake" 2026-01-01T00:00:00Z; runm
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg x "$fake" '.reset == true and .expect == $x' > /dev/null && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] ||
  fail "an unknown stale commit: $(grep 'main index' "$fx/err") $(tail -1 "$MOCK_SITE/main_sync.log")"

# 8. the site's commit is newer than this fetch (main is its ancestor): left alone, never a full load to an older commit
git -C "$fx/seed" checkout -q -b ahead; echo "theorem n : True" > "$fx/seed/statements/n.lean"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm ahead; git -C "$fx/seed" push -q "file://$fx/origin.git" ahead
git -C "$fx/seed" checkout -q main
git -C "$fx/ws" fetch -q origin ahead 2>/dev/null
ahead=$(git -C "$fx/seed" rev-parse ahead)
record "$ahead" 2026-01-01T00:00:00Z; n=$(calls); runm
[[ $(calls) == "$n" ]] && grep -q "is newer than this fetch" "$fx/err" || fail "a newer site commit: $(grep 'main index' "$fx/err")"

# 9. the site's commit reached through a merge's second parent: no delta from it (a claim run leaves it to --main-sync)
record "$side1"; n=$(calls); run
[[ $(calls) == "$n" ]] && grep -q "a full load is needed" "$fx/err" || fail "a second-parent base: $(grep 'main index' "$fx/err")"
runm
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg x "$side1" '.reset == true and .expect == $x' > /dev/null || fail "a second-parent base: no full load"

# 10. the site's record moved since the job read it (another job synced): the first call is refused (base_mismatch),
# the job reads the record again and sends from it
record "$main3"; n=$(calls)
WS="$fx/ws" BC="$fx/bc" ROOT="$fx/repo" bash -c '
  source /dev/stdin <<< "$(sed -n "/^log() /p; /^token() {/,/^}/p; /^MS_DIR=/,/^main_sync_run()/p" "$0")"
  G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; MAIN_OBSERVED=$(date +%s); ms_end=$(( $(date +%s) + 60 ))
  eval "orig_$(declare -f main_api)"
  main_api() {   # (the record moves to $2 just before the first chunk reaches the site)
    if [[ $1 == */chunks/0001.json && ! -e $BC/moved ]]; then
      : > "$BC/moved"; jq --arg c "$MOVED_TO" ".commit = \$c" "$MOCK_SITE/main.json" > "$MOCK_SITE/m.tmp" && mv "$MOCK_SITE/m.tmp" "$MOCK_SITE/main.json"
    fi
    orig_main_api "$1"
  }
  MOVED_TO=$2; "${G[@]}" update-ref refs/batch/main "$1"
  main_sync delta' "$fx/repo/tools/site_batch.sh" "$main3" "$main2" 2> "$fx/err" || fail "main_sync after a moved record: $(cat "$fx/err")"
tail -2 "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .base]' | grep -qx "\[\"$main3\",\"$main2\"\]" || fail "moved record: $(tail -2 "$MOCK_SITE/main_sync.log" | jq -c '[.base, .commit]')"
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main3" ]] || fail "moved record: not synced after reading it again"

# 11. a production-sized chunk (~400 KB, past Linux's 128 KB for one argument): sent on stdin (main_sync's calls and queue_api)
for i in $(seq 1 1300); do printf 'theorem t : True\n' > "$fx/seed/statements/$(printf 'long%04d%0180d' "$i" 0).lean"; done
commit 2026-11-06T00:00:00Z big
n=$(calls); run
tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -se 'map(.added) | add == 1300' > /dev/null &&
  tail -n +$(( n + 1 )) "$MOCK_SITE/main_sync.log" | jq -se 'map(.bytes) | max > 300000' > /dev/null && grep -q "(from ${main3:0:12}, 2 call(s))" "$fx/err" ||
  fail "a 400 KB chunk: $(grep 'main index' "$fx/err") $(tail -1 "$MOCK_SITE/main_sync.log")"
jq -nc '{action: "credit", results: [range(0; 9000) | {seq: ., credit: "owed"}]}' > "$fx/big.json"
WS="$fx/ws" BC="$fx/bc" bash -c 'source /dev/stdin <<< "$(sed -n "/^log() /p; /^token() {/,/^}/p; /^queue_api() {/,/^}/p" "$0")"
  SITE=$OMA_SITE; queue_api "$(cat "$1")" > /dev/null' "$fx/repo/tools/site_batch.sh" "$fx/big.json" 2> "$fx/err" && [[ $(wc -l < "$MOCK_SITE/credits.log") -ge 9000 ]] ||
  fail "queue_api with a $(wc -c < "$fx/big.json")-byte body: $(cat "$fx/err")"

# 12. the time budget: SITE_MAIN_SYNC_SECONDS=0, or a deadline that leaves no room besides a claim's checks: nothing
# sent; --main-sync with less than SITE_MAIN_SYNC_FULL_MIN before SITE_DEADLINE: no full load
echo "theorem t2 : True" > "$fx/seed/statements/t2.lean"; commit 2026-11-07T00:00:00Z t2
n=$(calls); SITE_MAIN_SYNC_SECONDS=0 run
[[ $(calls) == "$n" ]] || fail "SITE_MAIN_SYNC_SECONDS=0 still synced"
SITE_DEADLINE=$(( $(date +%s) + 3600 + 30 )) run
[[ $(calls) == "$n" ]] && grep -q "no time for a sync before this claim's checks" "$fx/err" || fail "a near deadline: $(grep 'main index' "$fx/err")"
echo '{}' > "$MOCK_SITE/main.json"
SITE_DEADLINE=$(( $(date +%s) + 100 )) runm
[[ $(calls) == "$n" ]] && grep -q "no time for one in this run" "$fx/err" || fail "a full load with no time: $(grep 'main index' "$fx/err")"

# 13. normLen from a full clone (no promisor setting), and from the cache; a blob read short is never counted
git clone -q --no-checkout "file://$fx/origin.git" "$fx/full" 2>/dev/null
c=$(git -C "$fx/full" rev-parse origin/main)
python3 -I "$here/tools/main_sync.py" "$fx/full" "$c" - "$fx/plan" abcdefgh12 2026-11-07T00:00:00Z > /dev/null || fail "plan in a full clone"
jq -e --argjson l "$(plen proofs/s1.lean)" '.added[] | select(.path == "proofs/s1.lean") | .normLen == $l' "$fx/plan/0001.json" > /dev/null || fail "no normLen in a full clone"
cache=$(ls "$fx"/full/.git/oma-normlen.*.tsv) && b=$(git -C "$fx/full" rev-parse "$c:proofs/s1.lean") && grep -q "^$b	" "$cache" || fail "the cache has no proofs/s1.lean"
sed -i "s/^$b	.*/$b	4242/" "$cache"; rm -rf "$fx/plan"
python3 -I "$here/tools/main_sync.py" "$fx/full" "$c" - "$fx/plan" abcdefgh12 2026-11-07T00:00:00Z > /dev/null
jq -e '.added[] | select(.path == "proofs/s1.lean") | .normLen == 4242' "$fx/plan/0001.json" > /dev/null || fail "the cache was not used"
python3 -I - "$here/tools" "$fx/full" "$b" <<'EOF' || fail "a blob read short was counted"
import io, subprocess, sys
sys.path.insert(0, sys.argv[1]); import main_sync
class P:
    def __init__(self, out): self.stdin, self.stdout = io.BytesIO(), io.BytesIO(out)
    def poll(self): return 0
    def kill(self): pass
    def wait(self): return 0
oid = sys.argv[3]
for out in [f"{oid} blob 100\n".encode() + b"x" * 10,          # truncated
            f"{oid} tree 3\nabc\n".encode(),                     # not a blob
            f"{'f' * 40} blob 3\nabc\n".encode(),                # another object
            f"{oid} blob 3\nabcX".encode()]:                     # no newline after it
    subprocess.Popen = lambda *a, **k: P(out)
    assert main_sync.read_blobs(sys.argv[2], [oid], None) == {}, out
subprocess.Popen = lambda *a, **k: P(f"{oid} blob 3\nabc\n".encode())
assert main_sync.read_blobs(sys.argv[2], [oid], None) == {oid: 3}
EOF

# 14. SITE_MAIN_SYNC=0: nothing sent
record "$main1" 2026-01-01T00:00:00Z
n=$(calls); SITE_MAIN_SYNC=0 run; SITE_MAIN_SYNC=0 runm
[[ $(calls) == "$n" ]] || fail "SITE_MAIN_SYNC=0 still synced"

(( FAILS == 0 )) && echo "test_main_sync: all passed" || { echo "test_main_sync: $FAILS failed"; exit 1; }
