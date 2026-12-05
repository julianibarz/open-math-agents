#!/usr/bin/env bash
# The site's index of main, the batch job's side (tools/main_sync.py, run by tools/site_batch.sh after its fetch of
# main) against a local origin, a blob-less clone and the mock site (tests/mock_site.py, whose main_sync keeps the
# store's rules): a full load (every statements/, reductions/, proofs/ file, its blob, normLen for proofs as
# tools/prooflen.py counts it, added_at the first-parent commit that first added it); then deltas from the recorded
# commit (added, replaced, removed; a replaced proof keeps its first time); an unchanged main confirms the index in one
# call; chunks (reset first, more until the last); a record the job cannot build on is a full load; another job's sync
# in progress is left alone; SITE_MAIN_SYNC=0 sends nothing. Run: bash tests/test_main_sync.sh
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
printf 'theorem p1 : True := by\n  -- a comment\n  trivial /- block /- nested -/ -/\n  exact "-- not a comment"\n' > "$fx/seed/proofs/s1.lean"
echo "{}" > "$fx/seed/data/catalog.json"; echo "x" > "$fx/seed/statements/README.md"
commit 2026-11-01T00:00:00Z one
echo "reduction" > "$fx/seed/reductions/s2.R1.lean"
printf 'theorem p2 : True := by\r\n  trivial -- done\r\n' > "$fx/seed/proofs/s2.lean"
commit 2026-11-02T00:00:00Z two
# a merge on main: its first-parent time is when its files reached main, not the side branch's commit time
git -C "$fx/seed" checkout -q -b side
echo "theorem s3 : True" > "$fx/seed/statements/s3.lean"; commit 2026-10-01T00:00:00Z side
git -C "$fx/seed" checkout -q main
GIT_COMMITTER_DATE=2026-11-03T00:00:00Z GIT_AUTHOR_DATE=2026-11-03T00:00:00Z git -C "$fx/seed" merge -q --no-ff -m merge side
git -C "$fx/seed" push -q "file://$fx/origin.git" main
git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
[[ $(git -C "$fx/ws" config --get remote.origin.promisor) == true ]] || fail "the test clone is not a partial clone"
mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/main_sync.py" "$here/tools/prooflen.py" "$fx/repo/tools/"

run() { RC=0; WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
calls() { [[ -f $MOCK_SITE/main_sync.log ]] && wc -l < "$MOCK_SITE/main_sync.log" || echo 0; }
f() { jq -r --arg p "$1" ".[\$p].$2" "$MOCK_SITE/main_files.json"; }
plen() { git -C "$fx/seed" show "main:$1" > "$fx/len.lean"; python3 -I "$here/tools/prooflen.py" "$fx/len.lean"; }

# 1. a full load
run
grep -q "main index: .* (full load, 1 call(s))" "$fx/err" || fail "no full load: $(grep 'main index' "$fx/err")"
main1=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main1" ]] || fail "the recorded commit is not main"
[[ $(jq -r 'keys | join(" ")' "$MOCK_SITE/main_files.json") == "proofs/s1.lean proofs/s2.lean reductions/s2.R1.lean statements/s1.lean statements/s2.lean statements/s3.lean" ]] ||
  fail "files: $(jq -c keys "$MOCK_SITE/main_files.json")"
[[ $(f proofs/s1.lean blob) == $(git -C "$fx/seed" rev-parse main:proofs/s1.lean) ]] || fail "blob of proofs/s1.lean"
[[ $(f proofs/s1.lean normLen) == $(plen proofs/s1.lean) ]] || fail "normLen of proofs/s1.lean: $(f proofs/s1.lean normLen) vs $(plen proofs/s1.lean)"
[[ $(f proofs/s2.lean normLen) == $(plen proofs/s2.lean) ]] || fail "normLen of proofs/s2.lean (CRLF): $(f proofs/s2.lean normLen) vs $(plen proofs/s2.lean)"
[[ $(f statements/s1.lean normLen) == null ]] || fail "a statement has a normLen"
[[ $(f statements/s1.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "addedAt s1: $(f statements/s1.lean addedAt)"
[[ $(f reductions/s2.R1.lean addedAt) == 2026-11-02T00:00:00Z ]] || fail "addedAt s2.R1: $(f reductions/s2.R1.lean addedAt)"
[[ $(f statements/s3.lean addedAt) == 2026-11-03T00:00:00Z ]] || fail "addedAt of a merged file is not the merge's: $(f statements/s3.lean addedAt)"
jq -e 'select(.reset == true and .base == null and .more == false)' "$MOCK_SITE/main_sync.log" > /dev/null || fail "the full load is not one reset call"

# 2. main unchanged: one empty call confirms it
n=$(calls); run
[[ $(calls) == $((n + 1)) ]] || fail "unchanged main: $(( $(calls) - n )) calls"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg c "$main1" '.base == $c and .commit == $c and .added == 0 and .removed == 0 and .reset == false' > /dev/null ||
  fail "unchanged main: $(tail -1 "$MOCK_SITE/main_sync.log")"

# 3. a delta: a shorter proof replaces one, a statement removed, a new proof, a file outside the index
printf 'theorem p1 : True := trivial\n' > "$fx/seed/proofs/s1.lean"
git -C "$fx/seed" rm -q statements/s2.lean
echo "theorem p3 : True := trivial" > "$fx/seed/proofs/s3.lean"
echo "y" > "$fx/seed/data/other.json"
commit 2026-11-04T00:00:00Z three
main2=$(git --git-dir="$fx/origin.git" rev-parse main)
n=$(calls); run
grep -q "main index: .* (from ${main1:0:12}, 1 call(s))" "$fx/err" || fail "no delta: $(grep 'main index' "$fx/err")"
tail -1 "$MOCK_SITE/main_sync.log" | jq -e --arg b "$main1" --arg c "$main2" '.base == $b and .commit == $c and .added == 2 and .removed == 1' > /dev/null ||
  fail "delta: $(tail -1 "$MOCK_SITE/main_sync.log")"
[[ $(f statements/s2.lean blob) == null ]] || fail "a removed statement is still in the index"
[[ $(f proofs/s1.lean normLen) == $(plen proofs/s1.lean) ]] || fail "the replaced proof's normLen"
[[ $(f proofs/s1.lean blob) == $(git -C "$fx/seed" rev-parse main:proofs/s1.lean) ]] || fail "the replaced proof's blob"
[[ $(f proofs/s1.lean addedAt) == 2026-11-01T00:00:00Z ]] || fail "the replaced proof lost its first time: $(f proofs/s1.lean addedAt)"
[[ $(f proofs/s3.lean addedAt) == 2026-11-04T00:00:00Z ]] || fail "the new proof's time: $(f proofs/s3.lean addedAt)"
[[ $(f proofs/s3.lean normLen) == $(plen proofs/s3.lean) ]] || fail "the new proof's normLen"

# 4. chunks: a full load in calls of 2 entries (reset only first, more until the last); the same index
cp "$MOCK_SITE/main_files.json" "$fx/expected.json"
echo '{"commit": "0123456789012345678901234567890123456789", "syncedAt": "x", "pending": null, "pendingAt": null}' > "$MOCK_SITE/main.json"
n=$(calls); MAIN_SYNC_CHUNK=2 run
grep -q "main index: .* (full load, 3 call(s))" "$fx/err" || fail "unknown record: no full load in 3 calls: $(grep 'main index' "$fx/err")"
tail -3 "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | [.reset, .more, .base]]' | grep -qx '\[\[true,true,null\],\[false,true,null\],\[false,false,null\]\]' ||
  fail "chunks: $(tail -3 "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | [.reset, .more, .base]]')"
cmp -s <(jq -S . "$fx/expected.json") <(jq -S . "$MOCK_SITE/main_files.json") || fail "the chunked full load differs from the delta's index"
[[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main2" ]] || fail "after the chunks: $(cat "$MOCK_SITE/main.json")"

# 5. another job's sync in progress: left to it; a half-written one, stale: a full load
echo "{\"commit\": \"$main1\", \"syncedAt\": \"x\", \"pending\": \"$main2\", \"pendingAt\": \"$(date -u +%Y-%m-%dT%H:%M:%SZ)\"}" > "$MOCK_SITE/main.json"
n=$(calls); run
[[ $(calls) == "$n" ]] && grep -q "another job's sync" "$fx/err" || fail "a sync in progress was not left alone"
echo "{\"commit\": \"$main1\", \"syncedAt\": \"x\", \"pending\": \"$main2\", \"pendingAt\": \"2026-01-01T00:00:00Z\"}" > "$MOCK_SITE/main.json"
run
grep -q "(full load" "$fx/err" && [[ $(jq -r .commit "$MOCK_SITE/main.json") == "$main2" ]] || fail "a stale half-written sync was not reloaded"

# 6. the site's record moved since the job read it (another job synced): the first call is refused (base_mismatch),
# the job reads the record from that answer, once, and sends from it (here main unchanged since: one empty call)
echo "{\"commit\": \"$main1\", \"syncedAt\": \"x\", \"pending\": null, \"pendingAt\": null}" > "$fx/stale.json"
n=$(calls)
WS="$fx/ws" BC="$fx/bc" ROOT="$fx/repo" bash -c '
  source /dev/stdin <<< "$(sed -n "/^log() /p; /^token() {/,/^}/p; /^queue_api() {/,/^}/p; /^main_sync() {/,/^}/p" "$0")"
  G=(git -C "$WS"); SITE=$OMA_SITE; mkdir -p "$BC"; main_sync "$(cat "$1")"' "$fx/repo/tools/site_batch.sh" "$fx/stale.json" 2> "$fx/err" ||
  fail "main_sync after a moved record: $(cat "$fx/err")"
[[ $(calls) == $((n + 2)) ]] || fail "moved record: $(( $(calls) - n )) calls (expected a refused one and a confirming one)"
tail -2 "$MOCK_SITE/main_sync.log" | jq -sc '[.[] | .base]' | grep -qx "\[\"$main1\",\"$main2\"\]" || fail "moved record: $(tail -2 "$MOCK_SITE/main_sync.log")"

# 7. SITE_MAIN_SYNC=0: nothing sent
n=$(calls); SITE_MAIN_SYNC=0 run
[[ $(calls) == "$n" ]] || fail "SITE_MAIN_SYNC=0 still synced"

(( FAILS == 0 )) && echo "test_main_sync: all passed" || { echo "test_main_sync: $FAILS failed"; exit 1; }
