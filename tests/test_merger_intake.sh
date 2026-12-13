#!/usr/bin/env bash
# The dispatcher's side of the intake batch (tools/merger_intake.sh, switch .github/merger-intake): one GraphQL read for
# the queued pull requests (and one for their files' bytes) writes $ROOT/intake/<pr>.<head>.json for the reviews;
# batch rows, done rows and fresh records are not read again; a 429 or gitmon answer halves the admission rate for each
# 5-minute window it is seen in; nothing at all happens while the switch is off. Round 1 review: reads at most every
# 60 s, doubled per limited read; only gh's error output or GraphQL's error type counts as limited (never pull request
# content); the bucket's token is taken only when a review starts; the main pointer is not written while off.
# Round 2: a dropped head's marker outlives the 15-minute cleanup; the read honours GitHub backoff and admissions.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
fail() { echo "FAIL: $*" >&2; cat "$ROOT/merger_out.txt" >&2 2>/dev/null || :; exit 1; }
ROOT=$fixture REPO=example/test
export REPO ROOT
mkdir -p "$ROOT/base/.github" "$ROOT/base/tools" "$ROOT/done"
cp "$here/tools/merger_intake.py" "$here/tools/current_revisions.py" "$ROOT/base/tools/"
source "$here/tools/merger_intake.sh"
: > "$ROOT/merger_out.txt"

H7=$(printf 'a%.0s' {1..40}) H8=$(printf 'b%.0s' {1..40}) H9=$(printf 'c%.0s' {1..40})
TEXT='theorem t : True := trivial'
# gh: answers both queries like GitHub, and logs each query
gh() {
  local q="" a
  for a in "$@"; do [[ $a == query=* ]] && q=${a#query=}; done
  printf '%s\n' "$q" >> "$ROOT/gh.log"
  if [[ -e $ROOT/limited ]]; then echo 'gh: gitmon refuses to schedule us (HTTP 429)' >&2; return 1; fi
  python3 -I - "$q" <<'PY'
import hashlib, json, re, sys
q = sys.argv[1]
text = "theorem t : True := trivial"
repo = {"nameWithOwner": "example/test", "ref": {"name": "main", "target": {"oid": "d" * 40}}}
for n, head in re.findall(r"p([0-9]+):pullRequest\(number:([0-9]+)\)", q):
    head = {"7": "a", "8": "b", "9": "c", "10": "e"}[n] * 40
    files = [{"path": "proofs/P%s.lean" % n, "changeType": "ADDED"}]
    if n == "10":   # two files: no record, a marker
        files.append({"path": "proofs/Q.lean", "changeType": "ADDED"})
    repo["p" + n] = {"number": int(n), "state": "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": head,
        "createdAt": "2026-12-13T10:00:00Z", "title": "t", "body": "gh: (HTTP 429) gitmon RATE_LIMITED secondary rate limit",
        "url": "https://github.com/example/test/pull/" + n,
        "changedFiles": len(files), "author": {"__typename": "User", "login": "u"},
        "labels": {"totalCount": 0, "nodes": [], "pageInfo": {"hasNextPage": False}},
        "files": {"totalCount": len(files), "nodes": files}}
for n in re.findall(r"b([0-9]+):object", q):
    d = text.encode()
    repo["b" + n] = {"__typename": "Blob", "oid": hashlib.sha1(b"blob %d\0" % len(d) + d).hexdigest(),
                     "byteSize": len(d), "isBinary": False, "isTruncated": False, "text": text}
print(json.dumps({"data": {"repository": repo}}))
PY
}
export -f gh
QL=("1	$H7	1	u	t	success	check-proof #7	"
    "2	$H8	1	u	t	success	batch #8	batch"
    "3	$H9	1	u	t	success	check-proof #9	")
QI=0
wait_batch() { [[ -z $INTAKE_PID ]] || wait "$INTAKE_PID" || :; }

# off: nothing read
NOW=$(date +%s)
intake_batch "$NOW"; wait_batch
[[ ! -e $ROOT/gh.log && ! -d $ROOT/intake ]] || fail "read while the switch is off"
intake_bucket_admits "$NOW" || fail "bucket holds while the switch is off"
# off: the refresh hook writes nothing (byte-identical to main)
git init -q -b main "$fixture/main" && git -C "$fixture/main" -c user.name=t -c user.email=t@t commit -q --allow-empty -m m
rm -rf "$ROOT/base/.git" && cp -r "$fixture/main/.git" "$ROOT/base/.git"
intake_note_main "$ROOT"
[[ ! -e $ROOT/intake-main ]] || fail "intake-main written while the switch is off"

echo "use 4102444800" > "$ROOT/base/.github/merger-intake"
touch "$ROOT/done/3.1"   # row 3 is being reviewed already
intake_batch "$NOW"; wait_batch
[[ -s $ROOT/intake/7.$H7.json ]] || fail "no record for #7"
[[ ! -e $ROOT/intake/8.$H8.json && ! -e $ROOT/intake/9.$H9.json ]] || fail "a batch or done row was read"
[[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "expected two queries"
jq -e --arg t "$TEXT" '.blob.text == $t and .files == [{"filename":"proofs/P7.lean","status":"added"}] and
  .pr_json.user.login == "u" and .pr_json.head.sha == ("a" * 40)' "$ROOT/intake/7.$H7.json" >/dev/null || fail "record"
grep -q "intake: written 1 of 1" "$ROOT/merger_out.txt" || fail "no summary"
# pull request content saying "HTTP 429" (the body above) is not GitHub limiting the intake read
[[ ! -e $ROOT/intake-429 ]] || fail "a pull request body throttled the merger"

# a fresh record is not read again; within 60 s nothing is read, even with a row to read (#9, no longer done)
rm -f "$ROOT/done/3.1"
for t in 0 15 30 59; do
  INTAKE_SCAN=0; intake_batch "$(( NOW + t ))"; wait_batch
  [[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "read again ${t}s after the last read"
done
INTAKE_SCAN=0
MERGER_INTAKE_EVERY=15 intake_batch "$(( NOW + 30 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "MERGER_INTAKE_EVERY below 60 s taken"
INTAKE_SCAN=0
MERGER_INTAKE_MAX_AGE=240 intake_batch "$(( NOW + 60 ))"; wait_batch   # (#7's record: still fresh at +60 s)
[[ -s $ROOT/intake/9.$H9.json ]] || fail "no record for #9"
grep -q 'p9:pullRequest' "$ROOT/gh.log" && ! grep -q 'p7:pullRequest(number:7){number state isDraft baseRefName headRefOid createdAt' <(tail -n 2 "$ROOT/gh.log") ||
  fail "a fresh record was read again"

# the review side takes the record (intake_record) only for its own head
PR=7 HEAD_SHA=$H7 GITHUB_WORKSPACE=$ROOT
intake_record >/dev/null || fail "own record refused"
HEAD_SHA=$H9; ! intake_record >/dev/null 2>&1 || fail "another head's record taken"
HEAD_SHA=$H7; MERGER_INTAKE_MAX_AGE=1 EPOCHSECONDS=$(( NOW + 30 )) intake_record >/dev/null 2>&1 && fail "stale record taken"

# a row the answer covered but that gives no record (two files) gets a marker and is not read again
QL+=("4	$(printf 'e%.0s' {1..40})	1	u	t	success	check-proof #10	")
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 200 ))"; wait_batch
[[ -e $ROOT/intake/10.$(printf 'e%.0s' {1..40}).none && ! -e $ROOT/intake/10.$(printf 'e%.0s' {1..40}).json ]] ||
  fail "two-file row: no marker"
n0=$(grep -c . "$ROOT/gh.log")
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 260 ))"; wait_batch
! grep -q 'p10:' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "a marked row was read again"
# a dropped record (intake_drop) is refused and not read again
PR=7 HEAD_SHA=$H7 GITHUB_WORKSPACE=$ROOT
intake_drop >/dev/null
! intake_record >/dev/null 2>&1 || fail "a dropped record was taken"
# Round 2: the marker outlives the 15-minute cleanup of records (a pull ref can be missing for days): its head is
# not read again into a record that the review's retry would take (and defer again on the missing ref)
touch -d '20 minutes ago' "$ROOT/intake/7.$H7.off"
n0=$(grep -c . "$ROOT/gh.log")
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 320 ))"; wait_batch
[[ -e $ROOT/intake/7.$H7.off ]] || fail "the 15-minute cleanup deleted a dropped head's marker"
! grep -q 'p7:' <(tail -n +$(( n0 + 1 )) "$ROOT/gh.log") || fail "a dropped head was read again after 15 minutes"
[[ ! -e $ROOT/intake/7.$H7.json ]] || fail "a dropped head got a record again"
touch -d '8 days ago' "$ROOT/intake/7.$H7.off"
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 400 ))"; wait_batch
[[ ! -e $ROOT/intake/7.$H7.off ]] || fail "a week-old marker kept"
rm -f "$ROOT/intake/7.$H7.off"

# Round 2: the read honours the dispatcher's admissions: nothing while GitHub backoff pauses admissions
# (GH_BACKOFF_UNTIL) or holds them at its cap, or the bucket is empty; never more rows than could be admitted
source "$here/tools/merger_backoff.sh"
rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none "$ROOT/done/"*
n0=$(grep -c . "$ROOT/gh.log")
GH_BACKOFF_UNTIL=$(( NOW + 1000 )); INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read while GitHub backoff paused admissions"
GH_BACKOFF_UNTIL=0 GH_BACKOFF_CAP=4 RUNNING_REVIEWS=4; INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read while admissions are held at the backoff cap"
RUNNING_REVIEWS=0 INTAKE_TOKENS=0 INTAKE_TOKENS_AT=$(( NOW + 500 )) INTAKE_RATE_AT=$(( NOW + 500 ))
INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read with no admission token"
INTAKE_TOKENS=-1 GH_BACKOFF_CAP=1; INTAKE_LAST=0 INTAKE_SCAN=0; intake_batch "$(( NOW + 500 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == $(( n0 + 2 )) ]] || fail "no read with a free admission"
[[ $(head -n $(( n0 + 1 )) "$ROOT/gh.log" | tail -n 1 | grep -o 'pullRequest(number' | wc -l) == 1 ]] ||
  fail "more pull requests read than the backoff cap admits"
GH_BACKOFF_CAP=0 GH_BACKOFF_UNTIL=0 RUNNING_REVIEWS=0 INTAKE_TOKENS=-1 INTAKE_RATE_AT=0 INTAKE_RATE_NOW=0

# 429: the read notes it; each 5-minute window with one halves the rate (240 -> 120 -> 60), at least 4
INTAKE_LAST=0 INTAKE_SCAN=0; rm -f "$ROOT/intake/"*.json "$ROOT/intake/"*.none; touch "$ROOT/limited"
intake_batch "$NOW"; wait_batch
[[ -s $ROOT/intake-429 ]] || fail "429 not noted"
# and the next read waits twice as long (120 s), then 240 s after a second one
n0=$(grep -c . "$ROOT/gh.log")
INTAKE_SCAN=0; intake_batch "$(( NOW + 60 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == "$n0" ]] || fail "read 60 s after a limited read"
INTAKE_SCAN=0; intake_batch "$(( NOW + 120 ))"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == $(( n0 + 1 )) ]] || fail "not read 120 s after a limited read"
[[ $(intake_every "$ROOT" "$(( NOW + 120 ))") == 240 ]] || fail "second limited read: $(intake_every "$ROOT" "$(( NOW + 120 ))")"
[[ $(intake_every "$ROOT" "$(( NOW + 4000 ))") == 60 ]] || fail "backoff not lifted"
rm -f "$ROOT/limited"
# a GraphQL error typed RATE_LIMITED counts too
printf '{"errors":[{"type":"RATE_LIMITED","message":"x"}]}' > "$fixture/a"; : > "$fixture/a.err"
rm -f "$ROOT/intake-429"
eval "gh() { cat $(printf %q "$fixture/a"); return 1; }"; export -f gh
echo q > "$fixture/q"; intake_graphql "$ROOT" "$fixture/q" "$fixture/a.out" || :
[[ -s $ROOT/intake-429 ]] || fail "RATE_LIMITED not noted"
unset -f gh
printf '%s\n' "$NOW" > "$ROOT/intake-429"
[[ $(intake_rate "$ROOT" "$NOW") == 120 ]] || fail "rate not halved: $(intake_rate "$ROOT" "$NOW")"
echo "$(( NOW - 400 ))" >> "$ROOT/intake-429"
[[ $(intake_rate "$ROOT" "$NOW") == 60 ]] || fail "two windows: $(intake_rate "$ROOT" "$NOW")"
[[ $(intake_rate "$ROOT" "$(( NOW + 2000 ))") == 240 ]] || fail "not lifted"
for w in 2 3 4 5; do echo "$(( NOW - 300 * w - 10 ))" >> "$ROOT/intake-429"; done
[[ $(MERGER_INTAKE_RATE=100 intake_rate "$ROOT" "$NOW") == 4 ]] || fail "floor"
# the bucket: 32 at once, then the rate (60 a minute: one a second)
printf '%s\n' "$NOW" "$(( NOW - 400 ))" > "$ROOT/intake-429"
INTAKE_TOKENS=-1 INTAKE_RATE_AT=0
# asking takes nothing (a pass that then picks no row loses no token); each started review takes one
n=0; for _ in $(seq 40); do intake_bucket_admits "$NOW" && n=$(( n + 1 )); done
[[ $n == 40 ]] || fail "asking took tokens: $n of 40"
n=0; for _ in $(seq 40); do intake_bucket_admits "$NOW" && { intake_bucket_take; n=$(( n + 1 )); }; done
[[ $n == 32 ]] || fail "burst $n"
intake_bucket_admits "$(( NOW + 1 ))" && intake_bucket_take || fail "no token after a second"
! intake_bucket_admits "$(( NOW + 1 ))" || fail "two tokens in a second"

# the dispatcher's main, noted for the reviews after a refresh; refresh every 60 s while on
intake_note_main "$ROOT"
read -r oid at < "$ROOT/intake-main"
[[ $oid == "$(git -C "$ROOT/base" rev-parse HEAD)" && $at =~ ^[0-9]{10}$ ]] || fail "main not noted"
[[ $(intake_refresh_every) == 60 ]] || fail "refresh interval"
echo off > "$ROOT/base/.github/merger-intake"
[[ $(intake_refresh_every) == 120 ]] || fail "refresh interval while off"
echo "use 1000000000" > "$ROOT/base/.github/merger-intake"
! intake_mode "$ROOT" >/dev/null || fail "expired switch on"
echo "test_merger_intake: ok"
