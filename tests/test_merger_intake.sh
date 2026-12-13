#!/usr/bin/env bash
# The dispatcher's side of the intake batch (tools/merger_intake.sh, switch .github/merger-intake): one GraphQL read for
# the queued pull requests (and one for their files' bytes) writes $ROOT/intake/<pr>.<head>.json for the reviews;
# batch rows, done rows and fresh records are not read again; a 429 or gitmon answer halves the admission rate for each
# 5-minute window it is seen in; nothing at all happens while the switch is off.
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
    head = {"7": "a", "8": "b", "9": "c"}[n] * 40
    repo["p" + n] = {"number": int(n), "state": "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": head,
        "createdAt": "2026-12-13T10:00:00Z", "title": "t", "body": "", "url": "https://github.com/example/test/pull/" + n,
        "changedFiles": 1, "author": {"__typename": "User", "login": "u"},
        "labels": {"totalCount": 0, "nodes": [], "pageInfo": {"hasNextPage": False}},
        "files": {"totalCount": 1, "nodes": [{"path": "proofs/P%s.lean" % n, "changeType": "ADDED"}]}}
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

echo "use 4102444800" > "$ROOT/base/.github/merger-intake"
touch "$ROOT/done/3.1"   # row 3 is being reviewed already
intake_batch "$NOW"; wait_batch
[[ -s $ROOT/intake/7.$H7.json ]] || fail "no record for #7"
[[ ! -e $ROOT/intake/8.$H8.json && ! -e $ROOT/intake/9.$H9.json ]] || fail "a batch or done row was read"
[[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "expected two queries"
jq -e --arg t "$TEXT" '.blob.text == $t and .files == [{"filename":"proofs/P7.lean","status":"added"}] and
  .pr_json.user.login == "u" and .pr_json.head.sha == ("a" * 40)' "$ROOT/intake/7.$H7.json" >/dev/null || fail "record"
grep -q "intake: written 1 of 1" "$ROOT/merger_out.txt" || fail "no summary"

# a fresh record is not read again; within MERGER_INTAKE_EVERY nothing is read
rm -f "$ROOT/done/3.1"
intake_batch "$NOW"; wait_batch
[[ $(grep -c . "$ROOT/gh.log") == 2 ]] || fail "read again within the interval"
INTAKE_LAST=0
intake_batch "$NOW"; wait_batch
[[ -s $ROOT/intake/9.$H9.json ]] || fail "no record for #9"
grep -q 'p9:pullRequest' "$ROOT/gh.log" && ! grep -q 'p7:pullRequest(number:7){number state isDraft baseRefName headRefOid createdAt' <(tail -n 2 "$ROOT/gh.log") ||
  fail "a fresh record was read again"

# the review side takes the record (intake_record) only for its own head
PR=7 HEAD_SHA=$H7 GITHUB_WORKSPACE=$ROOT
intake_record >/dev/null || fail "own record refused"
HEAD_SHA=$H9; ! intake_record >/dev/null 2>&1 || fail "another head's record taken"
HEAD_SHA=$H7; MERGER_INTAKE_MAX_AGE=1 EPOCHSECONDS=$(( NOW + 30 )) intake_record >/dev/null 2>&1 && fail "stale record taken"

# 429: the read notes it; each 5-minute window with one halves the rate (240 -> 120 -> 60), at least 4
INTAKE_LAST=0; rm -f "$ROOT/intake/"*.json; touch "$ROOT/limited"
intake_batch "$NOW"; wait_batch
[[ -s $ROOT/intake-429 ]] || fail "429 not noted"
[[ $(intake_rate "$ROOT" "$NOW") == 120 ]] || fail "rate not halved: $(intake_rate "$ROOT" "$NOW")"
echo "$(( NOW - 400 ))" >> "$ROOT/intake-429"
[[ $(intake_rate "$ROOT" "$NOW") == 60 ]] || fail "two windows: $(intake_rate "$ROOT" "$NOW")"
[[ $(intake_rate "$ROOT" "$(( NOW + 2000 ))") == 240 ]] || fail "not lifted"
for w in 2 3 4 5; do echo "$(( NOW - 300 * w - 10 ))" >> "$ROOT/intake-429"; done
[[ $(MERGER_INTAKE_RATE=100 intake_rate "$ROOT" "$NOW") == 4 ]] || fail "floor"
# the bucket: 32 at once, then the rate (60 a minute: one a second)
printf '%s\n' "$NOW" "$(( NOW - 400 ))" > "$ROOT/intake-429"
INTAKE_TOKENS=-1 INTAKE_RATE_AT=0
n=0; for _ in $(seq 40); do intake_bucket_admits "$NOW" && n=$(( n + 1 )); done
[[ $n == 32 ]] || fail "burst $n"
intake_bucket_admits "$(( NOW + 1 ))" || fail "no token after a second"
! intake_bucket_admits "$(( NOW + 1 ))" || fail "two tokens in a second"
# a worker log with a gitmon answer is noted
rm -f "$ROOT/intake-429"
echo 'gh: gitmon refuses to schedule us: fail-fast:network (HTTP 429)' > "$fixture/log.txt"
intake_note_log "$ROOT" "$fixture/log.txt"
[[ -s $ROOT/intake-429 ]] || fail "worker 429 not noted"

# the dispatcher's main, noted for the reviews after a refresh; refresh every 60 s while on
git init -q -b main "$ROOT/base" && git -C "$ROOT/base" -c user.name=t -c user.email=t@t commit -q --allow-empty -m m
intake_note_main "$ROOT"
read -r oid at < "$ROOT/intake-main"
[[ $oid == "$(git -C "$ROOT/base" rev-parse HEAD)" && $at =~ ^[0-9]{10}$ ]] || fail "main not noted"
[[ $(intake_refresh_every) == 60 ]] || fail "refresh interval"
echo off > "$ROOT/base/.github/merger-intake"
[[ $(intake_refresh_every) == 120 ]] || fail "refresh interval while off"
echo "use 1000000000" > "$ROOT/base/.github/merger-intake"
! intake_mode "$ROOT" >/dev/null || fail "expired switch on"
echo "test_merger_intake: ok"
