#!/usr/bin/env bash
# tools/site_batch.sh's remote path (tools/site_batch_remote.sh, SITE_REMOTE_WAVES=1) against a local origin, the mock
# site (tests/mock_site.py) and a mock checking server (tests/mock_leanfast.py, signed requests): the claim sized to the
# server's room; the whole claim sent at once (order key, client_batch_id, try_timeout_s, lease_s, oma_commit); a full
# queue (429) and room 0; a timeout under the second-try rule; faults; wave landing while a straggler runs; a statement
# and its proof in one submission; the default mode (the server's acceptance checked here); an older env_commit.
# Without SITE_REMOTE_WAVES nothing changes: tests/test_site_batch.sh. Run: bash tests/test_site_batch_remote.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000)); LPORT=$((PORT + 1))
export MOCK_SITE="$fx/site" MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
mkdir -p "$MOCK_SITE" "$MOCK_LF"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
python3 -I "$here/tests/mock_leanfast.py" "$LPORT" & MOCKLF=$!
trap 'kill $MOCK $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0
export LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=test-key LEANFAST_SECRET=$MOCK_LF_SECRET SITE_REMOTE_WAVES=1
for _ in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && curl -s -o /dev/null "$LEANFAST_URL/v1/health" && break; sleep 0.2; done

mkdir -p "$fx/bin"
printf '%s\n' '#!/usr/bin/env bash' 'echo "unexpected gh $*" >&2; exit 1' > "$fx/bin/gh"; chmod +x "$fx/bin/gh"
# a search with no open batch (tools/batch_lib.sh list_open_batches reads it through gh: none here)
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" <<< '{"total_count": 0, "incomplete_results": false, "items": []}'; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
export PATH="$fx/bin:$PATH"
# the checker here (tools/batch_check.sh's place): every call logged; rejected if it says sorry or a proof has no statement
cat > "$fx/check.sh" <<EOF
#!/usr/bin/env bash
c=\$4; f=\$(git -C "\$WS" diff --name-only "\$c^" "\$c"); echo "\$f" >> "$fx/calls"
if git -C "\$WS" show "\$c:\$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=\$(basename "\$f" .lean); pre=""
case "\$f" in proofs/*) pre=statements/\$id.lean ;; esac
if [[ -n \$pre ]] && ! git -C "\$WS" cat-file -e "\$c:\$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":"official"}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

setup() {
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "${MOCK_SITE:?}"/* "${MOCK_LF:?}"/* "$fx/groups" "$fx/calls"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "s2" > "$fx/seed/statements/s2.lean"; echo "s3" > "$fx/seed/statements/s3.lean"; echo "s4" > "$fx/seed/statements/s4.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools"
  cp "$here/tools/site_batch.sh" "$here/tools/site_batch_remote.sh" "$here/tools/batch_lib.sh" "$here/tools/leanfast.py" "$fx/repo/tools/"
  echo true > "$MOCK_SITE/live"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.%3NZ; }
claim() {   # "<seq>[/<submission>] <path> <handle> <content>" lines -> claim.json (receipt k received 3600-k s ago),
  local seq p h c out="" b s sub k=0 lines=()   # every file with slow 0 and attempts 1 (the second-try site)
  mapfile -t lines
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"; k=$(( k + 1 ))
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "$(ago $(( 3600 - k )))" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "a", model: "m", claims: [], slow: 0, attempts: 1}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
slow() { jq --argjson s "$1" --argjson n "$2" 'map(if .seq == $s then . + {slow: $n} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"; }
# shellcheck disable=SC2120  # (no arguments here: one claim each)
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
local_checks() { if [[ -s $fx/calls ]]; then grep -c . "$fx/calls"; else echo 0; fi; }
site_commits() { git --git-dir="$fx/origin.git" log --format=%s "$main0..main" | grep -c '^\[site\]' || true; }

# 1. The claim sized to the server's room; the whole claim sent at once, in receipt order, with the queue fields; the
# server's acceptance lands (land), nothing checked here; the requests signed.
setup; echo 3 > "$MOCK_LF/room"
claim <<'EOF'
11 proofs/s2.lean alice p-s2
12 proofs/s3.lean bob p-s3
13 statements/n1.lean carol n1
EOF
SITE_REMOTE_ACCEPT=land run || fail "land: $(tail -5 "$fx/err")"
jq -e 'select(.action == "claim" and .n == 3)' "$MOCK_SITE/requests.log" > /dev/null || fail "capacity-sized claim: $(grep claim "$MOCK_SITE/requests.log")"
cl=$(grep -oE 'claim c[0-9]+' "$fx/err" | head -1 | cut -d' ' -f2)
p1=$(head -1 "$MOCK_LF/posts.log")
[[ $(jq -r '.client_batch_id' <<< "$p1") == "$cl-r1" && $(jq -r '.try_timeout_s' <<< "$p1") == 1800 && $(jq -r '.lease_s' <<< "$p1") == 900 &&
   $(jq -r '.oma_commit' <<< "$p1") == "$main0" && $(jq -r '.files | length' <<< "$p1") == 3 ]] || fail "the POST: $p1"
jq -e '[.files[].order] as $o | ($o == ($o | sort)) and ($o | all(. > 1700000000000000 and . < 9000000000000000000)) and ([.files[].id] == ["s11","s12","s13"])' <<< "$p1" > /dev/null || fail "order keys: $p1"
[[ $(jq -r '.files[0].order % 1000' <<< "$p1") == 11 ]] || fail "order key: seq mod 1000"
[[ $(reported 11) == landed* && $(reported 12) == landed* && $(reported 13) == landed* ]] || fail "land: $(cat "$MOCK_SITE/reports.log")"
(( $(local_checks) == 0 )) || fail "land: checked here too: $(cat "$fx/calls")"
! jq -e 'select(.auth != true)' "$MOCK_LF/calls.log" > /dev/null || fail "an unsigned or badly signed request"
(( $(wc -l < "$MOCK_LF/posts.log") == 1 )) || fail "more than one POST"

# 2. Room 0: nothing claimed. A full queue (429) at the POST: every file back, keeping its place, nothing checked here.
setup; echo 0 > "$MOCK_LF/room"; echo "21 proofs/s2.lean alice p-s2" | claim
run || fail "room 0: $(tail -5 "$fx/err")"
! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null && grep -q "nothing claimed" "$fx/err" || fail "room 0: claimed"
setup; echo full > "$MOCK_LF/full"
printf '%s\n' "22 proofs/s2.lean alice p-s2" "23 proofs/s3.lean bob p-s3" | claim
SITE_REMOTE_429_TRIES=2 run || fail "429: $(tail -5 "$fx/err")"
[[ $(reported 22) == "defer the checking server's queue is full: tried again" && $(reported 23) == defer* ]] || fail "429: $(reported 22) / $(reported 23)"
(( $(wc -l < "$MOCK_LF/posts.log") == 2 && $(local_checks) == 0 )) || fail "429: posts $(wc -l < "$MOCK_LF/posts.log"), local $(local_checks)"
! jq -e 'select(.seq == 22 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "429: a keep"
# (a 429 that clears: the same client_batch_id posted again, accepted)
setup; echo 1 > "$MOCK_LF/full"; echo "24 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_ACCEPT=land run || fail "429 once: $(tail -5 "$fx/err")"
[[ $(reported 24) == landed* && $(jq -r .client_batch_id "$MOCK_LF/posts.log" | sort -u | wc -l) == 1 ]] || fail "429 once: $(reported 24)"

# 3. A timeout on the server: the second-try rule (first: back with slow, no try used; second: rejected), never
# re-run here; the claim's other files land.
setup
printf '%s\n' "31 statements/t1.lean alice slowpoke" "32 proofs/s2.lean bob p-s2" | claim
SITE_REMOTE_ACCEPT=land run || fail "timeout: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 31 and .outcome == "defer" and .slow == true and (.reason | startswith("second try:")))' "$MOCK_SITE/reports.log" > /dev/null || fail "timeout, first: $(reported 31)"
[[ $(reported 32) == landed* ]] && (( $(local_checks) == 0 )) || fail "timeout, first: others $(reported 32), local $(local_checks)"
setup; echo "33 statements/t1.lean alice slowpoke" | claim; slow 33 1
SITE_REMOTE_ACCEPT=land run || fail "timeout, second: $(tail -5 "$fx/err")"
[[ $(reported 33) == "rejected timeout: checked again, in a later batch"* ]] && (( $(local_checks) == 0 )) || fail "timeout, second: $(reported 33)"
! grep -qE "again, alone|checked alone" "$fx/err" || fail "timeout: checked alone here"

# 4. Faults: another fault goes back (no try used, no keep); a lint fault is checked here (the official lint);
# SITE_REMOTE_FAULT=local: the fault is checked here too. A rejection is final, with its Lean error line.
setup
printf '%s\n' "41 statements/f1.lean alice flaky" "42 statements/f2.lean bob lintbad" "43 statements/f3.lean carol rejectme" | claim
SITE_REMOTE_ACCEPT=land run || fail "faults: $(tail -5 "$fx/err")"
[[ $(reported 41) == "defer the checking server could not check it (leanfast: server crash): tried again" ]] || fail "fault: $(reported 41)"
[[ $(reported 42) == landed* && $(cat "$fx/calls") == statements/f2.lean ]] || fail "lint fault: $(reported 42) / $(cat "$fx/calls" 2>/dev/null)"
[[ $(reported 43) == "rejected Lean error: Main.lean:3:1: error: unknown identifier 'foo'" ]] || fail "rejected: $(reported 43)"
setup; echo "44 statements/f1.lean alice flaky" | claim
SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land run || fail "fault local: $(tail -5 "$fx/err")"
[[ $(reported 44) == landed* && $(local_checks) == 1 ]] || fail "fault local: $(reported 44), local $(local_checks)"

# 5. Waves: the fast files land (and are reported) while a straggler still runs; the straggler lands in a later commit.
setup; echo 8 > "$MOCK_LF/delay"
printf '%s\n' "51 statements/w1.lean alice straggler" "52 proofs/s2.lean bob p-s2" "53 proofs/s3.lean carol p-s3" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=2 run || fail "waves: $(tail -5 "$fx/err")"
[[ $(reported 51) == landed* && $(reported 52) == landed* && $(reported 53) == landed* ]] || fail "waves: $(cat "$MOCK_SITE/reports.log")"
(( $(site_commits) == 2 )) || fail "waves: $(site_commits) landing commits (want 2)"
first=$(git --git-dir="$fx/origin.git" log --reverse --format=%H "$main0..main" | head -1)
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$first" | sort | tr '\n' ' ') == "proofs/s2.lean proofs/s3.lean " ]] || fail "waves: the first wave"
[[ $(jq -r 'select(.seq == 52) | .claim' "$MOCK_SITE/reports.log" | head -1) != "" ]] &&
  awk '/"seq": 52/ { a = NR } /"seq": 51/ { b = NR } END { exit !(a && b && a < b) }' "$MOCK_SITE/reports.log" || fail "waves: not reported before the straggler"
grep -q "wave: reported 2 decided files" "$fx/err" || fail "waves: no wave report"

# 6. A statement and its proof in one submission: the statement is sent first and lands; its proof is sent in a later
# round, on the landing commit, and lands after it.
setup
printf '%s\n' "61 statements/n6.lean alice n6" "62/s61 proofs/n6.lean alice p-n6" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=1 run || fail "statement+proof: $(tail -5 "$fx/err")"
[[ $(reported 61) == landed* && $(reported 62) == landed* ]] || fail "statement+proof: $(reported 61) / $(reported 62)"
(( $(wc -l < "$MOCK_LF/posts.log") == 2 )) || fail "statement+proof: $(wc -l < "$MOCK_LF/posts.log") POSTs"
st=$(jq -r 'select(.files[0].path == "statements/n6.lean") | .oma_commit' "$MOCK_LF/posts.log"); pr=$(jq -r 'select(.files[0].path == "proofs/n6.lean") | .oma_commit' "$MOCK_LF/posts.log")
[[ $st == "$main0" && $pr == "$(reported 61 | cut -d' ' -f2)" ]] || fail "statement+proof: the proof sent on $pr (the statement landed in $(reported 61))"

# 7. The default (SITE_REMOTE_ACCEPT=check): the server's rejection is final, its acceptance is checked here (the
# official verdict) in the phase flow, a proof with its statement in the claim is checked here only.
setup
printf '%s\n' "71 statements/n7.lean alice n7" "72/s71 proofs/n7.lean alice p-n7" "73 proofs/s2.lean bob rejectme" "74 proofs/s3.lean carol p-s3" | claim
run || fail "check mode: $(tail -5 "$fx/err")"
[[ $(reported 71) == landed* && $(reported 72) == landed* && $(reported 74) == landed* && $(reported 73) == "rejected Lean error"* ]] ||
  fail "check mode: $(cat "$MOCK_SITE/reports.log")"
[[ $(sort "$fx/calls" | tr '\n' ' ') == "proofs/n7.lean proofs/s3.lean statements/n7.lean " ]] || fail "check mode: checked here: $(sort "$fx/calls" | tr '\n' ' ')"
[[ $(jq -r '[.files[].path] | join(" ")' "$MOCK_LF/posts.log") == "statements/n7.lean proofs/s2.lean proofs/s3.lean" ]] || fail "check mode: sent $(jq -c '[.files[].path]' "$MOCK_LF/posts.log")"
(( $(site_commits) == 1 )) || fail "check mode: $(site_commits) commits"

# 8. The server checked against a main older than the one the file was sent on: checked again, keeping its place.
setup; echo "81 proofs/s2.lean alice p-s2" | claim
older=$(git -C "$fx/seed" commit-tree "$(git -C "$fx/seed" rev-parse "HEAD^{tree}")" -m older); git -C "$fx/seed" push -q "file://$fx/origin.git" "$older:refs/heads/older"
echo "$older" > "$MOCK_LF/env"
SITE_REMOTE_ACCEPT=land run || fail "older env: $(tail -5 "$fx/err")"
[[ $(reported 81) == "defer the checking server checked it against an older main than this claim needs"* ]] || fail "older env: $(reported 81)"

# 7b. check: a straggler is not waited for past SITE_REMOTE_WAIT_MAX: checked here (its batch cancelled on the server)
setup; echo 8 > "$MOCK_LF/delay"
printf '%s\n' "75 proofs/s2.lean alice straggler" "76 proofs/s3.lean bob rejectme" | claim
SITE_REMOTE_WAIT_MAX=2 run || fail "check straggler: $(tail -5 "$fx/err")"
[[ $(reported 75) == landed* && $(reported 76) == "rejected Lean error"* && $(cat "$fx/calls") == proofs/s2.lean ]] || fail "check straggler: $(reported 75) / $(reported 76)"
jq -e 'select(.method == "DELETE")' "$MOCK_LF/calls.log" > /dev/null || fail "check straggler: its batch not cancelled"

# 9. Not configured (no SITE_REMOTE_WAVES): the server is never asked; checked here, as before.
setup; echo "91 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_WAVES=0 run || fail "off: $(tail -5 "$fx/err")"
[[ $(reported 91) == landed* && $(local_checks) == 1 && ! -s $MOCK_LF/calls.log ]] || fail "off: $(reported 91), local $(local_checks)"

echo
if (( FAILS == 0 )); then echo "site batch remote: all checks passed"; else echo "site batch remote: $FAILS FAILED"; exit 1; fi
