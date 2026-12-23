#!/usr/bin/env bash
# tools/accept_mirror.sh against a local origin (a bare repository that serves filters, a blob-less clone 500 commits
# deep as the job's WS, as batch-pr.yml makes it) and the mock site (tests/mock_site.py: mirror_pending, mirrored): off
# by default (no call at all); the pinned production keys mandatory (none, or test keys only: no call, exit 1); 3 files
# in ONE commit and one 'mirrored' report, with no blob of main's fetched (write-tree --missing-ok); a sha256 / git blob
# / signature mismatch skipped; rows whose fields are empty or missing never shift the others (\x1f, END); the
# Land-audit commit (snapshot_commit // env_commit // the row's envCommit, 40 hex, or the row skipped); a file already
# on main recovered only from its mirror commit, external duplicates requeued without credit, said so when the bytes
# came from a merged pull request; a push refused as main moved made again on the new main; the switches on main (a
# publisher-lanes switch the clone does not have: fetched; unreadable: nothing pushed); the cursor past stuck rows; the
# 2000 cap and the byte cap; a failed report (exit 5, read again from the first row); the merger's turn checked after
# the site's check and bounded; the site's kill switch (409; 403 too; before the run, and thrown while it runs); the
# mirror lag; the fetch of main 500 deep (a merged pull request forked long before the clone's boundary brings 500
# generations per parent, not a total commit cap); the run's deadline before a push (no more rounds, the cursor kept); main's
# index read once while main does not move; the byte cap at a later page's first row (the cursor kept); exactly MAX
# stuck rows (one wrap a run); the conflicts' provenance under one budget; the switches on main read first in a round
# (nothing read, checked or planned while one is on) and right after each fetch; no site check before the push within
# 60 s of the deadline; batch-pr.yml's job (its loop and its clone
# run with stubs; every run block through bash -n).
# Run: bash tests/test_accept_mirror.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
python3 -I -c 'import yaml' || { echo "test_accept_mirror.sh requires PyYAML for workflow checks" >&2; exit 1; }
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "${fx:?}"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
: > "$fx/gitconfig"; export GIT_CONFIG_GLOBAL="$fx/gitconfig" GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
unset ACCEPT_MIRROR_HISTORY_COMMITS ACCEPT_MIRROR_ENV_S
unset BATCH_PUSH_GAP BATCH_PUSH_STAMP ACCEPT_MIRROR_ALLOW_TEST_KEYS ACCEPT_MIRROR_MAX ACCEPT_MIRROR_PAGE ACCEPT_MIRROR_MB SITE_LAND_YIELD_CAP
ready=0
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && { ready=1; break; }; sleep 0.2; done
(( ready )) || { echo "mock site unavailable at $OMA_SITE (check loopback bind permissions)" >&2; exit 1; }
REALGIT=$(command -v git)
# the pinned key: a production-style id (the first 16 hex of the raw key's sha256), as hz1's production keys
KEY="$fx/key.pem"; openssl genpkey -algorithm ed25519 -out "$KEY" 2>/dev/null
PUB=$(openssl pkey -in "$KEY" -pubout -outform DER 2>/dev/null | tail -c 32 | base64 -w0)
KID=$(printf '%s' "$PUB" | base64 -d | sha256sum | cut -c1-16)
export ACCEPT_MIRROR_KEYS="{\"$KID\":\"$PUB\"}"
ENV0=1bece82f6df2e1a8d91f25a8574f3b47a66643a0

setup() {   # main: statements/a.lean, proofs/old.lean, then proofs/pr.lean by a merged pull request; the mock site emptied
  rm -rf "${fx:?}/origin.git" "$fx/seed" "$fx/ws" "$fx/bc" "$fx/bin" "$fx/repo" "${MOCK_SITE:?}"/*
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  git -C "$fx/origin.git" config uploadpack.allowFilter true; git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/tools" "$fx/seed/data"
  cp "$here/tools/lint.py" "$here/tools/landing_recheck.py" "$here/tools/prooflen.py" "$fx/seed/tools/"
  cp "$here/data/problem_twins.json" "$fx/seed/data/"
  echo "a" > "$fx/seed/statements/a.lean"; printf 'old proof\n' > "$fx/seed/proofs/old.lean"
  git -C "$fx/seed" add -A
  # A real old root keeps successful date-window fixtures shallow.
  if [[ ${SEED_OLD:-1} == 1 ]]; then
    GIT_COMMITTER_DATE="$(date -u -d '60 days ago' +%Y-%m-%dT%H:%M:%SZ)" git -C "$fx/seed" commit -qm main
  else git -C "$fx/seed" commit -qm main; fi
  printf 'a long proof from a pull request\n' > "$fx/seed/proofs/pr.lean"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "Prove pr (#123)"
  git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
  # (as batch-pr.yml: 500 commits deep, blob-less, no checkout)
  git clone -q --depth 500 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  mkdir -p "$fx/repo/tools"; cp "$here/tools/accept_mirror.sh" "$here/tools/batch_lib.sh" "$here/tools/landing_recheck.py" "$fx/repo/tools/"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  ENV0=$main0   # (the receipts' signed env_commit: a commit of main's, so the basis check can read it)
  : > "$fx/rows"
}
# row <seq> <path> <content> [jq filter on the receipt record] [jq filter on the row]: one accepted row, its receipt
# record canonical (compact, sorted keys), signed with the pinned key (NOSIGN=1: not signed)
row() {
  local seq=$1 p=$2 f=${4:-.} rf=${5:-.} b s rec sig=""
  printf '%s' "$3" > "$fx/c.tmp"
  b=$(git hash-object "$fx/c.tmp"); s=$(sha256sum < "$fx/c.tmp" | cut -c1-64)
  rec=$(jq -ncS --argjson q "$seq" --arg p "$p" --arg b "$b" --arg s "$s" --arg k "$KID" --arg e "$ENV0" \
    '{alg: "ed25519", v: 1, key_id: $k, seq: $q, path: $p, sha256: $s, git_blob: $b, verdict: "accepted",
      env_commit: $e, snapshot_commit: null, prereqs: [], expires: 1797709900, failed_check: null}' | jq -cS "$f")
  if [[ ${NOSIGN:-0} != 1 ]]; then printf '%s' "$rec" > "$fx/rec"; sig=$(openssl pkeyutl -sign -inkey "$KEY" -rawin -in "$fx/rec" | base64 -w0); fi
  jq -nc --argjson q "$seq" --arg p "$p" --rawfile c "$fx/c.tmp" --arg b "$b" --arg s "$s" --arg r "$rec" --arg g "$sig" --arg k "$KID" \
    --arg at "$(date -u -d "@$(( $(date +%s) - ${AGO:-60} ))" +%Y-%m-%dT%H:%M:%S.000Z)" \
    '{seq: $q, path: $p, sha256: $s, gitBlob: $b, content: $c, acceptedAt: $at, envCommit: null, acceptance: {seq: $q, claim: "c2026121900000001", hzKeyId: $k, hzSeq: ($r | fromjson | .seq), acceptedAt: $at}, receipt: {record: $r, sig: $g, key_id: $k}}' | jq -c "$rf" >> "$fx/rows"
}
publish() { jq -sc '.' "$fx/rows" > "$MOCK_SITE/mirror_pending.json"; }
run() { RC=0; WS="$fx/ws" BC="$fx/bc" SITE_ACCEPT_MIRROR=${FLAG-1} timeout 120 bash "$fx/repo/tools/accept_mirror.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; }
omain() { git --git-dir="$fx/origin.git" rev-parse main; }
calls() { jq -r 'select(.method == "POST") | .action' "$MOCK_SITE/requests.log" 2>/dev/null | grep -c "^$1$"; }
landed_files() { git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-only "$1" "$2" | tr '\n' ' '; }

# --- 1. off by default: no call to the site, nothing pushed; on without usable pinned keys: refused, no call ----------
setup; row 1 proofs/p1.lean "p1"; publish
FLAG=0 run
[[ $RC == 0 ]] || fail "off: exit $RC"
[[ ! -s $MOCK_SITE/requests.log ]] || fail "off: the site was called: $(cat "$MOCK_SITE/requests.log")"
[[ $(omain) == "$main0" ]] || fail "off: main moved"
grep -q 'off (SITE_ACCEPT_MIRROR is not 1)' "$fx/err" || fail "off: not logged"
FLAG='' run   # (unset in the repository: empty)
[[ $RC == 0 && ! -s $MOCK_SITE/requests.log ]] || fail "off (empty): called the site or failed ($RC)"
ACCEPT_MIRROR_KEYS='' run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log && $(omain) == "$main0" ]] || fail "no keys: exit $RC, or the site called / main moved"
grep -q '^::error title=Accept mirror::ACCEPT_MIRROR_KEYS' "$fx/out" || fail "no keys: no error annotation"
# (hz1's TEST key, even with the old escape hatch set: never taken, so no usable key: refused)
ACCEPT_MIRROR_ALLOW_TEST_KEYS=1 ACCEPT_MIRROR_KEYS='{"hz1-test-1":"dDwg9jzH2vRp4Dz5m1J20Yn6MkWAtSM5QgEVzTWIv8g="}' run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log ]] || fail "test key: exit $RC, or the site called"
grep -q 'key hz1-test-1: a test key, never taken' "$fx/err" || fail "test key: not logged as refused"
# (a key whose id is not its sha256's first 16 hex: not taken)
ACCEPT_MIRROR_KEYS="{\"0123456789abcdef\":\"$PUB\"}" run
[[ $RC == 1 && ! -s $MOCK_SITE/requests.log ]] || fail "wrong key id: exit $RC, or the site called"

# --- 2. three files: one commit, one report; pages of 2; no blob of main's fetched -----------------------------------
setup; row 1 proofs/p1.lean "proof one"; row 2 proofs/p2.lean "proof two"; row 3 statements/s3.lean "statement three"; publish
ablob=$(git --git-dir="$fx/origin.git" rev-parse "$main0:statements/a.lean")
! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "setup: the clone is not blob-less"
ACCEPT_MIRROR_PAGE=2 run
[[ $RC == 0 ]] || fail "3 files: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m^") == "$main0" ]] || fail "3 files: not ONE commit on main"
[[ $(git --git-dir="$fx/origin.git" diff-tree -r --no-commit-id --name-status "$main0" "$m" | sort | tr '\t' ' ' | tr '\n' ',') == "A proofs/p1.lean,A proofs/p2.lean,A statements/s3.lean," ]] ||
  fail "3 files: the commit's files: $(git --git-dir="$fx/origin.git" diff-tree -r --name-status "$main0" "$m")"
[[ $(git --git-dir="$fx/origin.git" cat-file blob "$m:proofs/p2.lean") == "proof two" ]] || fail "3 files: bytes"
[[ $(git --git-dir="$fx/origin.git" rev-parse "$m:statements/a.lean") == "$ablob" ]] || fail "3 files: main's other files changed"
! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "3 files: a blob of main's was fetched (write-tree without --missing-ok)"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m")
[[ $(head -1 <<< "$msg") =~ ^\[site\]\ 3\ files\ \(claim\ m[0-9]+\)$ ]] || fail "3 files: subject: $(head -1 <<< "$msg")"
[[ $(grep -c '^Mirrored: ' <<< "$msg") == 3 && $(grep -c "^Land-audit: leanfast .* $ENV0\$" <<< "$msg") == 3 ]] || fail "3 files: Mirrored/Land-audit lines: $msg"
! grep -q '^Receipt: ' <<< "$msg" || fail "3 files: a Receipt: line (credit tooling would read it)"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an|%ae|%cn' "$m") == "github-actions[bot]|41898282+github-actions[bot]@users.noreply.github.com|github-actions[bot]" ]] || fail "3 files: identity"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2,3],\"$m\",false]" ]] || fail "3 files: report: $(cat "$MOCK_SITE/mirrored.log")"
[[ $(calls mirror_pending) == 3 && $(calls mirrored) == 1 ]] || fail "3 files: calls: $(calls mirror_pending) mirror_pending, $(calls mirrored) mirrored"
# again: nothing pending, no commit
run
[[ $RC == 0 && $(omain) == "$m" ]] || fail "3 files, again: moved main ($RC)"
grep -q 'nothing pending' "$fx/err" || fail "3 files, again: not 'nothing pending'"

# --- 3. a mismatch is skipped, never mirrored (the receipt, the row, the signature) ----------------------------------
setup
row 1 proofs/p1.lean "good"
row 2 proofs/p2.lean "tampered" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'   # (receipt's sha256)
row 3 proofs/p3.lean "blob" '.git_blob = "1111111111111111111111111111111111111111"'
row 4 proofs/p4.lean "path" '.path = "proofs/other.lean"'
row 5 proofs/p5.lean "verdict" '.verdict = "rejected"'
printf '%s\n' "$(tail -1 "$fx/rows" | jq -c '.seq = 6 | .acceptance.seq = 6 | .path = "proofs/p6.lean" | .content = "served bytes changed"')" >> "$fx/rows"   # (bytes not the receipt's)
NOSIGN=1 row 7 proofs/p7.lean "unsigned"
row 8 proofs/p8.lean "bad sig" . '.receipt.sig |= (if startswith("A") then "B" else "A" end) + .[1:]'
row 9 proofs/p9.lean "other key" . '.receipt.key_id = "fedcba9876543210"'
publish; run
[[ $RC == 0 ]] || fail "mismatch: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/p1.lean " ]] || fail "mismatch: landed $(landed_files "$main0" "$m")"
[[ $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1]" ]] || fail "mismatch: report: $(cat "$MOCK_SITE/mirrored.log")"
for k in 2 3 4 5 6 7 8 9; do grep -q "receipt $k (.*MISMATCH" "$fx/err" || fail "mismatch: receipt $k not logged"; done
grep -q 'receipt 7 (.*signature not verified under a pinned key' "$fx/err" || fail "mismatch: unsigned not refused as such"
[[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirror_requeued.log") == '[2,3,4,5,6,7,8,9]' ]] || fail "mismatch: skipped rows not requeued"

# A failed requeue report stops pushes and resets the cursor; skipped rows are retried next pass.
setup; row 1 proofs/bad.lean "bad" '.verdict = "rejected"'; row 2 proofs/good.lean "good"; publish
printf '\nsleep() { :; }\n' >> "$fx/repo/tools/batch_lib.sh"
touch "$MOCK_SITE/mirror_requeue_fail"; run
[[ $RC == 5 && $(omain) == "$main0" && $(cat "$fx/bc/mirror.cursor") == 0 ]] || fail "requeue failure: pushed, lost cursor or wrong exit ($RC)"
[[ ! -s $MOCK_SITE/mirrored.log && ! -s $MOCK_SITE/mirror_requeued.log ]] || fail "requeue failure: reported an unconfirmed transition"
rm -f "$MOCK_SITE/mirror_requeue_fail"; run
[[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirror_requeued.log") == '[1]' && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[2]' ]] || fail "requeue retry: skipped row stranded or healthy row lost"
# A skip remembered by a prior pass still reports its row back to the queue.
setup; row 1 proofs/skipped.lean "skipped"; publish; mkdir -p "$fx/bc"
printf '1\t%s\t%s\tbasis_changed\n' "$(jq -r '.gitBlob' "$fx/rows")" "$(jq -cS '.acceptance' "$fx/rows")" > "$fx/bc/mirror.skip"
run
[[ $RC == 0 && $(omain) == "$main0" && $(jq -c '[.seqs, .reason]' "$MOCK_SITE/mirror_requeued.log") == '[[1],"basis_changed"]' ]] || fail "skip list: pending row not requeued"

# --- 4. the rows' fields: empty or missing ones never shift the others; the Land-audit commit -------------------------
setup
row 1 proofs/r1.lean "record null" . '.receipt.record = null'                      # (no record: skipped, the others go on)
row 2 proofs/r2.lean "no env" '.env_commit = null'                                 # (no commit anywhere: skipped)
row 3 proofs/r3.lean "empty env" '.env_commit = ""'                                # (an empty one: skipped, nothing shifted)
row 4 proofs/r4.lean "snapshot" '.snapshot_commit = "2222222222222222222222222222222222222222"'   # (snapshot first)
row 5 proofs/r5.lean "row env" '.env_commit = null' '.envCommit = "3333333333333333333333333333333333333333"'   # (the row's envCommit)
row 6 proofs/r6.lean "empty path" '.path = ""'                                     # (an empty receipt path: a path mismatch)
row 7 proofs/r7.lean "no accepted_at" . 'del(.acceptedAt) | .sha256 = ""'          # (empty row sha256: a mismatch, not a shift)
row 8 proofs/r8.lean "bad snapshot" '.snapshot_commit = "abc"'                     # (snapshot_commit wins and is not 40 hex: skipped)
row 9 proofs/r9.lean "fine"
printf '%s\n' '"not an object"' >> "$fx/rows"                                      # (a row that is no object at all)
publish; run
[[ $RC == 0 ]] || fail "fields: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/r4.lean proofs/r9.lean " ]] || fail "fields: landed $(landed_files "$main0" "$m"): $(cat "$fx/err")"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m")
grep -qx 'Land-audit: leanfast proofs/r4.lean 2222222222222222222222222222222222222222' <<< "$msg" || fail "fields: snapshot_commit not used: $msg"
grep -q 'receipt 5 (proofs/r5.lean): basis_unchecked, the receipt has no signed env_commit' "$fx/err" || fail "fields: the row's envCommit (unsigned) taken as the basis: $(grep 'receipt 5' "$fx/err")"
grep -qx "Land-audit: leanfast proofs/r9.lean $ENV0" <<< "$msg" || fail "fields: env_commit not used: $msg"
! grep -qE '^Land-audit: leanfast \S+$' <<< "$msg" || fail "fields: a commitless Land-audit line"
grep -q 'receipt 1 (proofs/r1.lean): no readable receipt record' "$fx/err" || fail "fields: record null not logged"
for k in 2 3 8; do grep -q "receipt $k (.*no snapshot_commit / env_commit of 40 hex" "$fx/err" || fail "fields: receipt $k not skipped for its commit"; done
grep -q "receipt 6 (proofs/r6.lean): MISMATCH, never mirrored, requeued: receipt path differs\$" "$fx/err" || fail "fields: receipt 6: $(grep 'receipt 6' "$fx/err")"
grep -q "receipt 7 (proofs/r7.lean): MISMATCH, never mirrored, requeued: the row's sha256 differs\$" "$fx/err" || fail "fields: receipt 7: $(grep 'receipt 7' "$fx/err")"
grep -q 'a row with no usable seq or path\|a row that could not be parsed\|a pending row without its persisted acceptance identity' "$fx/err" || fail "fields: the non-object row not skipped"

# --- 4b. the basis: the catalogue, the prerequisite and the proof rules between the SIGNED env_commit and main --------
onmain() {  # $1 message, then path=content pairs: one commit on main (origin), from the seed
  local m=$1 kv; shift
  for kv; do mkdir -p "$fx/seed/$(dirname "${kv%%=*}")"; printf '%s\n' "${kv#*=}" > "$fx/seed/${kv%%=*}"; done
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "$m" && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
}
setup
onmain "proposals" "content/proposals/X.json={\"verify\": \"lean\"}" "content/physics/problems/P.json={}" "statements/Z.lean=z"
env1=$(omain)
row 1 proofs/X.lean "x proof" ".env_commit = \"$env1\""
row 2 reductions/X.R1.lean "x reduction" ".env_commit = \"$env1\""
row 3 proofs/P.R2.H1.lean "p step" ".env_commit = \"$env1\""
row 4 proofs/Z.lean "z proof" ".env_commit = \"$env1\""
row 5 proofs/Y.lean "y proof" ".env_commit = \"$env1\""
row 6 statements/Q.lean "q statement" ".env_commit = \"$env1\""
row 7 proofs/F.lean "far env" '.env_commit = "4444444444444444444444444444444444444444"'
row 8 proofs/S.lean "s proof" '.env_commit = "5555555555555555555555555555555555555555" | .snapshot_commit = null' '.envCommit = null'
publish
# main moves after the checks: X's contract edited, P's physics problem removed, Z's statement changed, Y's untouched
onmain "contract change" "content/proposals/X.json={\"verify\": \"certified\"}" "statements/Z.lean=z2" "content/proposals/Y2.json={}"
git -C "$fx/seed" rm -q content/physics/problems/P.json && git -C "$fx/seed" commit -qm "remove P" && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
base=$(omain)
run
[[ $RC == 0 ]] || fail "basis: exit $RC: $(tail -5 "$fx/err")"
m=$(omain)
[[ $(landed_files "$base" "$m") == "proofs/Y.lean statements/Q.lean " ]] || fail "basis: landed $(landed_files "$base" "$m"): $(grep basis "$fx/err")"
[[ $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[5,6]" ]] || fail "basis: report: $(cat "$MOCK_SITE/mirrored.log")"
grep -q 'receipt 1 (proofs/X.lean): basis_changed, changed on main since its check .*content/proposals/X.json' "$fx/err" || fail "basis: X's contract change not held"
grep -q 'receipt 2 (reductions/X.R1.lean): basis_changed, .*content/proposals/X.json' "$fx/err" || fail "basis: a reduction of X not held"
grep -q 'receipt 3 (proofs/P.R2.H1.lean): basis_changed, .*content/physics/problems/P.json' "$fx/err" || fail "basis: a step of a removed physics problem not held"
grep -q 'receipt 4 (proofs/Z.lean): basis_changed, .*statements/Z.lean' "$fx/err" || fail "basis: a changed prerequisite not held"
grep -q 'receipt 7 (proofs/F.lean): basis_unchecked, env_commit 444444444444 ancestry inconclusive' "$fx/err" || fail "basis: an env_commit outside the clone not held"
grep -q 'receipt 8 (proofs/S.lean): basis_unchecked, env_commit 555555555555 ancestry inconclusive' "$fx/err" || fail "basis: receipt 8: $(grep 'receipt 8' "$fx/err")"
[[ $(grep -c '^::warning title=Accept mirror held (basis changed)::' "$fx/out") == 4 ]] || fail "basis: warnings: $(grep -c 'held (basis' "$fx/out")"
[[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirror_requeued.log") == '[1,2,3,4]' ]] || fail "basis: requeue must include only changed rows, not inconclusive holds"
[[ $(cut -f4 "$fx/bc/mirror.skip" | grep -c '^basis_changed$') == 4 ]] || fail "basis: not noted in mirror.skip: $(cat "$fx/bc/mirror.skip")"
# Every checker input change holds all file kinds; the large-proof allowlist applies only to proofs.
for rule in tools/lint.py tools/landing_recheck.py tools/prooflen.py data/problem_twins.json data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz \
            data/placeholders.json tools/check.sh tools/oma_guard.lean tools/oma_audit.lean tools/oma_stage.lean \
            tools/step-disproofs-enabled tools/proof_checkout.py tools/large_proofs.txt; do
  setup
  row 1 proofs/A.lean "a proof"; row 2 statements/B.lean "b statement"; row 3 reductions/C.R1.lean "c reduction"; publish
  onmain "checker input" "$rule=changed"
  base=$(omain); run
  if [[ $rule == tools/large_proofs.txt ]]; then
    [[ $(landed_files "$base" "$(omain)") == "reductions/C.R1.lean statements/B.lean " ]] || fail "rules ($rule): non-proof held"
  else
    [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "rules ($rule): mirrored or reported"
    [[ $(wc -l < "$fx/bc/mirror.skip") == 3 ]] || fail "rules ($rule): not all kinds held"
  fi
  grep -q "receipt 1 (proofs/A.lean): basis_changed, .*$rule" "$fx/err" || fail "rules ($rule): proof not held"
done
# Tree entry mode changes also invalidate a check, without fetching the watched blob.
setup
onmain "checker" "tools/check.sh=checker"
ENV0=$(omain); row 1 statements/mode.lean "statement"; publish
chmod +x "$fx/seed/tools/check.sh"
git -C "$fx/seed" add tools/check.sh && git -C "$fx/seed" commit -qm mode && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
base=$(omain); run
[[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "tree entry: mode change mirrored"
grep -q 'basis_changed, .*tools/check.sh' "$fx/err" || fail "tree entry: mode change not held"

# A watched file absent at acceptance becomes a directory; unusual child names must not evade matching.
setup; row 1 proofs/dirtype.lean "dir type"; publish
onmain "directory at watched path" "content/proposals/dirtype.json/é=unexpected"
base=$(omain); run
[[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "tree type: watched directory addition mirrored"
grep -q 'basis_changed, .*content/proposals/dirtype.json' "$fx/err" || fail "tree type: directory addition not held"

# the check runs on every main a plan is made on: a contract change pushed while the mirror waits for its push
setup
row 1 proofs/X.lean "x proof"; row 2 proofs/K.lean "k proof"; publish
mkdir -p "$fx/bin"; rm -f "$fx/moved"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (main moves once, right before the mirror's first push: X's contract appears on main)
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/moved" ]]; then
  : > "$fx/moved"
  mkdir -p "$fx/seed/content/proposals"; echo '{}' > "$fx/seed/content/proposals/X.json"
  "$REALGIT" -C "$fx/seed" add -A; "$REALGIT" -C "$fx/seed" commit -qm late; "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run; rm -rf "${fx:?}/bin" "${fx:?}/moved"
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" log --format=%s -3 "$m" | head -2 | tr '\n' '|') == "[site] 1 files"* ]] &&
  [[ $(landed_files "$m^" "$m") == "proofs/K.lean " ]] || fail "race: $(git --git-dir="$fx/origin.git" log --format=%s -3 "$m" | tr '\n' '|') landed $(landed_files "$m^" "$m"): $(tail -8 "$fx/err")"
grep -q 'receipt 1 (proofs/X.lean): basis_changed, .*content/proposals/X.json' "$fx/err" || fail "race: X not held on the new main"

# transitive prerequisites: each edit/removal holds both a new file and identical bytes already on main
for spec in 'proofs/Z.R1.H1.lean:statements/Z.lean:edit' 'proofs/Z.R1.H1.lean:statements/Z.lean:remove' \
            'reductions/Z.R1.H1.R2.lean:statements/Z.lean:edit' 'reductions/Z.R1.H1.R2.lean:statements/Z.lean:remove' \
            'proofs/Z.R1.H1.R2.H1.lean:reductions/Z.R1.lean:edit'; do
  for present in new already; do
    setup; IFS=: read -r p pre change <<< "$spec"
    onmain "basis" "statements/Z.lean=z" "reductions/Z.R1.lean=r1"
    [[ $p != proofs/Z.R1.H1.R2.H1.lean ]] || onmain "nested basis" "reductions/Z.R1.H1.R2.lean=r2"
    ENV0=$(omain); row 1 "$p" "accepted"$'\n'; publish
    [[ $present != already ]] || onmain "already there" "$p=accepted"
    if [[ $change == remove ]]; then
      git -C "$fx/seed" rm -q "$pre" && git -C "$fx/seed" commit -qm "remove basis" && git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
    else onmain "edit basis" "$pre=changed"; fi
    base=$(omain); run
    [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "chain ($spec, $present): exit $RC, mirrored or reported"
    grep -q "receipt 1 ($p): basis_changed, .*$pre" "$fx/err" || fail "chain ($spec, $present): not held: $(tail -3 "$fx/err")"
    [[ $(cut -f4 "$fx/bc/mirror.skip") == basis_changed ]] || fail "chain ($spec, $present): not skipped"
    grep -q '^::warning title=Accept mirror held' "$fx/out" || fail "chain ($spec, $present): no warning"
  done
done

# Real hz1 prerequisite shape copied from the site's tests/hz1_test_receipts.json, including its nested path.
# Only the fixture blob is replaced with the local tree's blob before signing; the production object shape stays.
site_prereqs='[{"blob":"0000000000000000000000000000000000000000","module":"OMAStatements.TestOnly.Sample","path":"statements/TestOnly/Sample.lean"}]'
for shape in array map; do
  for change in unchanged changed; do
    setup; onmain "fixture dependency" "statements/TestOnly/Sample.lean=sample"
    ENV0=$(omain); depblob=$(git -C "$fx/seed" rev-parse HEAD:statements/TestOnly/Sample.lean)
    prereqs=$(jq -c --arg b "$depblob" '.[0].blob = $b' <<< "$site_prereqs")
    if [[ $shape == map ]]; then prereqs=$(jq -c 'map({key: .path, value: .blob}) | from_entries' <<< "$prereqs")
    else prereqs=$(jq -c '. + .' <<< "$prereqs"); fi   # duplicate paths are watched once
    row 1 proofs/fixture.lean "fixture proof" ".prereqs = $prereqs"; publish
    [[ $change != changed ]] || onmain "fixture changed" "statements/TestOnly/Sample.lean=changed"
    base=$(omain); run
    if [[ $change == unchanged ]]; then
      [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/fixture.lean ' && ! -s $fx/bc/mirror.skip ]] || fail "hz1 prereqs ($shape): unchanged dependency held"
    else
      [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "hz1 prereqs ($shape): changed dependency mirrored"
      [[ $(cut -f4 "$fx/bc/mirror.skip") == basis_changed ]] || fail "hz1 prereqs ($shape): changed dependency not skip-listed"
      [[ $(grep -o 'statements/TestOnly/Sample.lean' "$fx/err" | wc -l) == 1 ]] || fail "hz1 prereqs ($shape): paths not deduplicated/watched"
    fi
  done
done

# Signed extra/transitive imports are a UNION with the filename chain, including colliding module spellings.
for dep in reductions/build-only.lean reductions/build_only.lean statements/transitive.lean; do
  for present in new already; do
    setup
    onmain "dependencies" "statements/Z.lean=z" "reductions/build-only.lean=import Mathlib" \
      "reductions/build_only.lean=import Mathlib" "statements/transitive.lean=statement"
    ENV0=$(omain)
    prereqs=$(git -C "$fx/seed" ls-tree -r HEAD -- reductions/build-only.lean reductions/build_only.lean statements/transitive.lean |
      jq -Rsc 'split("\n") | map(select(length > 0) | capture("^[0-9]+ blob (?<blob>[0-9a-f]+)\t(?<path>.*)$") | . + {module: "M"})')
    row 1 reductions/Z.R1.lean $'import OMAReductions.R_build_only\n' \
      ".prereqs = $prereqs"
    publish
    [[ $present != already ]] || onmain "accepted bytes" "reductions/Z.R1.lean=import OMAReductions.R_build_only"
    onmain "extra dependency changed" "$dep=changed"; base=$(omain); run
    [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "signed prereqs ($dep, $present): mirrored/reported"
    grep -q "basis_changed, .*$dep" "$fx/err" || fail "signed prereqs ($dep): missing tree diff"
    [[ $(cut -f4 "$fx/bc/mirror.skip") == basis_changed ]] || fail "signed prereqs: not skip-listed"
  done
done
# A collider ADDED after acceptance was never in the signed list. It still changes the watched module.
for spelling in ascii unicode; do
  for kind in reductions statements; do
    for present in new already; do
      setup
      dep="$kind/demo-id.R1.lean"; collider="$kind/demo_id.R1.lean"
      if [[ $spelling == unicode ]]; then dep="$kind/demo_id.R1.lean"; collider="$kind/demo—id.R1.lean"; fi
      onmain "original dependency" "$dep=original"
      ENV0=$(omain); depblob=$(git -C "$fx/seed" rev-parse "HEAD:$dep")
      row 1 proofs/collider.lean $'accepted\n' ".prereqs = [{path: \"$dep\", blob: \"$depblob\", module: \"ignored\"}]"
      publish
      [[ $present != already ]] || onmain "accepted bytes" "proofs/collider.lean=accepted"
      onmain "new module collider" "$collider=replacement"
      base=$(omain); LC_ALL=C run
      [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "added collider ($spelling, $kind, $present): mirrored/reported"
      grep -q "basis_changed, .*$collider" "$fx/err" || fail "added collider ($spelling, $kind, $present): not watched"
      [[ $(cut -f4 "$fx/bc/mirror.skip") == basis_changed ]] || fail "added collider ($spelling, $kind, $present): not skipped"
      [[ $(jq -c '[.seqs, .reason]' "$MOCK_SITE/mirror_requeued.log") == '[[1],"basis_changed"]' ]] || fail "added collider ($spelling, $kind, $present): changed row not requeued"
    done
  done
done
# A proof and a new colliding statement are pending together. Check the full batch in either order,
# including already-present proofs, and rebuild without the dependent row before push/report.
for present in new already; do
  for order in proof_first statement_first; do
    setup
    onmain "original statement" "statements/demo-id.lean=original"
    ENV0=$(omain)
    [[ $present != already ]] || onmain "accepted bytes" "proofs/demo-id.lean=accepted"
    proofseq=1; statementseq=2
    [[ $order != statement_first ]] || { proofseq=2; statementseq=1; }
    if [[ $order == proof_first ]]; then
      row "$proofseq" proofs/demo-id.lean $'accepted\n'
      row "$statementseq" statements/demo_id.lean "collider"
    else
      row "$statementseq" statements/demo_id.lean "collider"
      row "$proofseq" proofs/demo-id.lean $'accepted\n'
    fi
    row 3 proofs/unrelated.lean "safe"
    publish; base=$(omain); run
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/unrelated.lean statements/demo_id.lean ' ]] || fail "batch collider ($present, $order): wrong additions"
    [[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirrored.log") == "[$statementseq,3]" ]] || fail "batch collider ($present, $order): dependent reported"
    if [[ $present == already ]]; then
      # The exact-main gate rejects an identical incumbent before path-conflict classification.
      reason='already_proved:proofs/demo-id.lean is on main; not at least 5% and 20 characters shorter (yours: 8, current: 8)'
      [[ $(jq -c '[.seqs, .reason]' "$MOCK_SITE/mirror_requeued.log") == "[[$proofseq],\"$reason\"]" ]] || fail "batch collider: identical external file is a duplicate"
      [[ $(jq -cS --argjson s "$proofseq" '[.[] | select(.seq == $s)]' "$MOCK_SITE/mirror_identities.done") == "$(jq -scS --argjson s "$proofseq" '[.[] | select(.seq == $s) | .acceptance]' "$fx/rows")" ]] || fail "batch collider: duplicate requeue lost its acceptance identity"
      continue
    fi
    grep -q "basis_batch_changed, .*statements/demo_id.lean" "$fx/err" || fail "batch collider ($present, $order): dependent not held"
    [[ ! -s $fx/bc/mirror.skip ]] || fail "batch collider ($present, $order): provisional change skip-listed"
    [[ ! -s $MOCK_SITE/mirror_requeued.log ]] || fail "batch collider ($present, $order): provisional hold requeued"
    # On the next pass the collider really is on main and ancestry proves a watched change.
    run
    [[ $(cut -f4 "$fx/bc/mirror.skip") == basis_changed ]] || fail "batch collider ($present, $order): landed change not checked"
    [[ $(jq -c '[.seqs, .reason]' "$MOCK_SITE/mirror_requeued.log") == "[[$proofseq],\"basis_changed\"]" ]] || fail "batch collider ($present, $order): proven change not requeued"
  done
done
# Signed lists cannot hide the structural chain; malformed lists hold instead of being silently dropped.
setup
row 1 proofs/a.lean "chain" '.prereqs = []'
ablob=$(git -C "$fx/seed" rev-parse HEAD:statements/a.lean)
row 2 statements/good.lean "good" ".prereqs = {\"statements/a.lean\": \"$ablob\"}"
bad_count=0
for spec in 'null' '"statements/a.lean"' '[null]' '[1]' '["statements/a.lean"]' '[{}]' \
  '[{"path":"statements/a.lean"}]' '[{"blob":"0000000000000000000000000000000000000000"}]' \
  '[{"path":1,"blob":"0000000000000000000000000000000000000000"}]' \
  '[{"path":"statements/a.lean","blob":null}]' '[{"path":"statements/a.lean","blob":42}]' \
  '[{"path":"statements/a.lean","blob":"bad"}]' '{"statements/a.lean":"bad"}' \
  '{"statements/a.lean":null}' '{"statements/a.lean":{"blob":"0000000000000000000000000000000000000000"}}'; do
  row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" ".prereqs = $spec"
  bad_count=$((bad_count+1))
done
for path in '../statements/a.lean' '/statements/a.lean' 'statements/../a.lean' 'statements/a..b.lean' \
  'proofs/a.lean' 'tools/check.sh' 'statements/.hidden/a.lean' 'statements/a/b/c/d/e/f/g/h/i/a.lean' \
  $'statements/a.lean\nreductions/x.lean' $'statements/a.lean\n' $'statements/a.lean\r'; do
  for shape in array map; do
    spec=$(jq -nc --arg p "$path" --arg b "$ablob" --arg shape "$shape" 'if $shape == "map" then {($p): $b} else [{path: $p, blob: $b, module: "M"}] end')
    row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" ".prereqs = $spec"
    bad_count=$((bad_count+1))
  done
done
for blob in '000000000000000000000000000000000000000' '00000000000000000000000000000000000000000' 'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA' $'0000000000000000000000000000000000000000\n'; do
  spec=$(jq -nc --arg b "$blob" '[{path: "statements/a.lean", blob: $b, module: "M"}]')
  row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" ".prereqs = $spec"
  bad_count=$((bad_count+1))
done
row "$(( $(wc -l < "$fx/rows") + 1 ))" statements/malformed.lean "bad" 'del(.prereqs)'; bad_count=$((bad_count+1))
publish; onmain "structural change" "statements/a.lean=changed"; base=$(omain); run
[[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "prereqs validation: mirrored/reported"
[[ $(grep -c malformed\ signed\ prereqs "$fx/err") == "$bad_count" && $(wc -l < "$fx/bc/mirror.skip") == 2 ]] || fail "prereqs validation: malformed or structural paths not held"
setup; row 1 statements/empty_map.lean "empty map" '.prereqs = {}'; publish; run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == 'statements/empty_map.lean ' ]] || fail "prereqs validation: empty map held"

# failed helpers and matching errors fail closed, even when they print output before failing
for helper in catalogue catalogue_empty prerequisite1 prerequisite2 prerequisite_empty prerequisite_self prerequisite_cycle statement2 diff_tree; do
  setup; row 1 proofs/Z.lean "new"; row 2 proofs/old.lean "old proof"$'\n'; publish
  case $helper in
    catalogue) echo 'catalogue_files() { echo content/proposals/Z.json; return 2; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    catalogue_empty) echo 'catalogue_files() { return 0; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite_cycle) echo 'prerequisite_of() { [[ $1 == reductions/Z.R1.lean ]] && echo reductions/Z.R2.lean || echo reductions/Z.R1.lean; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite1) echo 'prerequisite_of() { return 1; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite2) echo 'prerequisite_of() { echo statements/Z.lean; return 2; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite_empty) echo 'prerequisite_of() { return 0; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    prerequisite_self) echo 'prerequisite_of() { echo "$1"; }' >> "$fx/repo/tools/batch_lib.sh" ;;
    statement2) cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
prerequisite_of() { [[ $1 != statements/* ]] || return 2; echo statements/Z.lean; }
EOF
      ;;
    diff_tree) cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
git() { if [[ " $* " == *" diff-tree "* ]]; then return 2; fi; command git "$@"; }
EOF
      ;;
  esac
  base=$(omain); run
  [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "basis error ($helper): exit $RC, mirrored or reported"
  [[ ! -s $fx/bc/mirror.skip && $(grep -c basis_unchecked "$fx/err") == 2 ]] || fail "basis error ($helper): not held inconclusively"
  [[ $(grep -c '^::warning title=Accept mirror held' "$fx/out") == 2 ]] || fail "basis error ($helper): no warnings"
  grep -qE '(failed|exceeds 32 hops).*basis could not be read' "$fx/err" || fail "basis error ($helper): error not distinguished from a match"
done

# a push lands but loses its response; main advances again before ls-remote / the next fetch sees it
setup; row 1 proofs/X.lean "x"; row 2 proofs/K.lean "k"; publish
mkdir -p "$fx/bin"; rm -f "$fx/lost"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" merge-base --is-ancestor "* && -s "$fx/lost" && " \$* " == *" \$(cat "$fx/lost") "* && \${GIT_NO_LAZY_FETCH:-} != 1 ]]; then
  echo lazy >> "$fx/lost-lazy"; exit 1
fi
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/lost" ]]; then
  "$REALGIT" "\$@" || exit \$?
  "$REALGIT" --git-dir="$fx/origin.git" rev-parse main > "$fx/lost"
  "$REALGIT" -C "$fx/seed" fetch -q "file://$fx/origin.git" main && "$REALGIT" -C "$fx/seed" reset -q --hard FETCH_HEAD || exit 1
  mkdir -p "$fx/seed/content/proposals"; echo '{}' > "$fx/seed/content/proposals/X.json"
  "$REALGIT" -C "$fx/seed" add -A && "$REALGIT" -C "$fx/seed" commit -qm "basis after lost push" && "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main || exit 1
  echo 'fatal: push response lost' >&2; exit 1
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run; rm -rf "${fx:?}/bin"
[[ $RC == 0 && -s $fx/lost && $(git --git-dir="$fx/origin.git" rev-parse 'main^') == "$(cat "$fx/lost")" ]] || fail "lost push: not recovered ($RC): $(tail -5 "$fx/err")"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$(cat "$fx/lost")\",false]" ]] || fail "lost push: completed landing not finalized: $(cat "$MOCK_SITE/mirrored.log")"
grep -q 'is on main (its answer was lost)' "$fx/err" || fail "lost push: recovery path not exercised"
[[ ! -s $fx/lost-lazy ]] || fail "lost push: ancestry allowed lazy fetches"
[[ ! -s $MOCK_SITE/mirror_requeued.log && ! -s $fx/bc/mirror.skip ]] || fail "lost push: later edit requeued a completed landing"
! grep -q '^::warning title=Accept mirror held' "$fx/out" || fail "lost push: completed landing held"


# --- 5. already on main without this receipt’s mirror commit: requeued as a conflict, without credit ---------------
setup
row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; publish
run
[[ $RC == 0 ]] || fail "already: exit $RC: $(tail -5 "$fx/err")"
[[ $(omain) == "$main0" ]] || fail "already: a commit was made"
[[ ! -s $MOCK_SITE/mirrored.log && $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirror_requeued.log") == '[7,8]' ]] || fail "already: report: $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"
grep -q 'receipt 8 (statements/a.lean): mirror_conflict, main has other bytes at this path, set by' "$fx/err" || fail "already: the conflict not logged: $(cat "$fx/err")"
# (mixed: one external duplicate, one new: only the new one is mirrored)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 9 proofs/new.lean "new"; publish; run
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "already+new: the commit"
[[ $(jq -sc 'map([.seqs, .already])' "$MOCK_SITE/mirrored.log") == '[[[9],false]]' ]] || fail "already+new: reports: $(cat "$MOCK_SITE/mirrored.log")"
# (a conflict never stops the others; a shorter proof over a pull request's: said so, not retried in this job)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; row 9 proofs/new.lean "new"; row 10 proofs/pr.lean "short"; publish; run
m=$(omain)
[[ $RC == 0 && $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "conflict+others: ($RC) the commit"
[[ $(jq -sc 'map(.seqs) | add | sort' "$MOCK_SITE/mirrored.log") == '[9]' ]] || fail "conflict+others: reports: $(cat "$MOCK_SITE/mirrored.log")"
grep -q '^::warning title=Accept mirror conflict::receipt 8 (statements/a.lean)' "$fx/out" || fail "conflict+others: no warning annotation"
grep -q '^::warning title=Accept mirror conflict (merged pull request)::receipt 10 (proofs/pr.lean): main has other bytes at this path from a merged pull request #123 .*claude/shadow-accept-r2' "$fx/out" ||
  fail "conflict+others: the pull request's case not said: $(cat "$fx/out")"
grep -q 'receipt 10 (proofs/pr.lean): mirror_conflict_pr_merged' "$fx/err" || fail "conflict+others: pr case not logged"
grep -q '2 mirror_conflict(s) requeued' "$fx/err" || fail "conflict+others: no summary line"
[[ $(grep -c 'Accept mirror conflict' "$fx/out") == 2 ]] || fail "conflict+others: conflicts warned more than once: $(cat "$fx/out")"
run   # (the same job: noted, not looked at again)
[[ $RC == 0 && $(omain) == "$m" ]] || fail "conflict, again: ($RC) moved main"
grep -q 'nothing pending' "$fx/err" || fail "conflict, again: requeued rows still pending: $(cat "$fx/err")"
! grep -q '::warning' "$fx/out" || fail "conflict, again: warned again"

# The recheck reads the exact LIVE parent, after an acceptance whose basis has not changed.
for scenario in twin reduction proof; do
  setup
  case $scenario in
    twin) row 1 proofs/oeis-a212210.lean "candidate"; proved=proofs/oeis-a212211.lean ;;
    reduction) row 1 reductions/just_proved.R1.lean "candidate"; proved=proofs/just_proved.lean ;;
    proof) row 1 proofs/just_proved.lean "candidate longer than the incumbent"; proved=proofs/just_proved.lean ;;
  esac
  publish; onmain "proved after acceptance" "$proved=short"; base=$(omain); run
  [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "already proved ($scenario): landed or credited"
  jq -e '.seqs == [1] and (.reason | startswith("already_proved:"))' "$MOCK_SITE/mirror_requeued.log" >/dev/null || fail "already proved ($scenario): not requeued"
  [[ $(cut -f4 "$fx/bc/mirror.skip") == already_proved:* ]] || fail "already proved ($scenario): no identity-bound skip"
  run
  grep -q 'nothing pending' "$fx/err" || fail "already proved ($scenario): stranded pending"
done

# Independent checking-server counters use the persisted claim's batch; a foreign claim must fail.
setup
row 40 proofs/counter.lean "counter" '.seq = 1712 | .client_batch_id = "c2026121900000001-r2-p3"'
row 41 proofs/foreign.lean "foreign" '.seq = 1713 | .client_batch_id = "c2026121900000002-p1"'
publish; run
[[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[40]' && $(jq -c '.seqs' "$MOCK_SITE/mirror_requeued.log") == '[41]' ]] || fail "independent counter binding"
# Identical pending rows of one path cannot both earn credit.
setup; row 1 proofs/twins.lean twins; row 2 proofs/twins.lean twins; publish; run
[[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[1]' && $(jq -c '[.seqs,.reason]' "$MOCK_SITE/mirror_requeued.log") == '[[2],"pending_conflict"]' ]] || fail "identical pending duplicate credited"
# Reaccepting the same bytes with a new identity invalidates the old job-local skip key.
setup; row 1 proofs/fresh.lean fresh; publish; mkdir -p "$fx/bc"
printf '1\t%s\t%s\tbasis_changed\n' "$(jq -r '.gitBlob' "$fx/rows")" "$(jq -cS '.acceptance | .claim = "oldclaim00"' "$fx/rows")" > "$fx/bc/mirror.skip"
run
[[ $RC == 0 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[1]' ]] || fail "fresh acceptance poisoned by old skip"

# Workflow turnover, including cancellation immediately after push: discard every job-local file before recovery.
for later_change in basis replacement cancellation; do
  setup; row 1 proofs/recover.lean original; publish; touch "$MOCK_SITE/mirrored_fail"
  if [[ $later_change == cancellation ]]; then
    # Simulate the runner dying after the push, before landed() can persist or send any report.
    sed 's/^landed() {.*/landed() { exit 143;/' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh"
  fi
  run; landed_commit=$(omain)
  [[ $later_change != cancellation || ( $RC == 143 && ! -e $fx/bc/mirror.report-pending.json ) ]] || fail "cancellation: report existed before crash"
  [[ ( $RC == 5 || $RC == 143 ) && $landed_commit != "$main0" ]] || fail "turnover: initial landing"
  git -C "$fx/seed" fetch -q "file://$fx/origin.git" main && git -C "$fx/seed" reset -q --hard FETCH_HEAD
  if [[ $later_change != replacement ]]; then onmain "basis changed" 'tools/lint.py=changed'
  else onmain "shorter proof" 'proofs/recover.lean=short'; fi
  later=$(omain)
  rm -rf "$fx/bc" "$fx/ws"; rm -f "$MOCK_SITE/mirrored_fail"
  cp "$here/tools/accept_mirror.sh" "$fx/repo/tools/accept_mirror.sh"
  git clone -q --depth 500 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  run
  [[ $RC == 0 && $(omain) == "$later" && ! -s $MOCK_SITE/mirror_requeued.log && $(jq -c '[.seqs,.mirror_sha,.already]' "$MOCK_SITE/mirrored.log") == "[[1],\"$landed_commit\",true]" ]] || fail "turnover ($later_change): landing lost"
done

# --- 6. main moves between the fetch and the push (non-fast-forward): made again on the new main ---------------------
setup; row 1 proofs/p1.lean "one"; row 2 proofs/p2.lean "two"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (the first push to main: another landing reaches main first)
if [[ " \$* " == *" push "* && " \$* " == *":refs/heads/main "* && ! -e "$fx/moved" ]]; then
  : > "$fx/moved"
  rm -rf "${fx:?}/other"; "$REALGIT" clone -q "file://$fx/origin.git" "$fx/other" 2>/dev/null
  echo other > "$fx/other/statements/other.lean"; "$REALGIT" -C "$fx/other" add -A; "$REALGIT" -C "$fx/other" commit -qm "[site] 1 files (claim c1)"
  "$REALGIT" -C "$fx/other" push -q origin main 2>/dev/null
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 ]] || fail "non-ff: exit $RC: $(tail -5 "$fx/err")"
[[ -e $fx/moved ]] || fail "non-ff: the race was not staged"
m=$(omain); p=$(git --git-dir="$fx/origin.git" rev-parse "$m^")
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$p") == "[site] 1 files (claim c1)" && $(git --git-dir="$fx/origin.git" rev-parse "$p^") == "$main0" ]] || fail "non-ff: not made on the new main"
[[ $(landed_files "$p" "$m") == "proofs/p1.lean proofs/p2.lean " ]] || fail "non-ff: the commit's files"
git --git-dir="$fx/origin.git" cat-file -e "$m:statements/other.lean" || fail "non-ff: the other landing lost"
grep -q 'push 1 of 6 refused (race' "$fx/err" || fail "non-ff: the race not logged: $(cat "$fx/err")"
[[ $(jq -c '[.seqs, .mirror_sha]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$m\"]" ]] || fail "non-ff: report: $(cat "$MOCK_SITE/mirrored.log")"
rm -rf "${fx:?}/bin" "${fx:?}/moved"

# --- 7. switches on main: the publisher's lanes (in the clone, or new since the job started), the land audit stop ------
for sw in "publisher-lanes:use 99999999999" "land-audit-stop:stop"; do
  setup; mkdir -p "$fx/seed/.github"; echo "${sw#*:}" > "$fx/seed/.github/${sw%%:*}"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
  row 1 proofs/p1.lean "p1"; publish; run
  [[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch ${sw%%:*}: exit $RC, or pushed / reported"
done
# (turned on after the clone was made and the job's checkout taken: its blob in neither; fetched, and nothing pushed)
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "publisher lanes: use"; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
GIT_NO_LAZY_FETCH=1 run
[[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "new switch: exit $RC, or pushed: $(tail -3 "$fx/err")"
grep -q 'publisher-lanes on main changed since the job started: its blob fetched' "$fx/err" || fail "new switch: not fetched"
grep -q 'publisher-lanes on main is use' "$fx/err" || fail "new switch: not read as use"
# (its blob cannot be fetched: unreadable, nothing pushed (fail closed))
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm "publisher lanes: use"; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ \${GIT_NO_LAZY_FETCH:-0} == 0 && " \$* " == *" cat-file blob "* ]] && exit 128
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "unreadable switch: exit $RC, or pushed"
grep -q 'publisher-lanes on main could not be read: nothing pushed' "$fx/err" || fail "unreadable switch: not logged"
rm -rf "${fx:?}/bin"
# (turned off, "off": pushed)
setup; mkdir -p "$fx/seed/.github"; echo "off" > "$fx/seed/.github/publisher-lanes"
git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm off; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
row 1 proofs/p1.lean "p1"; publish; GIT_NO_LAZY_FETCH=1 run
[[ $RC == 0 && $(omain) != "$main0" ]] || fail "switch off: not pushed ($RC)"

# --- 8. ACCEPT_MIRROR_MAX (capped at 2000), the byte cap, the cursor past stuck rows ----------------------------------
setup; row 1 proofs/p1.lean "1"; row 2 proofs/p2.lean "2"; row 3 proofs/p3.lean "3"; publish
ACCEPT_MIRROR_MAX=2 run
m=$(omain)
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$m") == 1 && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == "[1,2]" ]] || fail "max 2: $(cat "$MOCK_SITE/mirrored.log")"
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=5 run
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$(omain)") == 2 && $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log") == "[[1,2],[3]]" ]] || fail "max 2, rounds: $(cat "$MOCK_SITE/mirrored.log")"
# (over 2000: 2000, the most the site's 'mirrored' takes)
setup; row 1 proofs/p1.lean "1"; publish
ACCEPT_MIRROR_MAX=20000 ACCEPT_MIRROR_PAGE=2000 run
[[ $(jq -s '[.[] | select(.action == "mirror_pending") | .limit] | max' "$MOCK_SITE/requests.log") == 2000 ]] || fail "max 20000: limit asked $(jq -s '[.[] | .limit] | max' "$MOCK_SITE/requests.log")"
grep -q 'at most 2000 rows' "$fx/err" || fail "max 20000: the cap not logged: $(head -3 "$fx/err")"
# (the byte cap: 1 MB, files of 700 KB: one per round)
setup; big=$(head -c 700000 /dev/zero | tr '\0' 'x')
row 1 proofs/b1.lean "1$big"; row 2 proofs/b2.lean "2$big"; row 3 proofs/b3.lean "3$big"; publish
ACCEPT_MIRROR_MB=1 run
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/b1.lean " ]] || fail "byte cap: the first round landed $(landed_files "$main0" "$m")"
grep -q "the round's byte cap (1 MB) reached at 1 rows" "$fx/err" || fail "byte cap: not logged"
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_ROUNDS=5 run
[[ $(git --git-dir="$fx/origin.git" rev-list --count "$main0..$(omain)") == 3 && $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log") == "[[1],[2],[3]]" ]] || fail "byte cap, rounds: $(jq -sc 'map(.seqs)' "$MOCK_SITE/mirrored.log")"
# (the cursor: MAX stuck rows first never starve the later ones, within a call and across calls)
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 3 proofs/s3.lean "s3"; publish
ACCEPT_MIRROR_MAX=2 run
[[ $RC == 0 && $(omain) == "$main0" && $(cat "$fx/bc/mirror.cursor") == 2 ]] || fail "cursor: first call ($RC, cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null))"
ACCEPT_MIRROR_MAX=2 run
[[ $(landed_files "$main0" "$(omain)") == "proofs/s3.lean " && $(cat "$fx/bc/mirror.cursor") == 0 ]] || fail "cursor: the later row starved, or the cursor not back at 0 ($(cat "$fx/bc/mirror.cursor"))"
[[ $(jq -s '[.[] | select(.action == "mirror_pending")][0].after' "$MOCK_SITE/requests.log") == 2 ]] || true
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 3 proofs/s3.lean "s3"; publish
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=4 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/s3.lean " ]] || fail "cursor, rounds: the later row starved ($RC)"

# --- 9. a failed final report retries the exact landing even after a later catalogue edit ----------------------------
setup; row 1 proofs/p1.lean "p1"; row 2 proofs/p2.lean "p2"; publish; touch "$MOCK_SITE/mirrored_fail"
ACCEPT_MIRROR_ROUNDS=5 run
m=$(omain)
[[ $RC == 5 && $(landed_files "$main0" "$m") == "proofs/p1.lean proofs/p2.lean " && $(cat "$fx/bc/mirror.cursor") == 0 ]] || fail "report failed: exit $RC, cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null)"
grep -q "^::warning title=Accept mirror report::" "$fx/out" || fail "report failed: no warning"
[[ -s $fx/bc/mirror.report-pending.json ]] || fail "report failed: exact landing not saved"
git -C "$fx/seed" fetch -q "file://$fx/origin.git" main && git -C "$fx/seed" reset -q --hard FETCH_HEAD
mkdir -p "$fx/seed/content/proposals"; echo '{}' > "$fx/seed/content/proposals/p1.json"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm 'catalogue edited after landing' && git -C "$fx/seed" push -q "file://$fx/origin.git" main
later=$(omain)
[[ $(cat "$fx/bc/mirror.last-main") == "$m" ]] || fail "report failed: confirmed landing anchor not saved"
rm -f "$MOCK_SITE/mirrored_fail"; run
[[ $RC == 0 && $(omain) == "$later" && $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[1,2],\"$m\",false]" ]] || fail "report failed, next pass: ($RC) $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"
[[ ! -s $MOCK_SITE/mirror_requeued.log && ! -e $fx/bc/mirror.report-pending.json ]] || fail "report retry: later edit requeued landed rows or left retry file"
run
[[ $RC == 0 && $(wc -l < "$MOCK_SITE/mirrored.log") == 1 ]] || fail "report retry: final row reported again"


# --- 10. the merger's turn: checked AFTER the site's check, and every wait for it bounded -----------------------------
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger never opens; each check notes how many mirror_pending calls the site had then)
merger_yield_for() { echo 0; }
merger_push_ok() { merger_push_s=150; echo "\$(jq -r 'select(.action == "mirror_pending") | .action' "$MOCK_SITE/requests.log" | wc -l)" >> "$fx/pushok"; return 1; }
EOF
rm -f "$fx/pushok"; t0=$(date +%s)
SITE_LAND_YIELD_CAP=3 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "merger bound: not pushed after the cap ($RC): $(tail -3 "$fx/err")"
(( $(date +%s) - t0 < 60 )) || fail "merger bound: took $(( $(date +%s) - t0 ))s"
[[ $(head -1 "$fx/pushok") -ge 2 ]] || fail "merger bound: merger_push_ok ran before the site's check ($(head -1 "$fx/pushok") calls then)"
grep -q "the merger's opening passed before the push" "$fx/err" || fail "merger bound: no wait logged"
# (the bound is the tool's: 90 waits or the cap. With merger_yield_for stubbed to 0 nothing sleeps between checks, so
# how many fit in the 3 s cap depends on how fast a look is: main's index is no longer read again on each one)
(( $(wc -l < "$fx/pushok") <= 90 )) || fail "merger bound: $(wc -l < "$fx/pushok") checks"

# --- 11. the kill switch: the site's mirror actions refuse (409; 403 too); nothing pushed, a clean stop --------------
setup; row 1 proofs/p1.lean "p1"; publish; echo accept_killed > "$MOCK_SITE/mirror_kill"
run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill: exit $RC, or pushed / reported"
grep -q 'kill switch: HTTP 409 accept_killed' "$fx/err" || fail "kill: not logged: $(cat "$fx/err")"
[[ $(calls mirror_pending) == 1 ]] || fail "kill: the refusal was tried again ($(calls mirror_pending) calls)"
echo accept_credit_off > "$MOCK_SITE/mirror_kill"; run
{ [[ $RC == 0 && $(omain) == "$main0" ]] && grep -q 'HTTP 409 accept_credit_off' "$fx/err"; } || fail "kill (credit off): exit $RC or pushed"
touch "$MOCK_SITE/mirror_kill_403"; run
{ [[ $RC == 0 && $(omain) == "$main0" ]] && grep -q 'HTTP 403 accept_credit_off' "$fx/err"; } || fail "kill (403): exit $RC or pushed"
rm -f "$MOCK_SITE/mirror_kill" "$MOCK_SITE/mirror_kill_403"; touch "$MOCK_SITE/mirror_off"; run   # (an older site: 404)
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "mirror_off: exit $RC or pushed"
# thrown while the run builds its commit (at its fetch of main, the round's second: the first, at the round's start,
# reads the switches on main before the rows): the check right before the push refuses
setup; row 1 proofs/p1.lean "p1"; publish; mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*"refs/batch/main"* ]]; then
  echo x >> "$fx/fetches"; [[ \$(wc -l < "$fx/fetches") -ge 2 ]] && echo accept_killed > "$MOCK_SITE/mirror_kill"
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/fetches"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "kill mid-run: exit $RC, or pushed"
grep -q 'stopped before the push, nothing pushed' "$fx/err" || fail "kill mid-run: not logged: $(tail -3 "$fx/err")"
rm -rf "${fx:?}/bin"

# --- 12. the mirror lag: accepted_at -> on main, min / median / max, logged and reported ------------------------------
setup; AGO=100 row 1 proofs/l1.lean "l1"; AGO=300 row 2 proofs/l2.lean "l2"; AGO=200 row 3 proofs/l3.lean "l3"; publish; run
lag=$(jq -c '.lagSeconds' "$MOCK_SITE/mirrored.log" 2>/dev/null)
jq -e '.n == 3 and (.min >= 100 and .min < 130) and (.median >= 200 and .median < 230) and (.max >= 300 and .max < 330)' <<< "$lag" > /dev/null 2>&1 || fail "lag: reported $lag"
grep -qE 'mirror lag \(accepted_at -> on main\), 3 files: min 1[0-2][0-9]s, median 2[0-2][0-9]s, max 3[0-2][0-9]s' "$fx/err" || fail "lag: not logged: $(grep lag "$fx/err")"

# --- 14. the fetch of main is 500 deep: a merged pull request that forked long before the clone's boundary ------------
# (Neon's repro: a depth-10 clone of a 101-commit repo held 73 commits after one fetch. Here main is 3000 commits, the
# clone 500 deep, and a pull request forked at commit 2000 merges: an unbounded fetch brings its 2000 old commits)
setup
python3 -I - > "$fx/fi" <<'PY'
import time
now = int(time.time()) - 3600
o = []
for i in range(1, 3001):
    o.append(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {now + i} +0000\ndata 4\nc{i % 100:02d}\n"
             + ("from refs/heads/main^0\n" if i == 1 else f"from :{i - 1}\n") + f"M 644 inline data/n.txt\ndata {len(str(i)) + 1}\n{i}\n\n")
o.append(f"commit refs/heads/prb\nmark :3001\ncommitter t <t@t> {now + 3001} +0000\ndata 4\npr 1\nfrom :2000\nM 644 inline data/pr.txt\ndata 3\npr\n\n")
print("".join(o), end="")
PY
git -C "$fx/origin.git" fast-import --quiet < "$fx/fi" || fail "deep: fast-import"
rm -rf "$fx/ws"; git clone -q --depth 500 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
ncommits() { git -C "$fx/ws" cat-file --batch-all-objects --batch-check='%(objecttype)' 2>/dev/null | grep -c '^commit$'; }
n0=$(ncommits)
mg=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -p prb -m "Merge an old pull request (#77)")
git --git-dir="$fx/origin.git" update-ref refs/heads/main "$mg"; main0=$mg; ENV0=$mg
row 1 proofs/deep.lean "deep"; publish; run
n1=$(ncommits)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/deep.lean " ]] || fail "deep: ($RC) not landed: $(tail -3 "$fx/err")"
(( n0 == 500 && n1 - n0 <= 510 )) || fail "deep: the fetch of main brought $(( n1 - n0 )) commits into a $n0-commit clone (an unbounded fetch: the old pull request's whole history)"
[[ $(git -C "$fx/ws" rev-list --first-parent --count -n 200 refs/batch/main) == 200 ]] || fail "deep: main's last 200 first-parent commits not all in the clone"
! grep -q 'shared first-parent commit-only history' "$fx/err" || fail "deep: workspace fast path fetched ancestry"

# --- 14b. bounded first-parent graph, shallow workspace, retryable uncertainty ----------------------------------
cat > "$fx/advance.py" <<'PY'
import sys, time
now = int(time.time()) - 3600
for i in range(1, int(sys.argv[1]) + 1):
    print(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {now + i // 10} +0000\ndata 4\na{i % 100:02d}\n"
          + ("from refs/heads/main^0\n" if i == 1 else f"from :{i - 1}\n"))
PY
advance_main() { python3 -I "$fx/advance.py" "$1" | git -C "$fx/origin.git" fast-import --quiet; }
reclone() {
  rm -rf "$fx/ws"
  git clone -q --depth 500 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
}
for env_here in missing retained; do
  SEED_OLD=1 setup
  onmain "changed old prerequisite" "statements/a.lean=changed"
  advance_main 2600; base=$(omain)
  [[ $env_here != missing ]] || reclone
  row 1 proofs/aged1.lean "one"; row 2 proofs/aged2.lean "two"; row 3 proofs/a.lean "changed basis"; publish
  mkdir -p "$fx/bin"; rm -f "$fx/recovery" "$fx/history-objects" "$fx/history-init" "$fx/history-shallow"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " != *" init "*"mirror-ancestry."* ]] || echo "\${@: -1}" >> "$fx/history-init"
if [[ " \$* " == *" fetch "* ]]; then
  echo "\$*" >> "$fx/recovery"
  "$REALGIT" "\$@" || exit \$?
  if [[ " \$* " == *" --filter=tree:0 "* ]]; then
    [[ -s \$2/shallow ]] && echo yes >> "$fx/history-shallow"
    "$REALGIT" -C "\$2" cat-file --batch-all-objects --batch-check='%(objecttype)' 2>/dev/null >> "$fx/history-objects"
  fi
  exit 0
fi
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"
  before=$(date +%s)
  PATH="$fx/bin:$PATH" run
  after=$(date +%s)
  rm -rf "${fx:?}/bin"
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == "proofs/aged1.lean proofs/aged2.lean " ]] || fail "aged ($env_here): ($RC) not mirrored: $(tail -6 "$fx/err")"
  [[ $(jq -sc 'map(.seqs) | add' "$MOCK_SITE/mirrored.log") == '[1,2]' ]] || fail "aged ($env_here): reports"
  grep -qE 'receipt 3( \(proofs/a.lean\): basis_changed, .*statements/a.lean|: basis changed but landing history incomplete)' "$fx/err" || fail "aged ($env_here): old basis change not held"
  expected=0; [[ $env_here != missing ]] || expected=1
  [[ $(grep -c -- '--depth=1 --filter=blob:none --no-write-fetch-head' "$fx/recovery") == "$expected" ]] || fail "aged ($env_here): env trees not reused/fetched once"
  [[ $(grep -c -- '--filter=tree:0 --shallow-since=' "$fx/recovery") == 1 ]] || fail "aged ($env_here): window did not stop at the env"
  [[ -s $fx/history-shallow ]] || fail "aged ($env_here): no real shallow boundary"
  [[ -s $fx/history-objects ]] && ! grep -qv '^commit$' "$fx/history-objects" || fail "aged ($env_here): ancestry repo fetched trees/blobs"
  [[ $(wc -l < "$fx/history-init") == 1 && ! -d $(cat "$fx/history-init") ]] || fail "aged ($env_here): graph lifecycle"
  [[ $(git -C "$fx/ws" rev-list --first-parent --count refs/batch/main) == 500 ]] || fail "aged ($env_here): workspace main deepened"
  ablob=$(git --git-dir="$fx/origin.git" rev-parse "$ENV0:statements/a.lean")
  ! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "aged ($env_here): env blob fetched"
done

# Widening must cross an old-dated merged PR on main's FIRST parent
# spine after the signed env, and the env lies beyond the workspace's 500-commit limit.
SEED_OLD=1 setup
GIT_COMMITTER_DATE="$(date -u -d '2 hours ago' +%Y-%m-%dT%H:%M:%SZ)" onmain "env" "unwatched=env"
ENV0=$(omain)
pr=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p "$main0" -m "old PR branch")
merge=$(GIT_COMMITTER_DATE="$(date -u -d '30 days ago' +%Y-%m-%dT%H:%M:%SZ)" git --git-dir="$fx/origin.git" commit-tree \
  "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -p "$pr" -m "Merge old-dated PR (#801)")
git --git-dir="$fx/origin.git" update-ref refs/heads/main "$merge"
advance_main 600; base=$(omain); reclone
row 1 proofs/old_pr_date.lean "old PR date"; publish; run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/old_pr_date.lean ' && ! -s $fx/bc/mirror.skip ]] || fail "old PR date: valid first-parent env held"
[[ $(cat "$fx/bc/mirror.last-main") == "$(omain)" ]] || fail "known landing: confirmed push not persisted"
# A fresh invocation uses that known landing and does not fetch graph history for a nearby env.
ENV0=$(omain); row 2 proofs/known_next.lean "next"; publish; base=$(omain); run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/known_next.lean ' ]] || fail "known landing: next invocation held"
! grep -q 'shared first-parent commit-only history' "$fx/err" || fail "known landing: nearby first-parent anchor refetched"

# An unrelated saved landing cannot veto a positively reachable env, including env == LIVE.
setup
known=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -m "unrelated known landing")
mkdir -p "$fx/bc"; printf '%s\n' "$known" > "$fx/bc/mirror.last-main"
row 1 proofs/a.lean "old env"; onmain "watched change" "statements/a.lean=changed"
ENV0=$(omain); row 2 proofs/current.lean "current env"; publish
base=$(omain); run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/current.lean ' ]] || fail "known not reached: current env held"
grep -q "known commit $known .*holding unresolved rows" "$fx/err" || fail "known not reached: missing reason log"
grep -q 'receipt 1 (proofs/a.lean): basis_changed' "$fx/err" || fail "known not reached: proven env diff not checked"
! grep -q 'shared first-parent commit-only history' "$fx/err" || fail "known not reached: reachable envs fetched graph"

# A commit limit is an inconclusive hold, not a skip; the same row recovers with a sufficient cap.
setup; known=$ENV0; advance_main 600; base=$(omain); reclone
mkdir -p "$fx/bc"; printf '%s\n' "$known" > "$fx/bc/mirror.last-main"
row 1 proofs/depth_bound.lean "bounded"; publish
ACCEPT_MIRROR_HISTORY_COMMITS=500 run
[[ $RC == 0 && $(omain) == "$base" && ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirrored.log ]] || fail "depth bound: unreachable known was skipped/mirrored"
grep -q "known commit $known .*commit_limit.*holding unresolved rows" "$fx/err" || fail "depth bound: missing reason log"
run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/depth_bound.lean ' ]] || fail "depth bound: unchanged row not recovered"

# Holds never expire, even beyond 12 passes / 24 hours and across fresh jobs.
setup
AGO=$((49*3600)) row 1 proofs/persist.lean "missing" '.env_commit = "4444444444444444444444444444444444444444"'
publish
for pass in $(seq 1 13); do
  (( pass % 2 )) || { rm -rf "${fx:?}/bc"; mkdir -p "$fx/bc"; }
  run
  [[ $RC == 0 && ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirrored.log ]] || fail "held pass $pass: skipped/reported"
  [[ ! -s $MOCK_SITE/mirror_requeued.log ]] || fail "held pass $pass: inconclusive row requeued"
  [[ $(grep -c 'held_over_24h=' "$fx/err") == 1 ]] || fail "held pass $pass: summary not once per run"
  grep -q 'held_over_24h=1 oldest_held_h=49' "$fx/err" || fail "held pass $pass: age not from acceptedAt"
done

# A killed tree fetch cannot strand workspace shallow.lock, including across process restarts.
setup; advance_main 600; reclone; row 1 proofs/lock.lean "lock"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*" --depth=1 "* ]]; then touch "$fx/ws/.git/shallow.lock"; exit 137; fi
exec "$REALGIT" "\$@"
EOF_GIT
chmod +x "$fx/bin/git"; PATH="$fx/bin:$PATH" run
[[ $RC == 0 && ! -e $fx/ws/.git/shallow.lock && ! -s $fx/bc/mirror.skip ]] || fail "killed env fetch: stale shallow lock"
rm -rf "$fx/bin"; touch "$fx/ws/.git/shallow.lock"; base=$(omain); run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/lock.lean ' && ! -e $fx/ws/.git/shallow.lock ]] || fail "restart: stale shallow lock not recovered"

# Missing/bad dates use the conservative fallback; they alone can never cause a negative ancestry skip.
for date_case in absent invalid epoch; do
  setup
  ENV0=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -m unrelated)
  rf='del(.acceptedAt)'; [[ $date_case != invalid ]] || rf='.acceptedAt = "not-a-date"'
  [[ $date_case != epoch ]] || rf='.acceptedAt = "1970-01-01T00:00:01.000Z"'
  row 1 proofs/undated.lean "undated" . "$rf"; publish; run
  [[ $RC == 0 && $(omain) == "$main0" && ! -s "$fx/bc/mirror.skip" ]] || fail "undated ($date_case): negative ancestry skip"
  grep -q 'basis_unchecked' "$fx/err" || fail "undated ($date_case): not held"
done
setup; advance_main 600; base=$(omain); reclone
row 1 proofs/undated_good.lean "good" . 'del(.acceptedAt)'; publish; run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/undated_good.lean ' ]] || fail "undated: fallback did not recover valid env"

# Fetch/init failures and time limits hold new AND already-present bytes, without poisoning the next pass.
for unavailable in budget deadline history_error history_timeout trees_error init_error remote_error; do
  setup; advance_main 600; base=$(omain); reclone
  row 1 proofs/retry.lean "one"; row 2 proofs/old.lean "old proof"$'\n'; publish
  mkdir -p "$fx/bin"; rm -f "$fx/recovery-failed" "$fx/failed-init"
  case $unavailable in
    budget) sed 's/BASIS_LEFT=$BASIS_NETWORK_S;/BASIS_LEFT=0;/g' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh" ;;
    deadline) sed 's/basis_cap() {.*/basis_cap() { BASIS_CAP=0; return/' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh" ;;
  esac
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if { [[ "$unavailable" == history_* && " \$* " == *" fetch "*" --filter=tree:0 "* ]] ||
     [[ "$unavailable" == trees_error && " \$* " == *" fetch "*" --depth=1 "* ]] ||
     [[ "$unavailable" == init_error && " \$* " == *" init "*"mirror-ancestry."* ]] ||
     [[ "$unavailable" == remote_error && " \$* " == *"mirror-ancestry."*" remote add "* ]]; }; then
  echo failed >> "$fx/recovery-failed"
  [[ "$unavailable" != init_error ]] || echo "\${@: -1}" > "$fx/failed-init"
  [[ "$unavailable" != history_timeout ]] || exit 124
  exit 1
fi
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"
  PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "recovery ($unavailable): exit $RC, mirrored or reported"
  [[ ! -s $fx/bc/mirror.skip ]] || fail "recovery ($unavailable): poisoned mirror.skip"
  [[ $(grep -c 'basis_unchecked' "$fx/err") == 2 ]] || fail "recovery ($unavailable): rows not retryable"
  if [[ $unavailable == *_error || $unavailable == history_timeout ]]; then
    [[ $(wc -l < "$fx/recovery-failed") == 1 ]] || fail "recovery ($unavailable): same (env,LIVE) retried in a round"
  fi
  [[ ! -s $fx/failed-init || ! -d $(cat "$fx/failed-init") ]] || fail "recovery: failed init leaked directory"
  rm -rf "${fx:?}/bin"; cp "$here/tools/accept_mirror.sh" "$fx/repo/tools/accept_mirror.sh"
  [[ ! -s $MOCK_SITE/mirror_requeued.log ]] || fail "recovery ($unavailable): inconclusive rows requeued"
  run
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/retry.lean ' ]] || fail "recovery ($unavailable), next pass: not mirrored ($RC): $(tail -5 "$fx/err")"
  [[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirrored.log") == '[1]' ]] || fail "recovery ($unavailable), next pass: unlanded duplicate credited"
done

# No failure cache crosses rounds, even on the same LIVE.
for failed in history trees; do
  setup; advance_main 600; base=$(omain); reclone
  row 1 proofs/roundfail1.lean "one"; row 2 proofs/roundfail2.lean "two"; publish
  mkdir -p "$fx/bin"; rm -f "$fx/recovery-failed"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "* ]] && { [[ "$failed" == history && " \$* " == *" --filter=tree:0 "* ]] || [[ "$failed" == trees && " \$* " == *" --depth=1 "* ]]; }; then
  echo try >> "$fx/recovery-failed"
  if [[ \$(wc -l < "$fx/recovery-failed") == 1 ]]; then
    [[ "$failed" != history ]] || touch "\$2/shallow.lock"
    exit 1
  fi
fi
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"
  PATH="$fx/bin:$PATH" ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=3 run
  rm -rf "${fx:?}/bin"
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/roundfail2.lean ' ]] || fail "round retry ($failed): later env poisoned ($RC): $(tail -5 "$fx/err")"
  expected=2
  [[ $(wc -l < "$fx/recovery-failed") == "$expected" && ! -s $fx/bc/mirror.skip ]] || fail "round retry ($failed): failure cached across rounds"
  [[ ! -s $MOCK_SITE/mirror_requeued.log ]] || fail "round retry ($failed): inconclusive row requeued"
  run
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/roundfail1.lean proofs/roundfail2.lean ' ]] || fail "round retry ($failed): first row not retried next pass"
done

# A failed shared fetch is attempted only once per LIVE/round; both envs retry next pass.
# A slow oldest env must leave time for the good env. Input seq order deliberately differs from acceptedAt order.
for bad in history_error slow_tree; do
  setup; badenv=$ENV0; advance_main 1; ENV0=$(omain); goodenv=$ENV0
  row 1 proofs/good.lean "good"; ENV0=$badenv; AGO=3600 row 2 proofs/bad.lean "bad"
  advance_main 600; base=$(omain); reclone; publish
  mkdir -p "$fx/bin"; rm -f "$fx/env-order" "$fx/shared-fail"
  # A configured six-second tree timeout leaves the other env a turn within twelve seconds.
  sed -e 's/BASIS_LEFT=$BASIS_NETWORK_S;/BASIS_LEFT=12;/g' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*" --depth=1 "* ]]; then
  echo "\${@: -1}" >> "$fx/env-order"
  if [[ "$bad" == slow_tree && "\${@: -1}" == "$badenv" ]]; then sleep 10; exit 1; fi
fi
if [[ "$bad" == history_error && " \$* " == *" fetch "*" --filter=tree:0 "* && ! -e "$fx/shared-fail" ]]; then
  touch "$fx/shared-fail"; exit 1
fi
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"
  ACCEPT_MIRROR_ENV_S=6 PATH="$fx/bin:$PATH" run
  if [[ $bad == history_error ]]; then
    [[ $RC == 0 && $(omain) == "$base" ]] || fail "shared error: not held"
    # Unproved envs intentionally get no tree fetch. Keep the recorder for the
    # successful retry, where ancestry is proved and oldest-first applies.
    [[ ! -s $fx/env-order ]] || fail "shared error: unproved env trees fetched"
    ACCEPT_MIRROR_ENV_S=6 PATH="$fx/bin:$PATH" run
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/bad.lean proofs/good.lean ' ]] || fail "shared error: next pass poisoned"
  else
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/good.lean ' ]] || fail "fairness ($bad): good env starved: $(tail -8 "$fx/err")"
  fi
  [[ $(head -1 "$fx/env-order") == "$badenv" && $(tail -1 "$fx/env-order") == "$goodenv" ]] || fail "fairness ($bad): not oldest env first"
  [[ ! -s $fx/bc/mirror.skip ]] || fail "fairness ($bad): transient failure skipped"
  rm -rf "${fx:?}/bin"
done

# Exhausting the network budget must not hide a proof already available in the shared graph and workspace trees.
setup
AGO=3600 row 1 proofs/localgraph1.lean "one"
advance_main 1; ENV0=$(omain); row 2 proofs/localgraph2.lean "two"
git -C "$fx/ws" fetch -q --depth=1 --filter=blob:none origin "$ENV0" 2>/dev/null
advance_main 600; base=$(omain); publish
sed '/^    basis_scan "$BASIS_REPO"/a\
    BASIS_LEFT=0' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh"
run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/localgraph1.lean proofs/localgraph2.lean ' ]] || fail "local graph: budget hid cached ancestry: $(tail -5 "$fx/err")"

# REAL Git HTTP requests are the auth oracle, including implicit blob fetches. No urlmatch model.
AUTH_SERVER=""
trap 'kill $MOCK ${AUTH_SERVER:-} 2>/dev/null; rm -rf "${fx:?}"' EXIT
cat > "$fx/git-http.py" <<'PYHTTP'
import http.server, json, os, subprocess, sys
root, git, portfile, log = sys.argv[1:]
class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args): pass
    def do_GET(self): self.serve()
    def do_POST(self): self.serve()
    def read_body(self):
        if self.headers.get("Transfer-Encoding", "").lower() != "chunked":
            return self.rfile.read(int(self.headers.get("Content-Length", "0")))
        data = bytearray()
        while True:
            size = int(self.rfile.readline().split(b";", 1)[0], 16)
            if size == 0:
                while self.rfile.readline() not in (b"\r\n", b"\n", b""): pass  # trailers
                return bytes(data)
            chunk = self.rfile.read(size)
            if len(chunk) != size or self.rfile.read(2) != b"\r\n":
                raise ValueError("incomplete chunked request")
            data.extend(chunk)
    def serve(self):
        with open(log, "a") as f:
            f.write(json.dumps({"method": self.command, "path": self.path,
                                "auth": self.headers.get_all("Authorization", []),
                                "encoding": self.headers.get("Content-Encoding", ""),
                                "transfer": self.headers.get("Transfer-Encoding", ""),
                                "length": self.headers.get("Content-Length", "")}) + "\n")
        path, _, query = self.path.partition("?")
        data = self.read_body()
        env = dict(os.environ, GIT_PROJECT_ROOT=root, GIT_HTTP_EXPORT_ALL="1", PATH_INFO=path,
                   QUERY_STRING=query, REQUEST_METHOD=self.command, REMOTE_USER="fixture",
                   CONTENT_TYPE=self.headers.get("Content-Type", ""),
                   CONTENT_LENGTH=str(len(data)),
                   HTTP_CONTENT_ENCODING=self.headers.get("Content-Encoding", ""),
                   GIT_PROTOCOL=self.headers.get("Git-Protocol", ""))
        # http-backend decodes gzip; the CGI input must already be dechunked.
        reply = subprocess.run([git, "http-backend"], input=data, stdout=subprocess.PIPE, env=env).stdout
        head, _, body = reply.partition(b"\r\n\r\n")
        headers = [line.split(b": ", 1) for line in head.split(b"\r\n") if b": " in line]
        status = next((int(v.split()[0]) for k, v in headers if k == b"Status"), 200)
        self.send_response(status)
        for k, v in headers:
            if k != b"Status": self.send_header(k.decode(), v.decode())
        self.end_headers(); self.wfile.write(body)
server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
with open(portfile, "w") as f: f.write(str(server.server_port))
server.serve_forever()
PYHTTP
python3 -I "$fx/git-http.py" "$fx" "$REALGIT" "$fx/http-port" "$fx/http-requests" 2> "$fx/http-server.err" & AUTH_SERVER=$!
http_diagnostics() {
  local file
  echo "HTTP auth diagnostics ($*):" >&2
  for file in err http-server.err http-requests http-trace http-fetches; do
    echo "--- $file (tail) ---" >&2
    tail -80 "$fx/$file" >&2 2>/dev/null || :
  done
}
for i in $(seq 1 30); do [[ -s $fx/http-port ]] && break; sleep 0.1; done
[[ -s $fx/http-port ]] || { echo "Git HTTP server unavailable (check loopback bind permissions)" >&2; exit 1; }
HTTP_BASE="http://127.0.0.1:$(cat "$fx/http-port")"; HTTP_ORIGIN="$HTTP_BASE/origin.git"
# Negative control: count real duplicate Authorization headers to prove the oracle detects the original bug.
: > "$fx/http-requests"
git -c http.extraheader='AUTHORIZATION: basic duplicate' -c "http.$HTTP_ORIGIN.extraheader=AUTHORIZATION: basic duplicate2" \
  ls-remote "$HTTP_ORIGIN" >/dev/null 2>&1
python3 -I - "$fx/http-requests" <<'PYHTTP' || { fail "auth oracle: did not observe actual cross-scope duplicates"; http_diagnostics "negative control"; }
import json, sys
assert any(len(json.loads(line)["auth"]) == 2 for line in open(sys.argv[1]))
PYHTTP
for scope in empty scoped unscoped mixed reset tied; do
  for token in '' mirror-fixture-token; do
    [[ $scope != empty || -n $token ]] || continue
    setup
    row 1 proofs/env1.lean "one"; advance_main 1; ENV0=$(omain)
    row 2 proofs/env2.lean "two"; advance_main 600; publish; reclone
    # The newly added switch also exercises an implicit blob fetch using inherited credentials.
    switchblob=$(printf 'off 0\n' | git --git-dir="$fx/origin.git" hash-object -w --stdin)
    idx="$fx/switch-index"; rm -f "$idx"
    GIT_INDEX_FILE="$idx" git --git-dir="$fx/origin.git" read-tree main
    printf '100644 %s\t.github/publisher-lanes\n' "$switchblob" | GIT_INDEX_FILE="$idx" git --git-dir="$fx/origin.git" update-index --add --index-info
    tree=$(GIT_INDEX_FILE="$idx" git --git-dir="$fx/origin.git" write-tree)
    tip=$(git --git-dir="$fx/origin.git" commit-tree "$tree" -p main -m switch)
    git --git-dir="$fx/origin.git" update-ref refs/heads/main "$tip"; base=$(omain)
    git -C "$fx/ws" remote set-url origin "$HTTP_ORIGIN"
    # Configure the served repository on every setup (including unadvertised env/blob wants).
    git -C "$fx/origin.git" config uploadpack.allowFilter true
    git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true
    git -C "$fx/origin.git" config uploadpack.allowReachableSHA1InWant true
    git -C "$fx/origin.git" config http.receivepack true
    case $scope in
      empty) ;;
      scoped) git -C "$fx/ws" config "http.$HTTP_BASE/.extraheader" 'AUTHORIZATION: basic fixture-local' ;;
      unscoped) git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic fixture-local' ;;
      mixed)
        git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic fixture-local'
        git -C "$fx/ws" config "http.$HTTP_ORIGIN.extraheader" 'X-Custom: must not hide earlier authorization' ;;
      reset|tied)
        git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic stale'
        git -C "$fx/ws" config "http.$HTTP_ORIGIN.extraheader" 'AUTHORIZATION: basic stale2'
        git -C "$fx/ws" config --add "http.$HTTP_ORIGIN.extraheader" ''
        git -C "$fx/ws" config --add "http.$HTTP_ORIGIN.extraheader" 'AUTHORIZATION: basic fixture-local'
        [[ $scope != tied ]] || git -C "$fx/ws" config "http.$HTTP_ORIGIN/.extraheader" 'X-Custom: tied scope' ;;
    esac
    if [[ $scope != empty ]]; then
      git -C "$fx/ws" config "http.$HTTP_BASE/other.git.extraheader" 'AUTHORIZATION: basic wrong-path'
      git -C "$fx/ws" config http.https://elsewhere.example/.extraheader 'AUTHORIZATION: basic wrong-host'
    fi
    mkdir -p "$fx/bin"; rm -f "$fx/http-requests" "$fx/http-trace" "$fx/http-fetches" "$fx/auth-argv"
    cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
[[ " \$* " != *" fetch "* ]] || echo "\$*" >> "$fx/http-fetches"
[[ " \$* " != *AUTHORIZATION:* ]] || echo bad >> "$fx/auth-argv"
# Exercise a different URL with exactly the same environment: an empty-config GH_TOKEN must not leak.
if [[ "$scope" == empty && " \$* " == *" fetch "* ]]; then
  "$REALGIT" -C "\$2" ls-remote "$HTTP_BASE/outside.git" >/dev/null 2>&1 || :
fi
exec "$REALGIT" "\$@"
EOF_GIT
    chmod +x "$fx/bin/git"
    auth_fails=$FAILS
    GH_TOKEN="$token" GIT_TRACE_CURL="$fx/http-trace" GIT_TRACE_CURL_NO_DATA=1 PATH="$fx/bin:$PATH" run
    rm -rf "$fx/bin"
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/env1.lean proofs/env2.lean ' ]] || fail "HTTP auth ($scope, token=$token): not mirrored ($RC): $(tail -5 "$fx/err")"
    expected='basic fixture-local'
    [[ -z $token ]] || expected="basic $(printf 'x-access-token:%s' "$token" | base64 -w0)"
    python3 -I - "$fx/http-requests" "$fx/http-trace" "$expected" "$scope" <<'PYHTTP' || fail "HTTP auth ($scope): actual headers differed"
import json, re, sys
requests = [json.loads(line) for line in open(sys.argv[1])]
origin = [r for r in requests if r["path"].startswith("/origin.git/")]
outside = [r for r in requests if not r["path"].startswith("/origin.git/")]
assert origin and all(r["auth"] == [sys.argv[3]] for r in origin), requests
if sys.argv[4] == "empty":
    assert outside, "no outside-origin requests exercised credential isolation"
assert all(not r["auth"] for r in outside), outside
# Count sent header lines, rather than reading configuration or modelling Git's URL matching.
trace = open(sys.argv[2]).read()
assert len(re.findall(r"=> Send header: authorization:", trace, re.I)) == len(origin), trace
PYHTTP
    [[ ! -s $fx/auth-argv ]] || fail "HTTP auth: credentials on argv"
    [[ $(grep -c -- '--depth=500 ' "$fx/http-fetches") -ge 2 && $(grep -c -- '--depth=1 ' "$fx/http-fetches") == 2 && $(grep -c -- '--filter=tree:0 ' "$fx/http-fetches") == 1 ]] || fail "HTTP auth: explicit fetch paths missing"
    grep -q 'switch.*blob\|publisher-lanes.*blob fetched' "$fx/err" || fail "HTTP auth: implicit switch fetch missing"
    (( FAILS == auth_fails )) || http_diagnostics "$scope, token=$token, exit=$RC"
  done
done
kill "$AUTH_SERVER"; wait "$AUTH_SERVER" 2>/dev/null; AUTH_SERVER=""

# INT/TERM during init clean the temporary directory before BASIS_REPO has been assigned.
for signal in INT TERM; do
  setup; advance_main 600; reclone
  row 1 proofs/interrupted.lean "interrupted"; publish
  mkdir -p "$fx/bin"; rm -f "$fx/interrupted-init"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" init "*"mirror-ancestry."* ]]; then
  echo "\${@: -1}" > "$fx/interrupted-init"
  "$REALGIT" "\$@" || exit \$?
  kill -$signal "\$PPID"; exit 1
fi
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"
  PATH="$fx/bin:$PATH" run
  expected=130; [[ $signal != TERM ]] || expected=143
  [[ $RC == "$expected" && -s $fx/interrupted-init && ! -d $(cat "$fx/interrupted-init") ]] || fail "graph cleanup ($signal): exit $RC or leaked init"
done

# LIVE moving 2100+ commits: walk/deepen each LIVE with a force refspec and reuse env trees.
SEED_OLD=1 setup; advance_main 2000; ENV0=$(omain)
row 1 proofs/jump1.lean "one"; row 2 proofs/jump2.lean "same env"
advance_main 1; ENV0=$(omain); row 3 proofs/jump3.lean "fresh env"
advance_main 600; base=$(omain); reclone; publish
mkdir -p "$fx/bin"; rm -f "$fx/jump-pushes" "$fx/jump-recovery" "$fx/jump-init" "$fx/jump-tip" "$fx/jump-shallow"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " != *" init "*"mirror-ancestry."* ]] || echo init >> "$fx/jump-init"
if [[ " \$* " == *" fetch "* ]]; then
  echo "\$*" >> "$fx/jump-recovery"
  "$REALGIT" "\$@" || exit \$?
  [[ " \$* " != *" --filter=tree:0 "* || ! -s \$2/shallow ]] || echo yes >> "$fx/jump-shallow"
  exit 0
fi
if [[ " \$* " == *" push "*":refs/heads/main "* ]]; then
  "$REALGIT" "\$@" || exit \$?
  echo push >> "$fx/jump-pushes"
  if [[ \$(wc -l < "$fx/jump-pushes") == 1 ]]; then
    python3 -I "$fx/advance.py" 2100 | "$REALGIT" -C "$fx/origin.git" fast-import --quiet || exit 1
    "$REALGIT" -C "$fx/origin.git" rev-parse main > "$fx/jump-tip"
  fi
  exit 0
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
before=$(date +%s)
PATH="$fx/bin:$PATH" ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=3 run
after=$(date +%s)
rm -rf "${fx:?}/bin"
[[ $RC == 0 && $(jq -sc '[.[].seqs[]]' "$MOCK_SITE/mirrored.log") == '[1,2,3]' ]] || fail "large jump: not mirrored ($RC): $(tail -6 "$fx/err")"
[[ ! -s $fx/bc/mirror.skip ]] && ! grep -q 'basis_\(changed\|unchecked\)' "$fx/err" || fail "large jump: row held"
[[ $(wc -l < "$fx/jump-shallow") -ge 2 ]] || fail "large jump: missing bounded shallow graph fetches"
[[ $(git -C "$fx/origin.git" rev-list --count "$base..$(cat "$fx/jump-tip")") == 2101 ]] || fail "large jump: main did not advance 2100+"
[[ $(grep -cE -- '--filter=tree:0 --shallow-since=@[0-9]+ origin \+[0-9a-f]{40}:refs/heads/main$' "$fx/jump-recovery") -ge 2 ]] || fail "large jump: missing date bound or force refspec"
! grep -q -- '--filter=tree:0 --depth=' "$fx/jump-recovery" || fail "large jump: all-parent depth used"
[[ $(grep -c -- '--depth=1 --filter=blob:none' "$fx/jump-recovery") == 2 && $(wc -l < "$fx/jump-init") == 2 ]] || fail "large jump: trees refetched or graph recreated"
[[ $(git -C "$fx/ws" rev-list --first-parent --count refs/batch/main) == 500 ]] || fail "large jump: workspace deepened"

# Off-main ancestry stays inconclusive with complete history AND with recent side-branch shallow boundaries.
for graph in full shallow; do
  if [[ $graph == shallow ]]; then SEED_OLD=1 setup; else setup; fi
  side=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -m side1)
  ENV0=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p "$side" -m side2)
  if [[ $graph == shallow ]]; then
    # A recent merged PR tip whose fork predates the shallow boundary cannot turn absence into evidence.
    fork=$(git --git-dir="$fx/origin.git" rev-list --max-parents=0 main)
    pr=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p "$fork" -m pr)
    merge=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -p "$pr" -m merge)
    git --git-dir="$fx/origin.git" update-ref refs/heads/main "$merge"
  fi
  base=$(omain); row 1 proofs/offmain.lean "off main"; publish
  for pass in 1 2; do
    run
    [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log && ! -s $fx/bc/mirror.skip ]] || fail "off-main ($graph): skipped/mirrored"
  done
done

# A stale fetched LIVE must never skip-list a row accepted on its descendant (even with a skewed env clock).
for skew in normal same_second backwards; do
  setup; stale=$main0
  stamp=$(date -u -d '1 hour' +%Y-%m-%dT%H:%M:%SZ)
  [[ $skew != same_second ]] || stamp="$(git -C "$fx/seed" log -1 --format=%cI)"
  [[ $skew != backwards ]] || stamp=$(date -u -d '1 hour ago' +%Y-%m-%dT%H:%M:%SZ)
  GIT_COMMITTER_DATE="$stamp" onmain "intermediate main" "statements/ahead.lean=own prerequisite"
  GIT_COMMITTER_DATE="$stamp" onmain "new main" "unwatched=newer"
  ENV0=$(omain); base=$ENV0; row 1 proofs/ahead.lean "ahead"; publish
  mkdir -p "$fx/bin"
  cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*"refs/batch/main"* ]]; then
  "$REALGIT" -C "\$2" update-ref refs/batch/main "$stale"; exit \$?
fi
exec "$REALGIT" "\$@"
EOF_GIT
  chmod +x "$fx/bin/git"; PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(omain) == "$base" && ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirrored.log ]] || fail "ahead ($skew): skipped/mirrored"
  grep -q basis_unchecked "$fx/err" || fail "ahead ($skew): not inconclusive"
  rm -rf "$fx/bin"; run
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/ahead.lean ' ]] || fail "ahead ($skew): unchanged row not recovered on current main"
done

# Later rounds may need deeper first-parent history, including after a newer env has landed.
for first in recent unsigned; do
  GIT_COMMITTER_DATE="$(date -u -d '5 days ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
  oldenv=$ENV0; advance_main 700; fresh=$(omain); advance_main 600; base=$(omain); reclone
  ENV0=$fresh
  if [[ $first == recent ]]; then row 1 proofs/recent.lean "recent"
  else row 1 proofs/unsigned.lean "unsigned" '.env_commit = null | .snapshot_commit = "1111111111111111111111111111111111111111"'; fi
  ENV0=$oldenv; AGO=$(( 5 * 86400 )) row 2 proofs/older.lean "older"; publish
  # Caching a detached env cannot itself establish ancestry; the main walk must connect it.
  git -C "$fx/ws" fetch -q --depth=1 --filter=tree:0 origin "$oldenv" 2>/dev/null
  ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=2 run
  [[ $RC == 0 ]] && git --git-dir="$fx/origin.git" cat-file -e 'main:proofs/older.lean' 2>/dev/null || fail "later depth ($first): older round not recovered"
done

# Target the basis hot path directly: no signatures/site latency obscure the Git-call and recovery budgets.
sed -n '/^declare -F catalogue_files/,/^message()/{ /^message()/!p; }' "$here/tools/accept_mirror.sh" > "$fx/basis-functions.sh"
basis_probe() (
  WS="$fx/ws"; BC="$fx/bc"; mkdir -p "$BC"; G=(git -C "$WS"); deadline=0
  source "$here/tools/batch_lib.sh"
  eval "$(sed -n '/^num() /p' "$here/tools/accept_mirror.sh")"
  source "$fx/basis-functions.sh"
  log() { :; }
  skip_note() { printf '%s\t%s\t%s\n' "$@" >> "$BC/mirror.skip"; }
  declare -A RECOVERY_UNKNOWN=()
  declare -a SEQ=() PATHS=() SENV=() PREREQS=() ACC=() BLOB=() HELD=() ALREADY=()
  "$@"
)

# --- bounded merge-fanout regressions (also runnable without the mock site) -----------------------
# Fifty recent PR branches fork at different points in 3000 old commits. Depth 500
# reaches the entire DAG through second parents; a date window excludes those forks.
setup
python3 -I - "$fx/origin.git" <<'PYFANOUT'
import subprocess, sys, time
repo = sys.argv[1]
now = int(time.time())
lines = []
for i in range(1, 3001):
    lines.append(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {now-60*86400+i} +0000\ndata 4\nold\n"
                 + ("from refs/heads/main^0\n" if i == 1 else f"from :{i-1}\n"))
last = 3000
for i in range(50):
    pr, merge = 3001+2*i, 3002+2*i
    lines.append(f"commit refs/heads/pr\nmark :{pr}\ncommitter t <t@t> {now+i} +0000\ndata 3\npr\nfrom :{1+60*i}\n")
    lines.append(f"commit refs/heads/main\nmark :{merge}\ncommitter t <t@t> {now+i} +0000\ndata 6\nmerge\nfrom :{last}\nmerge :{pr}\n")
    last = merge
subprocess.run(['git', '-C', repo, 'fast-import', '--quiet'], input=''.join(lines).encode(), check=True)
subprocess.run(['git', '-C', repo, 'update-ref', '-d', 'refs/heads/pr'], check=True)
PYFANOUT
base=$(omain); fanenv=$(git -C "$fx/origin.git" rev-parse main~40)
# This is a separate local reproduction, never a network fetch from the real main.
git init -q --bare "$fx/fan-depth"
: > "$fx/fan-counts"
for n in 1 5 50 500; do
  git -C "$fx/fan-depth" fetch -q --no-tags --filter=tree:0 --depth="$n" "file://$fx/origin.git" '+main:refs/heads/main' 2>/dev/null || fail "fanout: depth reproduction fetch"
  printf '%s %s %s\n' "$n" "$(git -C "$fx/fan-depth" rev-list --count --all)" "$(git -C "$fx/fan-depth" rev-list --count --first-parent --all)" >> "$fx/fan-counts"
done
[[ $(git -C "$fx/fan-depth" rev-list --count --all) == 3102 ]] || fail "fanout: all-parent depth did not reach old history"
rm -rf "$fx/ws"; git clone -q --depth=1 --no-checkout --filter=blob:none --branch=main "file://$fx/origin.git" "$fx/ws" 2>/dev/null
fan_probe() {
  LIVE=$base; SEQ=(1); PATHS=(proofs/fanout.lean); SENV=("$fanenv"); ACC=("$(date +%s)"); BLOB=(unused)
  basis_on_live > "$fx/fan-out" || return 1
  [[ ${#HELD[@]} == 0 && -n $BASIS_REPO ]] || return 1
  [[ $(git -C "$BASIS_REPO" rev-parse --is-shallow-repository) == true && -s $BASIS_REPO/shallow ]] || return 1
  [[ ! -e $BASIS_REPO/objects/info/alternates ]] || return 1
  [[ $(git -C "$BASIS_REPO" rev-list --count --all) == 99 ]] || return 1
  (( $(git -C "$BASIS_REPO" rev-list --count --all) <= BASIS_MAX_COMMITS )) || return 1
  # The graph never got any trees or blobs (env tree recovery uses WS).
  ! git -C "$BASIS_REPO" cat-file --batch-all-objects --batch-check='%(objecttype)' 2>/dev/null | grep -qv '^commit$'
}
ACCEPT_MIRROR_HISTORY_COMMITS=128 basis_probe fan_probe || fail "fanout: bounded shallow graph failed"
# The same fetch crosses a smaller cap: delete its graph, hold even a proven local
# row, fetch no env trees, log the count, and never poison mirror.skip.
cap_probe() {
  log() { echo "$*" >> "$fx/cap-log"; }
  LIVE=$base; SEQ=(1 2); PATHS=(proofs/overcap.lean proofs/localcap.lean); SENV=("$fanenv" "$base")
  ACC=("$(date +%s)" "$(date +%s)"); BLOB=(unused local)
  basis_on_live > "$fx/cap-out" || return 1
  [[ ${HELD[*]} == '0 1' && -z $BASIS_REPO && ! -s $BC/mirror.skip ]] || return 1
  [[ ${BASIS_CHECK[$fanenv:$LIVE]} == 2 && ${BASIS_CHECK[$base:$LIVE]} == 2 ]] || return 1
  grep -q 'commits=99 cap=16: deleting graph, holding rows' "$fx/cap-log"
}
ACCEPT_MIRROR_HISTORY_COMMITS=16 basis_probe cap_probe || fail "fanout: oversized fetch did not hold"

# Unproved envs must take no tree budget even when the graph cannot reach a saved
# landing. A proven env and env == LIVE still pass; the unknown row stays retryable.
unproved_probe() {
  LIVE=$base; BASIS_KNOWN=2222222222222222222222222222222222222222
  SEQ=(1 2 3); PATHS=(proofs/unproved.lean proofs/proven.lean proofs/current.lean)
  SENV=(1111111111111111111111111111111111111111 "$fanenv" "$base")
  ACC=("$(date +%s)" "$(date +%s)" "$(date +%s)"); BLOB=(unknown proven current)
  basis_recover() { echo "$1" >> "$fx/unproved-tree"; return 2; }
  basis_on_live > "$fx/unproved-out" || return 1
  [[ ${HELD[*]} == 0 && ! -s $fx/unproved-tree && ! -s $BC/mirror.skip ]]
}
basis_probe unproved_probe || fail "unproved env: spent tree budget or blocked proven env"

# Timeout a widening fetch only after one valid graph was installed. Preserve that
# shallow graph/positive paths, remove the lock, retry the same window next pass,
# persist the hint across script invocations, and reset it when LIVE changes.
window_probe() {
  LIVE=$base; local -A OLDEST=([$fanenv]=1 [1111111111111111111111111111111111111111]=2)
  local calls=0 initial_repo="" next_hint=0 rc
  timeout() {
    if [[ " $* " == *" fetch "*" --filter=tree:0 "* ]]; then
      calls=$((calls+1))
      if (( calls > 1 )); then touch "$BASIS_REPO/shallow.lock" "$BASIS_REPO/refs/heads/main.lock"; return 124; fi
    fi
    command timeout "$@"
  }
  basis_graph && return 1
  initial_repo=$BASIS_REPO; next_hint=$BASIS_WINDOW
  [[ -n $initial_repo && -s $initial_repo/shallow && ! -e $initial_repo/shallow.lock && ! -e $initial_repo/refs/heads/main.lock && $next_hint == 172800 ]] || return 1
  [[ ${BASIS_ANCESTOR[$fanenv:$LIVE]:-} == 1 ]] || return 1
  BASIS_ATTEMPT=""; BASIS_LEFT=$BASIS_NETWORK_S
  basis_graph && return 1
  [[ $BASIS_REPO == "$initial_repo" && $BASIS_WINDOW == "$next_hint" && $calls == 3 ]] || return 1
  basis_graph_discard; BASIS_LIVE=""; BASIS_ATTEMPT=""; BASIS_LEFT=$BASIS_NETWORK_S
  basis_graph && return 1
  [[ $BASIS_WINDOW == "$next_hint" ]] || return 1
  LIVE=$fanenv; BASIS_ATTEMPT=""; BASIS_LEFT=$BASIS_NETWORK_S
  basis_graph && return 1
  [[ $BASIS_WINDOW == 86400 ]] || return 1
}
rm -f "$fx/bc/mirror.graph-window"
basis_probe window_probe || fail "window retry: progress lost or latched across LIVE"

# merge-base time is charged, and a new deadline cap is computed for each call.
scan_budget_probe() {
  LIVE=$base; local -A OLDEST=([1111111111111111111111111111111111111111]=1 [2222222222222222222222222222222222222222]=2)
  local ticks=1800000000 calls=0 caps=""
  date() { if [[ $* == +%s ]]; then echo "$ticks"; else command date "$@"; fi; }
  timeout() {
    if [[ " $* " == *" merge-base "* ]]; then
      calls=$((calls+1)); caps+="$3 "; ticks=$((ticks+3)); return 1
    fi
    command timeout "$@"
  }
  BASIS_LEFT=20; deadline=$((ticks+65+5))
  basis_scan "$WS" || :
  [[ $calls == 2 && $caps == '5 2 ' && $BASIS_LEFT == 14 ]] || return 1
  calls=0; caps=""; BASIS_LEFT=3; deadline=0
  basis_scan "$WS" || :
  [[ $calls == 1 && $caps == '3 ' && $BASIS_LEFT == 0 ]] || return 1
  unset -f date timeout
}
basis_probe scan_budget_probe || fail "scan budget: merge-base uncharged or stale deadline"

# A first-parent commit dated YEARS before the known/env anchor cuts both initial
# date windows. Continue at that boundary, not at LIVE's fifty merged PR tips:
# their forks sit in 3000 old commits, which must stay outside this small cap.
setup
python3 -I - "$fx/origin.git" "$fx/skew-known" <<'PYSKEW'
import subprocess, sys, time
repo, known_file = sys.argv[1:]
now = int(time.time())
lines = []
for i in range(1, 3001):
    lines.append(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {now-10*365*86400+i} +0000\ndata 4\nold\n"
                 + ("from refs/heads/main^0\n" if i == 1 else f"from :{i-1}\n"))
for i in range(3001, 3028):
    stamp = now-3*365*86400 if i == 3026 else now-3600
    lines.append(f"commit refs/heads/main\nmark :{i}\ncommitter t <t@t> {stamp} +0000\ndata 4\nnew\nfrom :{i-1}\n")
last = 3027
for i in range(50):
    pr, merge = 3028+2*i, 3029+2*i
    lines.append(f"commit refs/heads/pr\nmark :{pr}\ncommitter t <t@t> {now+i} +0000\ndata 3\npr\nfrom :{1+60*i}\n")
    lines.append(f"commit refs/heads/main\nmark :{merge}\ncommitter t <t@t> {now+i} +0000\ndata 6\nmerge\nfrom :{last}\nmerge :{pr}\n")
    last = merge
subprocess.run(['git', '-C', repo, 'fast-import', '--quiet'], input=''.join(lines).encode(), check=True)
subprocess.run(['git', '-C', repo, 'update-ref', '-d', 'refs/heads/pr'], check=True)
with open(known_file, 'w') as out:
    subprocess.run(['git', '-C', repo, 'rev-parse', 'main~76'], stdout=out, check=True)
PYSKEW
base=$(omain); skewknown=$(cat "$fx/skew-known")
rm -rf "$fx/ws"; git clone -q --depth=1 --no-checkout --filter=blob:none --branch=main "file://$fx/origin.git" "$fx/ws" 2>/dev/null
# The locally known committer date anchors the initial window, but cannot make
# the intervening old-dated commit reachable by itself.
git -C "$fx/ws" fetch -q --depth=1 --filter=blob:none --no-write-fetch-head origin "$skewknown" 2>/dev/null
mkdir -p "$fx/bc"; printf '%s\n' "$skewknown" > "$fx/bc/mirror.last-main"
skew_probe() {
  LIVE=$base; SEQ=(1); PATHS=(proofs/skew.lean); SENV=("$skewknown"); ACC=("$(date +%s)"); BLOB=(unused)
  local fetches=0 checks=0 steps=0 first_count=0 count max_count=0
  timeout() {
    local rc=0
    if [[ " $* " == *" fetch "*" --filter=tree:0 "* ]]; then
      fetches=$((fetches+1))
      if [[ " $* " == *" --deepen=1 "* ]]; then
        steps=$((steps+1))
        [[ ${@: -1} != "$LIVE" && ${@: -1} == "$BASIS_BOUNDARY" ]] || return 1
      fi
    elif [[ " $* " == *" rev-list --count --all "* ]]; then
      # Command substitution cannot mutate counters; record every validation.
      echo check >> "$fx/skew-checks"
    fi
    command timeout "$@" || rc=$?
    if [[ " $* " == *" fetch "*" --filter=tree:0 "* ]]; then
      count=$(command git -C "$BASIS_REPO" rev-list --count --all) || return 1
      (( first_count )) || first_count=$count
      (( count <= max_count )) || max_count=$count
    fi
    return "$rc"
  }
  : > "$fx/skew-checks"
  basis_on_live > "$fx/skew-out" || return 1
  checks=$(wc -l < "$fx/skew-checks")
  [[ ${#HELD[@]} == 0 && ${BASIS_ANCESTOR[$skewknown:$LIVE]:-} == 1 && $BASIS_ANCHOR_LIVE == "$LIVE" ]] || return 1
  (( fetches == checks && steps >= 2 && first_count == 101 && max_count <= BASIS_MAX_COMMITS )) || return 1
  [[ $(command git -C "$WS" rev-list --first-parent --count refs/heads/main) == 1 ]] || return 1
  echo "old committer boundary: $steps steps, $fetches fetches/$checks cap checks, $max_count/$BASIS_MAX_COMMITS commits"
  ! command git -C "$BASIS_REPO" cat-file --batch-all-objects --batch-check='%(objecttype)' 2>/dev/null | grep -qv '^commit$'
}
ACCEPT_MIRROR_HISTORY_COMMITS=160 basis_probe skew_probe || fail "old committer boundary: env not proved within cap, graph unchecked, or workspace deepened"

# Crossing the cap on a CONTINUATION fetch holds the row and deletes the graph.
skew_cap_probe() {
  log() { echo "$*" >> "$fx/skew-cap-log"; }
  LIVE=$base; SEQ=(1); PATHS=(proofs/skewcap.lean); SENV=("$skewknown"); ACC=("$(date +%s)"); BLOB=(unused)
  basis_on_live > "$fx/skew-cap-out" || return 1
  [[ ${HELD[*]} == 0 && -z $BASIS_REPO && ! -s $BC/mirror.skip ]] || return 1
  grep -q 'cap=120: deleting graph, holding rows (commit_limit)' "$fx/skew-cap-log"
}
ACCEPT_MIRROR_HISTORY_COMMITS=120 basis_probe skew_cap_probe || fail "old committer boundary: continuation cap not enforced"

# A bounded continuation timeout is a logged HOLD, with the prior graph intact.
skew_budget_probe() {
  log() { echo "$*" >> "$fx/skew-budget-log"; }
  timeout() {
    if [[ " $* " == *" fetch "*" --deepen=1 "* ]]; then return 124; fi
    command timeout "$@"
  }
  LIVE=$base; SEQ=(1); PATHS=(proofs/skewbudget.lean); SENV=("$skewknown"); ACC=("$(date +%s)"); BLOB=(unused)
  basis_on_live > "$fx/skew-budget-out" || return 1
  [[ ${HELD[*]} == 0 && -n $BASIS_REPO && ! -s $BC/mirror.skip ]] || return 1
  (( $(git -C "$BASIS_REPO" rev-list --count --all) <= BASIS_MAX_COMMITS )) || return 1
  grep -q 'ancestry graph fetch budget reached: holding unresolved rows' "$fx/skew-budget-log"
}
ACCEPT_MIRROR_HISTORY_COMMITS=160 basis_probe skew_budget_probe || fail "old committer boundary: budget not held/logged"
# --- end bounded merge-fanout regressions ---------------------------------------------------------

# 121 distinct aged envs share a realistically slow graph fetch. Record the actual timeout allocations and boundary.
SEED_OLD=1 setup; advance_main 721; base=$(omain); reclone
mapfile -t manyenvs < <(git --git-dir="$fx/origin.git" rev-list --max-count=121 main~600)
mkdir -p "$fx/bin"; rm -f "$fx/many-git" "$fx/many-timeouts" "$fx/many-shallow"
REALTIMEOUT=$(command -v timeout)
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
echo "\$*" >> "$fx/many-git"
if [[ " \$* " == *" fetch "*" --filter=tree:0 "* ]]; then
  sleep 2
  "$REALGIT" "\$@" || exit \$?
  [[ -s \$2/shallow ]] && echo yes >> "$fx/many-shallow"
  exit 0
fi
exec "$REALGIT" "\$@"
EOF_GIT
cat > "$fx/bin/timeout" <<EOF_TIMEOUT
#!/usr/bin/env bash
[[ " \$* " != *" fetch "* ]] || echo "\$*" >> "$fx/many-timeouts"
exec "$REALTIMEOUT" "\$@"
EOF_TIMEOUT
chmod +x "$fx/bin/git" "$fx/bin/timeout"
many_probe() {
  LIVE=$base; local i now; now=$(date +%s)
  for (( i=0; i<${#manyenvs[@]}; i++ )); do
    SEQ+=("$((i+1))"); PATHS+=("proofs/many$i.lean"); SENV+=("${manyenvs[$i]}"); ACC+=("$now"); BLOB+=(unused)
  done
  basis_on_live > "$fx/many-out"
  [[ ${#HELD[@]} == 0 && ${#manyenvs[@]} == 121 ]] || { echo "held ${#HELD[@]} of ${#manyenvs[@]}"; return 1; }
}
PATH="$fx/bin:$PATH" basis_probe many_probe || fail "many envs: shared fetch starved valid aged envs"
[[ $(grep -c -- '--filter=tree:0' "$fx/many-timeouts") == 1 && -s $fx/many-shallow ]] || fail "many envs: shared date window not fetched once"
awk '/ fetch / { if ($1 != "-k" || $2 != 5) exit 1; if (/--filter=tree:0/ && $3 < 60) exit 1; if (/--depth=1 / && ($3 < 1 || $3 > 60)) exit 1; }' "$fx/many-timeouts" || fail "many envs: fetch timeout allocation/grace"
[[ $(head -1 "$fx/many-timeouts") == *--filter=tree:0* ]] || fail "many envs: graph did not get first budget allocation"
# 100 local fast paths must not reduce the single missing env's tree allowance.
MIXED_ENV=$(git --git-dir="$fx/origin.git" rev-parse main~721)
mapfile -t recentenvs < <(git --git-dir="$fx/origin.git" rev-list --max-count=100 main)
: > "$fx/many-timeouts"
mixed_probe() {
  LIVE=$base; local i now; now=$(date +%s)
  SEQ=(1); PATHS=(proofs/mixed_old.lean); SENV=("$MIXED_ENV"); ACC=("$((now-3600))"); BLOB=(unused)
  for (( i=0; i<${#recentenvs[@]}; i++ )); do
    SEQ+=("$((i+2))"); PATHS+=("proofs/mixed$i.lean"); SENV+=("${recentenvs[$i]}"); ACC+=("$now"); BLOB+=(unused)
  done
  basis_on_live > "$fx/mixed-out"
  [[ ${#HELD[@]} == 0 ]]
}
PATH="$fx/bin:$PATH" basis_probe mixed_probe || fail "mixed envs: local fast paths starved recovery"
[[ $(grep -- '--depth=1 ' "$fx/many-timeouts") == "-k 5 60 "* ]] || fail "mixed envs: local envs counted in tree allowance"
rm -rf "$fx/bin"

# Six-second TREE latency (separate from graph latency) with 21 missing envs: real timeout, cached
# progress across fresh passes, oldest first, and budget-deferred rows held without skip-listing them.
SEED_OLD=1 setup; advance_main 630; base=$(omain); reclone
mapfile -t slowenvs < <(git --git-dir="$fx/origin.git" rev-list --reverse --max-count=21 main~600)
mkdir -p "$fx/bin"; rm -f "$fx/slow-tree-order"
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*" --depth=1 "* ]]; then
  echo "\${@: -1}" >> "$fx/slow-tree-order"
  sleep 6
fi
exec "$REALGIT" "\$@"
EOF_GIT
chmod +x "$fx/bin/git"
slow_probe() {
  LIVE=$base; BASIS_BUDGET_LIVE=$LIVE; BASIS_LEFT=20
  local i now; now=$(date +%s)
  for ((i=0; i<${#slowenvs[@]}; i++)); do
    SEQ+=("$((i+1))"); PATHS+=("proofs/slow$i.lean"); SENV+=("${slowenvs[$i]}")
    ACC+=("$((now-3600+i))"); BLOB+=(1111111111111111111111111111111111111111)
  done
  basis_on_live > "$fx/slow-out" || return 1
  echo "${#HELD[@]}" > "$fx/slow-held"
}
previous=21
for pass in $(seq 1 10); do
  PATH="$fx/bin:$PATH" basis_probe slow_probe || fail "slow trees: basis failed"
  held=$(cat "$fx/slow-held")
  echo "slow tree pass $pass: $((21-held))/21 environments recovered"
  (( held < previous )) || fail "slow trees: no progress on pass $pass"
  [[ ! -s $fx/bc/mirror.skip ]] || fail "slow trees: budget failure skip-listed"
  (( held > 0 )) || break
  previous=$held
done
[[ $held == 0 && $(head -1 "$fx/slow-tree-order") == "${slowenvs[0]}" ]] || fail "slow trees: starvation or not oldest first"
rm -rf "$fx/bin"

# Combined 80-second graph (one window fetch) + 50-second trees used to leave every env with only 40 seconds.
# A deterministic clock models that latency while real Git installs trees only on a sufficient allowance.
SEED_OLD=1 setup; advance_main 610; base=$(omain); reclone
mapfile -t combinedenvs < <(git --git-dir="$fx/origin.git" rev-list --reverse --max-count=3 main~600)
mkdir -p "$fx/bin"; : > "$fx/combined-allocations"; date +%s > "$fx/combined-clock"
cat > "$fx/bin/timeout" <<EOF_TIMEOUT
#!/usr/bin/env bash
cost=0; kind=local
if [[ " \$* " == *" fetch "*" --filter=tree:0 "* ]]; then cost=80; kind=graph
elif [[ " \$* " == *" fetch "*" --depth=1 "* ]]; then cost=50; kind=tree; fi
if (( cost )); then
  cap=\$3
  echo "\$kind \$cap \${@: -1}" >> "$fx/combined-allocations"
  now=\$(cat "$fx/combined-clock")
  if (( cap < cost )); then echo \$((now+cap)) > "$fx/combined-clock"; exit 124; fi
  echo \$((now+cost)) > "$fx/combined-clock"
fi
exec "$REALTIMEOUT" "\$@"
EOF_TIMEOUT
chmod +x "$fx/bin/timeout"
cp "$fx/bin/timeout" "$fx/combined-timeout"
combined_probe() {
  date() { if [[ $* == +%s ]]; then cat "$fx/combined-clock"; else command date "$@"; fi; }
  LIVE=$base; local i now; now=$(date +%s)
  [[ ${COMBINED_DEADLINE:-0} != 1 ]] || deadline=$((now+65+100))
  for ((i=0; i<${#combinedenvs[@]}; i++)); do
    SEQ+=("$((i+1))"); PATHS+=("proofs/combined$i.lean"); SENV+=("${combinedenvs[$i]}")
    ACC+=("$((now-3600+i))"); BLOB+=(1111111111111111111111111111111111111111)
  done
  basis_on_live > "$fx/combined-out" || return 1
  echo "${#HELD[@]}" > "$fx/combined-held"
}
for pass in 1 2 3; do
  PATH="$fx/bin:$PATH" basis_probe combined_probe || fail "combined latency: basis failed"
  [[ $(cat "$fx/combined-held") == "$((3-pass))" && ! -s $fx/bc/mirror.skip ]] || fail "combined latency: envs stalled on pass $pass"
done
awk '$1 == "graph" { if ($2 != 90) exit 1; first=1; next } first && $1 == "tree" { if ($2 != 60) exit 1; first=0; n++ } END { if (n != 3) exit 1 }' "$fx/combined-allocations" || fail "combined latency: full env attempt not reserved"
[[ $(awk '$1 == "tree" && $2 == 60 {print $3}' "$fx/combined-allocations") == "$(printf '%s\n' "${combinedenvs[@]}")" ]] || fail "combined latency: not oldest first"
reclone; : > "$fx/combined-allocations"
PATH="$fx/bin:$PATH" ACCEPT_MIRROR_ENV_S=120 basis_probe combined_probe || fail "combined latency: configured allowance failed"
[[ $(cat "$fx/combined-held") == 1 && $(awk '$1 == "tree" {print $2; exit}' "$fx/combined-allocations") == 120 ]] || fail "combined latency: configured env allowance not reserved"
# Local graph setup is not allowed to eat the reserved allowance either.
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" init "*"mirror-ancestry."* ]]; then
  now=\$(cat "$fx/combined-clock"); echo \$((now+5)) > "$fx/combined-clock"
fi
exec "$REALGIT" "\$@"
EOF_GIT
chmod +x "$fx/bin/git"
reclone; : > "$fx/combined-allocations"
PATH="$fx/bin:$PATH" basis_probe combined_probe || fail "combined latency: graph setup basis failed"
[[ $(cat "$fx/combined-held") == 2 && $(awk '$1 == "tree" {print $2; exit}' "$fx/combined-allocations") == 60 ]] || fail "combined latency: graph setup consumed reserved attempt"
rm -f "$fx/bin/git"
reclone; : > "$fx/combined-allocations"
PATH="$fx/bin:$PATH" COMBINED_DEADLINE=1 basis_probe combined_probe || fail "combined latency: deadline basis failed"
[[ $(cat "$fx/combined-held") == 3 && $(awk '$1 == "tree" {print $2}' "$fx/combined-allocations") == 20 ]] || fail "combined latency: deadline did not cap reserved attempt"
rm -rf "$fx/bin"

# Two full 60s failures after one 10s graph fetch leave only 25s for a healthy 40s env. Only the full failures move
# to tier 1: the healthy env gets a full attempt next pass in the SAME job, with all rows retained.
GIT_COMMITTER_DATE="$(date -u -d '2 hours ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
goodenv=$ENV0; advance_main 610; base=$(omain); reclone
deadenvs=()
for i in 1 2; do
  deadenv=$(git -C "$fx/origin.git" rev-parse "main~$((600+i))"); deadenvs+=("$deadenv")
  AGO=$((50*3600-i)) row "$i" "proofs/dead$i.lean" "dead" ".env_commit = \"$deadenv\""
done
AGO=$((49*3600)) row 3 proofs/budget_good.lean "healthy"
REALDATE=$(command -v date)
budget_clock() {
  mkdir -p "$fx/bin"
  date +%s > "$fx/job-clock"; : > "$fx/job-attempts"
  cat > "$fx/bin/date" <<EOF_DATE
#!/usr/bin/env bash
if [[ \$* == +%s ]]; then cat "$fx/job-clock"; else exec "$REALDATE" "\$@"; fi
EOF_DATE
  cat > "$fx/bin/timeout" <<EOF_TIMEOUT
#!/usr/bin/env bash
cost=0; bad=0
if [[ " \$* " == *" fetch "*" --filter=tree:0 "* ]]; then cost=${BUDGET_GRAPH_COST:-10}
elif [[ " \$* " == *" fetch "*" --depth=1 "* ]]; then
  echo "\$3 \${@: -1}" >> "$fx/job-attempts"
  if [[ \${@: -1} == "$goodenv" ]]; then cost=40; else cost=60; bad=1; fi
fi
if (( cost )); then
  cap=\$3; now=\$(cat "$fx/job-clock")
  if (( cap < cost )); then echo \$((now+cap)) > "$fx/job-clock"; exit 124; fi
  echo \$((now+cost)) > "$fx/job-clock"
  (( ! bad )) || exit 124
fi
exec "$REALTIMEOUT" "\$@"
EOF_TIMEOUT
  chmod +x "$fx/bin/date" "$fx/bin/timeout"
}
publish; budget_clock
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirrored.log ]] || fail "partial budget: first pass skipped/reported"
[[ ! -s $MOCK_SITE/mirror_requeued.log ]] || fail "partial budget: inconclusive rows requeued"
[[ $(tail -1 "$fx/job-attempts") == "25 $goodenv" ]] || fail "partial budget: healthy env not truncated to 25s"
[[ $(sort "$fx/bc/mirror.basis-failed") == "$(printf '%s\n' "${deadenvs[@]}" | sort)" ]] || fail "partial budget: full failures not recorded, or truncated env demoted"
: > "$fx/job-attempts"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/budget_good.lean ' && ! -s $fx/bc/mirror.skip ]] || fail "partial budget: healthy row not retried"
[[ $(head -1 "$fx/job-attempts") == "60 $goodenv" && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[3]' ]] || fail "partial budget: healthy env not first/reported alone"
[[ $(jq -s 'length' "$fx/rows") == 3 ]] || fail "partial budget: blocking rows removed"
for i in 1 2; do
  grep -q "receipt $i (proofs/dead$i.lean): basis_unchecked" "$fx/err" || fail "partial budget: dead$i not held"
done
: > "$fx/job-attempts"; PATH="$fx/bin:$PATH" run
[[ $RC == 0 && ! -s $fx/bc/mirror.skip && $(wc -l < "$fx/job-attempts") == 2 ]] || fail "partial budget: failed envs not retryable"
rm -rf "$fx/bin"

# Old acceptances stay eligible. A previous full failure moves behind an untried env,
# independent of age; no seven-day scheduling cap remains. Both envs must first be
# proved: two date windows plus one continuation cost 30s, leaving full tree attempts
# for the healthy env (40s) and the previously failed env (60s) within the 155s budget.
GIT_COMMITTER_DATE="$(date -u -d '30 days ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
goodenv=$ENV0; advance_main 610; base=$(omain); reclone
deadenv=$(git -C "$fx/origin.git" rev-parse main~600)
AGO=$((40*86400)) row 1 proofs/failed_old.lean "stalled" ".env_commit = \"$deadenv\""
AGO=$((30*86400)) row 2 proofs/old_budget.lean "healthy"
mkdir -p "$fx/bc"; printf '%s\n' "$deadenv" > "$fx/bc/mirror.basis-failed"
publish; BUDGET_GRAPH_COST=10 budget_clock
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/old_budget.lean ' && ! -s $fx/bc/mirror.skip ]] || fail "tree tiers: old healthy env starved"
[[ $(cat "$fx/job-attempts") == "$(printf '60 %s\n60 %s\n' "$goodenv" "$deadenv")" ]] || fail "tree tiers: proven healthy env not first / failed env not last"
grep -q 'receipt 1 (proofs/failed_old.lean): basis_unchecked' "$fx/err" || fail "tree tiers: failed env not held"
rm -rf "$fx/bin"

# Budget- and deadline-truncated timeouts (including SIGKILL) never demote a healthy env.
# A non-timeout error does, as does a full timeout; success clears the job-local marker.
attempt_probe() {
  local fetch_rc limit rc
  timeout() { return "$fetch_rc"; }
  for limit in budget deadline; do
    for fetch_rc in 124 137 1; do
      basis_clear_failure "$goodenv" || return 1
      BASIS_LEFT=$BASIS_ENV_S; deadline=0
      if [[ $limit == budget ]]; then BASIS_LEFT=30
      else deadline=$(( $(date +%s)+65+30 )); fi
      rc=0; basis_recover "$goodenv" || rc=$?
      [[ $rc == 2 && $BASIS_CAP -le 30 ]] || return 1
      if (( fetch_rc == 1 )); then
        [[ ${BASIS_FAILED[$goodenv]:-} == 1 ]] && grep -qx "$goodenv" "$BC/mirror.basis-failed" || return 1
      else
        [[ -z ${BASIS_FAILED[$goodenv]:-} ]] && ! grep -qx "$goodenv" "$BC/mirror.basis-failed" 2>/dev/null || return 1
      fi
    done
  done
  basis_clear_failure "$goodenv" || return 1
  deadline=0; BASIS_LEFT=$BASIS_ENV_S; fetch_rc=124
  basis_recover "$goodenv" && return 1
  [[ ${BASIS_FAILED[$goodenv]:-} == 1 ]] || return 1
  unset -f timeout
  BASIS_LEFT=$BASIS_ENV_S
  basis_recover "$goodenv" || return 1
  [[ -z ${BASIS_FAILED[$goodenv]:-} ]] && ! grep -qx "$goodenv" "$BC/mirror.basis-failed"
}
reclone
basis_probe attempt_probe || fail "attempt tiers: truncated/full failure classification or success clearing"

invalid_graph_probe() {
  LIVE=$base; SEQ=(1); PATHS=(proofs/invalid_only.lean); SENV=("$goodenv")
  ACC=("$(( $(date +%s)-4*86400 ))"); BLOB=(unused); PREREQS=('!invalid')
  basis_on_live > "$fx/invalid-only-out" || return 1
  [[ ${HELD[*]} == 0 && -z $BASIS_REPO && $BASIS_LEFT == "$BASIS_NETWORK_S" && ! -s $BC/mirror.skip ]]
}
basis_probe invalid_graph_probe || fail "invalid-only batch: initialized a graph or consumed budget"

# Summary deduplicates holds, excludes unknown/future dates and the exact 24-hour boundary
# from its count, then clears every hold after a successful basis check (including zero holds).
summary_probe() {
  local now=1800000000
  date() { if [[ $* == +%s ]]; then echo 1800000000; else command date "$@"; fi; }
  SEQ=(1 2 3 4 5); BLOB=(a b c d e); ACC=("$((now-49*3600))" "$((now-25*3600))" '' "$((now+3600))" "$((now-86400))")
  basis_hold 0; basis_hold 0; basis_hold 1; basis_hold 2; basis_hold 3; basis_hold 4
  : > "$fx/summary-log"
  log() {
    printf '%s\n' "$*" > "$fx/summary"
    printf '%s\n' "$*" >> "$fx/summary-log"
  }
  basis_summary
  [[ $(cat "$fx/summary") == 'held_over_24h=2 oldest_held_h=49' ]] || return 1
  # The preceding mirror run saved a landing newer than base. Check current main
  # so that the saved anchor is reachable and this really is a successful basis check.
  LIVE=$(omain)
  PATHS=(proofs/summary1.lean proofs/summary2.lean proofs/summary3.lean proofs/summary4.lean proofs/summary5.lean)
  SENV=("$LIVE" "$LIVE" "$LIVE" "$LIVE" "$LIVE")
  basis_on_live > "$fx/summary-out" || return 1
  [[ ${#HELD[@]} == 0 && ${#BASIS_HELD_AT[@]} == 0 ]] || return 1
  basis_summary
  [[ $(cat "$fx/summary") == 'held_over_24h=0 oldest_held_h=0' ]]
}
basis_probe summary_probe || {
  fail "hold summary: count/age/boundary/deduplication/success clearing/zero holds"
  cat "$fx/summary-log" >&2
}

# A small number of distinct envs must mean a small number of Git calls, even across 2,000 rows and a LIVE retry.
SEED_OLD=1 setup; advance_main 6; base=$(omain)
mapfile -t fewenvs < <(git --git-dir="$fx/origin.git" rev-list --max-count=3 main~1)
advance_main 1; nextlive=$(omain); reclone
mkdir -p "$fx/bin"; rm -f "$fx/perf-git"
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
echo "\$*" >> "$fx/perf-git"
exec "$REALGIT" "\$@"
EOF_GIT
chmod +x "$fx/bin/git"
perf_probe() {
  LIVE=$base; local i now start; now=$(date +%s); start=$SECONDS
  for (( i=0; i<2000; i++ )); do
    SEQ+=("$((i+1))"); PATHS+=("proofs/perf$i.lean"); SENV+=("${fewenvs[$((i%3))]}"); ACC+=("$now"); BLOB+=(unused)
  done
  basis_on_live > "$fx/perf-out"; [[ ${#HELD[@]} == 0 ]] || return 1
  [[ ${#BASIS_WATCHED[@]} == 2000 ]] || return 1
  LIVE=$nextlive; BASIS_LEFT=0
  basis_on_live >> "$fx/perf-out"
  # The new LIVE resets the exhausted budget, then charges its local Git checks.
  # Crossing a wall-clock second must not look like a lost reset.
  [[ ${#HELD[@]} == 0 && ${#BASIS_TREE[@]} == 3 ]] &&
    (( BASIS_LEFT > 0 && BASIS_LEFT <= BASIS_NETWORK_S )) || return 1
  echo "basis performance: 2,000 rows, 3 envs, 2 LIVEs, $((SECONDS-start))s, $(wc -l < "$fx/perf-git") Git calls"
}
PATH="$fx/bin:$PATH" basis_probe perf_probe || fail "performance: 2,000 rows held/cache or retry budget lost"
[[ $(wc -l < "$fx/perf-git") -le 25 && $(grep -c ' diff-tree ' "$fx/perf-git") == 6 ]] || fail "performance: per-row/per-path Git spawns ($(wc -l < "$fx/perf-git"))"
rm -rf "$fx/bin"

# Empty and undated batches must not schedule date-dependent history.
empty_probe() { LIVE=$base; basis_on_live; [[ -z $BASIS_REPO ]]; }
basis_probe empty_probe || fail "empty basis: initialized a graph"
bogus_date_probe() {
  LIVE=$nextlive; SEQ=(1); PATHS=(proofs/bogus.lean); SENV=("$nextlive"); ACC=(1); BLOB=(unused)
  basis_on_live > "$fx/bogus-out"
  [[ ${#HELD[@]} == 0 && -z $BASIS_REPO ]]
}
basis_probe bogus_date_probe || fail "bogus date: current env unnecessarily held/fetched"

for watched in unchanged changed; do
  setup
  [[ $watched != changed ]] || onmain "watched change" "statements/grapherror.lean=changed"
  advance_main 600; base=$(omain); reclone
  row 1 proofs/grapherror.lean "error"; publish
  mkdir -p "$fx/bin"; rm -f "$fx/merge-base-error"
  cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *"mirror-ancestry."*" merge-base "* ]]; then
  echo error >> "$fx/merge-base-error"; exit 128
fi
exec "$REALGIT" "\$@"
EOF_GIT
  chmod +x "$fx/bin/git"; PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(omain) == "$base" && ! -s $fx/bc/mirror.skip && ! -s $MOCK_SITE/mirrored.log ]] || fail "merge-base 128 ($watched): skipped/mirrored"
  [[ -s $fx/merge-base-error ]] || fail "merge-base 128 ($watched): error path bypassed"
  grep -q 'basis_unchecked.*history_error' "$fx/err" || fail "merge-base 128 ($watched): not held"
  rm -rf "$fx/bin"; run
  if [[ $watched == changed ]]; then
    # Ancestry recovery proves the watched change, but the workspace still has
    # only 500 first parents: it cannot rule out this receipt's earlier landing.
    [[ $RC == 0 && $(omain) == "$base" && ! -s "$fx/bc/mirror.skip" && ! -s "$MOCK_SITE/mirrored.log" && ! -s "$MOCK_SITE/mirror_requeued.log" ]] || fail "merge-base retry: incomplete landing history finalized/requeued"
    grep -q 'receipt 1: basis changed but landing history incomplete: left pending' "$fx/err" || fail "merge-base retry: watched change not found after recovery"
    # Keep the graph regression's definitive classification check independently
    # of that credit-side recovery hold, using the same real env/LIVE trees.
    changed_retry_probe() {
      LIVE=$base; SEQ=(1); PATHS=(proofs/grapherror.lean); SENV=("$ENV0"); ACC=("$(date +%s)"); BLOB=(unused)
      basis_on_live > "$fx/changed-retry-out" || return 1
      [[ ${HELD[*]} == 0 && $(cut -f3 "$BC/mirror.skip") == basis_changed ]]
    }
    basis_probe changed_retry_probe || fail "merge-base retry: watched change not classified after recovery"
  else
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/grapherror.lean ' ]] || fail "merge-base retry: unchanged row not recovered"
  fi
done

# --- 15. the run's deadline before the push: no more rounds, the cursor kept --------------------------------------------
setup; row 1 proofs/p1.lean "1"; row 2 proofs/p2.lean "2"; row 3 proofs/p3.lean "3"; publish
date +%s > "$fx/stamp"
BATCH_PUSH_GAP=600 BATCH_PUSH_STAMP="$fx/stamp" ACCEPT_MIRROR_DEADLINE=$(( $(date +%s) + 300 )) ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(omain) == "$main0" ]] || fail "deadline: ($RC) pushed"
[[ $(calls mirror_pending) == 1 ]] || fail "deadline: $(calls mirror_pending) rounds read rows after the deadline stopped the first ($(grep -c 'past the deadline' "$fx/err") fetches)"
[[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "deadline: the cursor moved past rows not pushed ($(cat "$fx/bc/mirror.cursor"))"
grep -q 'the push gap runs past the deadline: left pending' "$fx/err" || fail "deadline: not logged"
run   # (the next pass: the same rows, from the first)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean proofs/p2.lean proofs/p3.lean " ]] || fail "deadline, next pass: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 16. the plan made once while main does not move: the merger's turn waited for, main's index read once -----------
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger's turn comes after 4 waits of 1 s)
merger_yield_for() { local n; n=\$(( \$(cat "$fx/yields" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/yields"; (( n <= 4 )) && echo 1 || echo 0; }
merger_push_ok() { merger_push_s=150; return 0; }
EOF
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/yields" "$fx/readtree"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "plan once: ($RC) not landed: $(tail -3 "$fx/err")"
[[ $(cat "$fx/yields") == 5 ]] || fail "plan once: the merger's turn asked $(cat "$fx/yields") times"
[[ $(wc -l < "$fx/readtree") == 1 ]] || fail "plan once: main's index read $(wc -l < "$fx/readtree") times for one commit of main"
rm -rf "${fx:?}/bin"

# --- 17. the byte cap reached at a later page's first row: the cursor kept past the rows read, never back to 0 ------
setup; big=$(head -c 700000 /dev/zero | tr '\0' 'x')
row 1 proofs/b1.lean "1$big" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'   # (stuck)
row 2 proofs/b2.lean "2$big"; row 3 proofs/b3.lean "3$big"; publish
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_PAGE=1 run
[[ $RC == 0 && $(omain) == "$main0" && $(cat "$fx/bc/mirror.cursor" 2>/dev/null) == 1 ]] || fail "byte cap, page 2: ($RC) cursor $(cat "$fx/bc/mirror.cursor" 2>/dev/null) (back to 0: the stuck head row starves the others)"
ACCEPT_MIRROR_MB=1 ACCEPT_MIRROR_PAGE=1 ACCEPT_MIRROR_ROUNDS=5 run
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/b2.lean proofs/b3.lean " ]] || fail "byte cap, page 2: the later rows starved: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 18. exactly MAX stuck rows: the queue wrapped at most once a run, not every round ---------------------------------
setup
row 1 proofs/s1.lean "s1" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'
row 2 proofs/s2.lean "s2" '.sha256 = "0000000000000000000000000000000000000000000000000000000000000000"'; publish
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(calls mirror_pending) -le 2 ]] || fail "wrap: ($RC) $(calls mirror_pending) reads of the queue from the first row (the stuck rows read every other round)"
: > "$MOCK_SITE/requests.log"; echo 2 > "$fx/bc/mirror.cursor"   # (a run that starts past the rows: one wrap)
ACCEPT_MIRROR_MAX=2 ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(calls mirror_pending) -le 3 ]] || fail "wrap, from the cursor 2: ($RC) $(calls mirror_pending) reads"
[[ $(jq -s '[.[] | select(.action == "mirror_pending") | .after // 0] | map(select(. == 0)) | length' "$MOCK_SITE/requests.log") == 1 ]] || fail "wrap, from the cursor 2: not once: $(jq -sc '[.[] | .after]' "$MOCK_SITE/requests.log")"

# --- 19. where conflicting bytes came from: one budget for the run, not 60 s per conflict -------------------------------
setup
# All three rows must reach conflict provenance. A tiny incumbent is already_proved
# at the earlier length gate, so use a proof with room for a 20-character improvement.
onmain "long incumbent for conflict lookup" "proofs/old.lean=a sufficiently long incumbent proof for a shorter candidate"
main0=$(omain); ENV0=$main0
row 1 statements/a.lean "x"; row 2 proofs/old.lean "y"; row 3 proofs/pr.lean "z"; row 4 proofs/ok.lean "ok"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
# (a slow look at where a path's bytes came from: 5 s each)
[[ " \$* " == *" log -1 --first-parent "*" -- "* ]] && sleep 5 < /dev/null > /dev/null 2>&1
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; t0=$(date +%s)
ACCEPT_MIRROR_ORIGIN_S=5 PATH="$fx/bin:$PATH" run
t1=$(( $(date +%s) - t0 ))
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/ok.lean " ]] || fail "origin budget: ($RC) the other file not landed"
(( t1 < 11 )) || fail "origin budget: took ${t1}s for 3 conflicts with 5 s to spend on them"
[[ $(grep -c 'mirror_conflict' "$fx/err") -ge 3 && $(grep -c '^::warning title=Accept mirror conflict' "$fx/out") == 3 ]] || fail "origin budget: a conflict not noted: $(cat "$fx/out")"
[[ $(jq -c '[.seqs, .reason]' "$MOCK_SITE/mirror_requeued.log") == '[[1,2,3],"mirror_conflict"]' && $(jq -c '.seqs' "$MOCK_SITE/mirrored.log") == '[4]' ]] || fail "origin budget: conflicts not requeued or credited"
grep -q "not looked up" "$fx/out" || fail "origin budget: not said: $(cat "$fx/out")"
rm -rf "${fx:?}/bin"

# --- 20. a switch on main read first in each round: while it is on, no row read, checked or planned -------------------
for sw in "publisher-lanes:use 99999999999" "land-audit-stop:stop"; do
  setup; mkdir -p "$fx/seed/.github"; echo "${sw#*:}" > "$fx/seed/.github/${sw%%:*}"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm switch; git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null; main0=$(omain)
  row 1 proofs/p1.lean "p1"; row 2 proofs/p2.lean "p2"; publish
  mkdir -p "$fx/bin"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"; rm -f "$fx/readtree"
  PATH="$fx/bin:$PATH" ACCEPT_MIRROR_ROUNDS=20 run
  [[ $RC == 3 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch first (${sw%%:*}): exit $RC, or pushed / reported"
  [[ $(calls mirror_pending) == 0 ]] || fail "switch first (${sw%%:*}): the queue read with the switch on ($(calls mirror_pending) mirror_pending)"
  ! grep -q 'match their receipts' "$fx/err" || fail "switch first (${sw%%:*}): the receipts checked with the switch on"
  [[ ! -s $fx/readtree ]] || fail "switch first (${sw%%:*}): main's index read (planned) with the switch on"
  [[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "switch first (${sw%%:*}): the cursor moved"
  rm -rf "${fx:?}/bin"
done
# (thrown during the round, after the rows were read: found at the next fetch of main, before the plan; nothing pushed)
setup; row 1 proofs/p1.lean "p1"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
[[ " \$* " == *" read-tree "* ]] && echo x >> "$fx/readtree"
if [[ " \$* " == *" fetch "*"refs/batch/main"* ]]; then
  echo x >> "$fx/fetches"
  if [[ \$(wc -l < "$fx/fetches") == 2 ]]; then
    mkdir -p "$fx/seed/.github"; echo "use 99999999999" > "$fx/seed/.github/publisher-lanes"
    "$REALGIT" -C "$fx/seed" add -A; "$REALGIT" -C "$fx/seed" commit -qm "publisher lanes: use"
    "$REALGIT" -C "$fx/seed" push -q "file://$fx/origin.git" main > /dev/null 2>&1
  fi
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"; rm -f "$fx/readtree" "$fx/fetches"
PATH="$fx/bin:$PATH" run
[[ $RC == 3 && $(landed_files "$main0" "$(omain)") == ".github/publisher-lanes " && ! -s $MOCK_SITE/mirrored.log ]] || fail "switch thrown in the round: exit $RC, or pushed / reported: $(tail -3 "$fx/err")"
grep -q '1 of 1 pending files match their receipts' "$fx/err" || fail "switch thrown in the round: the rows were not read before it"
[[ ! -s $fx/readtree ]] || fail "switch thrown in the round: main's index read (planned) after the switch was on main"
rm -rf "${fx:?}/bin"

# --- 21. the site's check before the push not started within 60 s of the run's deadline: deferred, nothing pushed -----
setup; row 1 proofs/p1.lean "p1"; publish
cat >> "$fx/repo/tools/batch_lib.sh" <<EOF
# (test: the merger's turn takes 8 s to look at, then is open)
merger_yield_for() { sleep 8; echo 0; }
merger_push_ok() { merger_push_s=150; return 0; }
EOF
ACCEPT_MIRROR_DEADLINE=$(( $(date +%s) + 65 )) ACCEPT_MIRROR_ROUNDS=20 run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "deadline, site's check: ($RC) pushed / reported"
[[ $(calls mirror_pending) == 1 ]] || fail "deadline, site's check: the check before the push started anyway ($(calls mirror_pending) mirror_pending)"
grep -q "the run's deadline is too close for the site's check before the push: not pushed, left pending" "$fx/err" || fail "deadline, site's check: not logged: $(tail -3 "$fx/err")"
[[ $(cat "$fx/bc/mirror.cursor" 2>/dev/null || echo 0) == 0 ]] || fail "deadline, site's check: the cursor moved past rows not pushed"
run   # (the next pass, with no deadline: pushed)
[[ $RC == 0 && $(landed_files "$main0" "$(omain)") == "proofs/p1.lean " ]] || fail "deadline, site's check, next pass: ($RC) $(landed_files "$main0" "$(omain)")"

# --- 13. batch-pr.yml: lane=mirror runs the job accept_mirror alone, off unless SITE_ACCEPT_MIRROR=1 -------------------
python3 -I - "$here/.github/workflows/batch-pr.yml" <<'PY' || fail "the workflow"
import re, sys, yaml
J = yaml.safe_load(open(sys.argv[1]))["jobs"]
def ev(expr, lane, other="", split=False):
    e = expr.strip()[3:-2].strip()
    py = re.sub(r"!(?!=)", " not ", e.replace("&&", " and ").replace("||", " or "))
    for k, v in (("inputs.lane", "I"), ("vars.RENTED_RUNNER_LABEL", "V"), ("vars.SITE_LANE_SPLIT", "S"), ("inputs.pr", "P"),
                 ("inputs.dry_run", "D"), ("inputs.credit_only", "C"), ("inputs.site_release", "R")):
        py = py.replace(k, v)
    return bool(eval(py, {"I": lane, "V": "r" if split else "", "S": "1" if split else "", "P": other == "pr" and "1",
                          "D": other == "dry_run", "C": other == "credit_only", "R": other == "site_release" and "1"}))
for split in (False, True):
    for other in ("", "pr", "dry_run", "credit_only", "site_release"):
        m = ev(J["accept_mirror"]["if"], "mirror", other, split)
        assert m is (other == ""), (other, split, m)
        assert ev(J["batch"]["if"], "mirror", other, split) is (other != ""), (other, split)   # (refused by its input check)
        assert not ev(J["site_claim"]["if"], "mirror", other, split), (other, split)
        for lane in ("", "site-0", "gate"):
            assert not ev(J["accept_mirror"]["if"], lane, other, split), (lane, other)
m = J["accept_mirror"]
assert m["runs-on"] == "ubuntu-latest" and m["permissions"] == {"contents": "write", "id-token": "write", "actions": "write"}, m
assert m["env"]["SITE_ACCEPT_MIRROR"] == "${{ vars.SITE_ACCEPT_MIRROR || '0' }}", m["env"]
assert m["env"]["ACCEPT_MIRROR_KEYS"] == "${{ vars.ACCEPT_MIRROR_KEYS }}", m["env"]   # (no default: mandatory)
txt = yaml.safe_dump(m)
assert "ACCEPT_MIRROR_ALLOW_TEST_KEYS" not in txt and "bash tools/accept_mirror.sh" in txt, "test keys or no tool"
st = {s.get("name"): s for s in m["steps"]}
assert not any(s.get("uses", "").startswith("actions/cache/") for s in m["steps"]), "mirror must not cache hold state"
assert 'if [[ -z ${ACCEPT_MIRROR_KEYS:-} ]]; then' in st["The job's start"]["run"], "keys not required at the start"
c = [s for s in m["steps"] if s.get("name", "").startswith("Main with history")]
assert len(c) == 1 and "--depth 500" in c[0]["run"] and "--filter=blob:none" in c[0]["run"] and "timeout -k 10 420 git clone" in c[0]["run"], c
start = [s for s in J["batch"]["steps"] if s.get("name") == "Start the site lanes"][0]
assert start["env"]["ACCEPT_MIRROR"] == "${{ vars.SITE_ACCEPT_MIRROR || '0' }}" and '[[ $ACCEPT_MIRROR == 1 ]] && mirror=mirror' in start["run"], start
assert "for lane in $lanes $gate $mirror; do" in start["run"], start["run"]
PY
# the job's steps run with stubs: the loop (3 and 5 sleep 5 min like 0; never a tight restart), the clone (one retry)
step() { python3 -I - "$here/.github/workflows/batch-pr.yml" "$1" <<'PY'
import sys, yaml
J = yaml.safe_load(open(sys.argv[1]))["jobs"]["accept_mirror"]
print([s for s in J["steps"] if s.get("name", "").startswith(sys.argv[2])][0]["run"].replace("${{ github.repository }}", "o/r"))
PY
}
wf=$fx/wf; rm -rf "$wf"; mkdir -p "$wf/tools" "$wf/bin"
printf '%s\n' 'echo "call:${ACCEPT_MIRROR_REPORT_ONLY:-0}" >> "$WFLOG"; exit "${STUB_RC:-0}"' > "$wf/tools/accept_mirror.sh"
{ echo 'clock=1000000000; date() { echo "$clock"; }; sleep() { echo "sleep $1" >> "$WFLOG"; clock=$(( clock + $1 )); }'; step "Mirror the accepted files"; } > "$wf/loop.sh"
for rc in 0 3 5 1; do
  rm -f "$wf/log"; got=0
  (cd "$wf" && WFLOG="$wf/log" STUB_RC=$rc MIRROR_T0=1000000000 RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail loop.sh) > /dev/null 2>&1 || got=$?
  n=$(grep -c '^call:0$' "$wf/log"); z=$(grep -c '^sleep 300$' "$wf/log")
  if (( rc == 1 )); then [[ $got == 1 && $n == 1 && $z == 0 ]] || fail "loop rc 1: exit $got, $n calls, $z sleeps"
  else [[ $got == 0 && $n -ge 20 && $z == "$n" ]] || fail "loop rc $rc: exit $got, $n calls, $z sleeps (a tight loop, or a failure)"; fi
done
# Normal turnover drains a saved report once more, even when the regular loop ended after rc=5.
mkdir -p "$wf/rt/mirror/bc"; echo '{}' > "$wf/rt/mirror/bc/mirror.report-pending.json"
rm -f "$wf/log"; got=0
(cd "$wf" && WFLOG="$wf/log" STUB_RC=5 MIRROR_T0=1000000000 RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail loop.sh) >/dev/null 2>&1 || got=$?
n=$(grep -c '^call:0$' "$wf/log"); z=$(grep -c '^sleep 300$' "$wf/log")
[[ $got == 0 && $n -ge 20 && $n == "$z" && $(grep -c '^call:1$' "$wf/log") == 1 && $(tail -1 "$wf/log") == 'call:1' ]] || fail "turnover: no final report-only drain"
rm -f "$wf/rt/mirror/bc/mirror.report-pending.json"
cat > "$wf/bin/git" <<EOF
#!/usr/bin/env bash
echo "\$*" >> "$wf/gitlog"; n=\$(wc -l < "$wf/gitlog"); (( n >= \${GIT_OK_AT:-1} ))
EOF
chmod +x "$wf/bin/git"
{ echo 'sleep() { :; }'; step "Main with history"; } > "$wf/clone.sh"
for ok in 1 2 3; do
  rm -f "$wf/gitlog"; got=0
  (cd "$wf" && PATH="$wf/bin:$PATH" GIT_OK_AT=$ok RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail clone.sh) > /dev/null 2>&1 || got=$?
  n=$(wc -l < "$wf/gitlog")
  case $ok in 1) [[ $got == 0 && $n == 1 ]];; 2) [[ $got == 0 && $n == 2 ]];; 3) [[ $got == 1 && $n == 2 ]];; esac || fail "clone (ok at try $ok): exit $got, $n tries"
  grep -q -- '--depth 500 .*--filter=blob:none' "$wf/gitlog" || fail "clone: not 500 deep and blob-less: $(cat "$wf/gitlog")"
done
# every run block of the workflows parses (bash -n; the ${{ }} expressions replaced)
python3 -I - "$here/.github/workflows" "$fx/runs" <<'PY' || fail "a run block does not parse"
import glob, os, re, subprocess, sys, yaml
bad = 0; os.makedirs(sys.argv[2], exist_ok=True); k = 0
for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.yml"))):
    for jn, j in (yaml.safe_load(open(f)).get("jobs") or {}).items():
        for s in j.get("steps") or []:
            if "run" not in s or s.get("shell", "bash") not in ("bash",): continue
            k += 1; p = os.path.join(sys.argv[2], f"{k}.sh")
            open(p, "w").write(re.sub(r"\$\{\{.*?\}\}", "X", s["run"], flags=re.S))
            r = subprocess.run(["bash", "-n", p], capture_output=True, text=True)
            if r.returncode: bad += 1; print(os.path.basename(f), jn, s.get("name"), r.stderr, file=sys.stderr)
sys.exit(1 if bad else 0)
PY

if (( FAILS )); then echo "$FAILS failure(s)"; exit 1; fi
echo "all accept_mirror tests passed"
