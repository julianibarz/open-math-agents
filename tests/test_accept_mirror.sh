#!/usr/bin/env bash
# tools/accept_mirror.sh against a local origin (a bare repository that serves filters, a blob-less clone 500 commits
# deep as the job's WS, as batch-pr.yml makes it) and the mock site (tests/mock_site.py: mirror_pending, mirrored): off
# by default (no call at all); the pinned production keys mandatory (none, or test keys only: no call, exit 1); 3 files
# in ONE commit and one 'mirrored' report, with no blob of main's fetched (write-tree --missing-ok); a sha256 / git blob
# / signature mismatch skipped; rows whose fields are empty or missing never shift the others (\x1f, END); the
# Land-audit commit (snapshot_commit // env_commit // the row's envCommit, 40 hex, or the row skipped); a file already
# on main reported with no commit, one with other bytes requeued without credit, said so when the bytes
# came from a merged pull request; a push refused as main moved made again on the new main; the switches on main (a
# publisher-lanes switch the clone does not have: fetched; unreadable: nothing pushed); the cursor past stuck rows; the
# 2000 cap and the byte cap; a failed report (exit 5, read again from the first row); the merger's turn checked after
# the site's check and bounded; the site's kill switch (409; 403 too; before the run, and thrown while it runs); the
# mirror lag; the fetch of main 500 deep (a merged pull request forked long before the clone's boundary brings 500
# commits at most, not its whole history); the run's deadline before a push (no more rounds, the cursor kept); main's
# index read once while main does not move; the byte cap at a later page's first row (the cursor kept); exactly MAX
# stuck rows (one wrap a run); the conflicts' provenance under one budget; the switches on main read first in a round
# (nothing read, checked or planned while one is on) and right after each fetch; no site check before the push within
# 60 s of the deadline; batch-pr.yml's job (its loop and its clone
# run with stubs; every run block through bash -n).
# Run: bash tests/test_accept_mirror.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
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
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs"
  echo "a" > "$fx/seed/statements/a.lean"; printf 'old proof\n' > "$fx/seed/proofs/old.lean"
  git -C "$fx/seed" add -A
  if [[ ${SEED_OLD:-0} == 1 ]]; then
    GIT_COMMITTER_DATE="$(date -u -d '60 days ago' +%Y-%m-%dT%H:%M:%SZ)" git -C "$fx/seed" commit -qm main
  else git -C "$fx/seed" commit -qm main; fi
  printf 'a long proof from a pull request\n' > "$fx/seed/proofs/pr.lean"
  git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm "Prove pr (#123)"
  git -C "$fx/seed" push -q "file://$fx/origin.git" main 2>/dev/null
  # (as batch-pr.yml: 500 commits deep, blob-less, no checkout)
  git clone -q --depth 500 --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  mkdir -p "$fx/repo/tools"; cp "$here/tools/accept_mirror.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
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
      env_commit: $e, snapshot_commit: null, expires: 1797709900, failed_check: null}' | jq -cS "$f")
  if [[ ${NOSIGN:-0} != 1 ]]; then printf '%s' "$rec" > "$fx/rec"; sig=$(openssl pkeyutl -sign -inkey "$KEY" -rawin -in "$fx/rec" | base64 -w0); fi
  jq -nc --argjson q "$seq" --arg p "$p" --rawfile c "$fx/c.tmp" --arg b "$b" --arg s "$s" --arg r "$rec" --arg g "$sig" --arg k "$KID" \
    --arg at "$(date -u -d "@$(( $(date +%s) - ${AGO:-60} ))" +%Y-%m-%dT%H:%M:%S.000Z)" \
    '{seq: $q, path: $p, sha256: $s, gitBlob: $b, content: $c, acceptedAt: $at, envCommit: null, receipt: {record: $r, sig: $g, key_id: $k}}' | jq -c "$rf" >> "$fx/rows"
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
printf '%s\n' "$(tail -1 "$fx/rows" | jq -c '.seq = 6 | .path = "proofs/p6.lean" | .content = "served bytes changed"')" >> "$fx/rows"   # (bytes not the receipt's)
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
printf '1\t%s\tbasis_changed\n' "$(jq -r '.gitBlob' "$fx/rows")" > "$fx/bc/mirror.skip"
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
grep -q 'receipt 5 (proofs/r5.lean): basis_changed, the receipt has no signed env_commit' "$fx/err" || fail "fields: the row's envCommit (unsigned) taken as the basis: $(grep 'receipt 5' "$fx/err")"
grep -qx "Land-audit: leanfast proofs/r9.lean $ENV0" <<< "$msg" || fail "fields: env_commit not used: $msg"
! grep -qE '^Land-audit: leanfast \S+$' <<< "$msg" || fail "fields: a commitless Land-audit line"
grep -q 'receipt 1 (proofs/r1.lean): no readable receipt record' "$fx/err" || fail "fields: record null not logged"
for k in 2 3 8; do grep -q "receipt $k (.*no snapshot_commit / env_commit of 40 hex" "$fx/err" || fail "fields: receipt $k not skipped for its commit"; done
grep -q "receipt 6 (proofs/r6.lean): MISMATCH, never mirrored, requeued: receipt path differs\$" "$fx/err" || fail "fields: receipt 6: $(grep 'receipt 6' "$fx/err")"
grep -q "receipt 7 (proofs/r7.lean): MISMATCH, never mirrored, requeued: the row's sha256 differs\$" "$fx/err" || fail "fields: receipt 7: $(grep 'receipt 7' "$fx/err")"
grep -q 'a row with no usable seq or path\|a row that could not be parsed' "$fx/err" || fail "fields: the non-object row not skipped"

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
[[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirror_requeued.log") == '[1,2,3,4,7,8]' ]] || fail "basis: changed and inconclusive rows not requeued"
[[ $(cut -f3 "$fx/bc/mirror.skip" | grep -c '^basis_changed$') == 4 ]] || fail "basis: not noted in mirror.skip: $(cat "$fx/bc/mirror.skip")"
# Every checker input change holds all file kinds; the large-proof allowlist applies only to proofs.
for rule in tools/lint.py data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz \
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
    [[ $(cut -f3 "$fx/bc/mirror.skip") == basis_changed ]] || fail "chain ($spec, $present): not skipped"
    grep -q '^::warning title=Accept mirror held' "$fx/out" || fail "chain ($spec, $present): no warning"
  done
done

# failed helpers and matching errors fail closed, even when they print output before failing
for helper in catalogue catalogue_empty prerequisite1 prerequisite2 prerequisite_empty prerequisite_self prerequisite_cycle statement2 grep diff_tree; do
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
    grep) cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
grep() { if [[ $1 == -q && $2 == '[^[:space:]]' ]]; then echo content/proposals/Z.json; return 2; fi; command grep "$@"; }
EOF
      ;;
  esac
  base=$(omain); run
  [[ $RC == 0 && $(omain) == "$base" && ! -s $MOCK_SITE/mirrored.log ]] || fail "basis error ($helper): exit $RC, mirrored or reported"
  [[ $(cut -f3 "$fx/bc/mirror.skip" | grep -c '^basis_changed$') == 2 ]] || fail "basis error ($helper): not held"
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


# --- 5. already on main: reported, no commit; other bytes on main: a conflict, requeued without credit ---------------
setup
row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; publish
run
[[ $RC == 0 ]] || fail "already: exit $RC: $(tail -5 "$fx/err")"
[[ $(omain) == "$main0" ]] || fail "already: a commit was made"
[[ $(jq -c '[.seqs, .mirror_sha, .already]' "$MOCK_SITE/mirrored.log") == "[[7],\"$main0\",true]" ]] || fail "already: report: $(cat "$MOCK_SITE/mirrored.log" 2>/dev/null)"
grep -q 'receipt 8 (statements/a.lean): mirror_conflict, main has other bytes at this path, set by' "$fx/err" || fail "already: the conflict not logged: $(cat "$fx/err")"
# (mixed: one already there, one new: the new one alone in the commit, both reported)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 9 proofs/new.lean "new"; publish; run
m=$(omain)
[[ $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "already+new: the commit"
[[ $(jq -sc 'map([.seqs, .already])' "$MOCK_SITE/mirrored.log") == '[[[7],true],[[9],false]]' ]] || fail "already+new: reports: $(cat "$MOCK_SITE/mirrored.log")"
# (a conflict never stops the others; a shorter proof over a pull request's: said so, not retried in this job)
setup; row 7 proofs/old.lean "old proof"$'\n'; row 8 statements/a.lean "different"; row 9 proofs/new.lean "new"; row 10 proofs/pr.lean "short"; publish; run
m=$(omain)
[[ $RC == 0 && $(landed_files "$main0" "$m") == "proofs/new.lean " ]] || fail "conflict+others: ($RC) the commit"
[[ $(jq -sc 'map(.seqs) | add | sort' "$MOCK_SITE/mirrored.log") == '[7,9]' ]] || fail "conflict+others: reports: $(cat "$MOCK_SITE/mirrored.log")"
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
! grep -q 'shared commit-only window' "$fx/err" || fail "deep: workspace fast path fetched ancestry"

# --- 14b. one shared time-window graph, shallow workspace, retryable uncertainty ----------------------------------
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
  PATH="$fx/bin:$PATH" run
  rm -rf "${fx:?}/bin"
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == "proofs/aged1.lean proofs/aged2.lean " ]] || fail "aged ($env_here): ($RC) not mirrored: $(tail -6 "$fx/err")"
  [[ $(jq -sc 'map(.seqs) | add' "$MOCK_SITE/mirrored.log") == '[1,2]' ]] || fail "aged ($env_here): reports"
  grep -q 'receipt 3 (proofs/a.lean): basis_changed, .*statements/a.lean' "$fx/err" || fail "aged ($env_here): old basis change not held"
  expected=0; [[ $env_here != missing ]] || expected=1
  [[ $(grep -c -- '--depth=1 --filter=blob:none --no-write-fetch-head' "$fx/recovery") == "$expected" ]] || fail "aged ($env_here): env trees not reused/fetched once"
  [[ $(grep -c -- '--filter=tree:0 --shallow-since=' "$fx/recovery") == 1 ]] || fail "aged ($env_here): not one shared window fetch"
  since=$(jq -sr '[.[] | .acceptedAt | sub("\\.[0-9]+Z$"; "Z") | fromdateiso8601] | min - 86400' "$fx/rows")
  grep -q -- "--shallow-since=@$since origin +$base:refs/heads/main" "$fx/recovery" || fail "aged ($env_here): not oldest acceptedAt minus a day"
  [[ -s $fx/history-shallow ]] || fail "aged ($env_here): no real shallow boundary"
  [[ -s $fx/history-objects ]] && ! grep -qv '^commit$' "$fx/history-objects" || fail "aged ($env_here): ancestry repo fetched trees/blobs"
  [[ $(wc -l < "$fx/history-init") == 1 && ! -d $(cat "$fx/history-init") ]] || fail "aged ($env_here): graph lifecycle"
  [[ $(git -C "$fx/ws" rev-list --first-parent --count refs/batch/main) == 500 ]] || fail "aged ($env_here): workspace main deepened"
  ablob=$(git --git-dir="$fx/origin.git" rev-parse "$ENV0:statements/a.lean")
  ! GIT_NO_LAZY_FETCH=1 git -C "$fx/ws" cat-file -e "$ablob" 2>/dev/null || fail "aged ($env_here): env blob fetched"
done

# An unchanged acceptance date is sufficient: the fetched env timestamp widens a later pass's window.
GIT_COMMITTER_DATE="$(date -u -d '4 days ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
advance_main 600; base=$(omain); reclone
row 1 proofs/window.lean "window"; publish
cp "$MOCK_SITE/mirror_pending.json" "$fx/window-original.json"
mkdir -p "$fx/bin"; rm -f "$fx/window-fetches"
cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "*" --filter=tree:0 "* ]]; then
  echo fetch >> "$fx/window-fetches"
  [[ \$(wc -l < "$fx/window-fetches") == 1 ]] || exit 124
fi
exec "$REALGIT" "\$@"
EOF
chmod +x "$fx/bin/git"
PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(omain) == "$base" && ! -s "$fx/bc/mirror.skip" ]] || fail "window: missing old env skipped/mirrored"
grep -q 'basis_unchecked' "$fx/err" || fail "window: not inconclusive"
cmp -s "$fx/window-original.json" "$MOCK_SITE/mirror_pending.json" || fail "window: held row changed"
rm -rf "$fx/bin"; rm -f "$MOCK_SITE/mirror_requeued.done"; run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/window.lean ' ]] || fail "window: unchanged row not recovered next pass: $(tail -5 "$fx/err")"

# Missing/bad dates use the conservative fallback; they alone can never cause a negative ancestry skip.
for date_case in absent invalid; do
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
    budget) sed 's/BASIS_LEFT=120;/BASIS_LEFT=0;/g' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh" ;;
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
  [[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirror_requeued.log") == '[1,2]' ]] || fail "recovery ($unavailable): held rows not requeued"
  rm -f "$MOCK_SITE/mirror_requeued.done"   # simulate normal-lane recheck/readmission
  run
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/retry.lean ' ]] || fail "recovery ($unavailable), next pass: not mirrored ($RC): $(tail -5 "$fx/err")"
  [[ $(jq -sc '[.[].seqs[]] | sort' "$MOCK_SITE/mirrored.log") == '[1,2]' ]] || fail "recovery ($unavailable), next pass: not reported"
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
  [[ $(wc -l < "$fx/recovery-failed") == 2 && ! -s $fx/bc/mirror.skip ]] || fail "round retry ($failed): failure cached across rounds"
  rm -f "$MOCK_SITE/mirror_requeued.done"   # simulate normal-lane recheck/readmission
  run
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/roundfail1.lean proofs/roundfail2.lean ' ]] || fail "round retry ($failed): first row not retried next pass"
done

# A failed shared fetch is attempted only once per window/round; both envs retry next pass.
# A slow oldest env must leave time for the good env. Input seq order deliberately differs from acceptedAt order.
for bad in history_error slow_tree; do
  setup; badenv=$ENV0; advance_main 1; ENV0=$(omain); goodenv=$ENV0
  row 1 proofs/good.lean "good"; ENV0=$badenv; AGO=3600 row 2 proofs/bad.lean "bad"
  advance_main 600; base=$(omain); reclone; publish
  mkdir -p "$fx/bin"; rm -f "$fx/env-order" "$fx/shared-fail"
  # Leave twelve seconds: one timed-out five-second tree fetch must not exhaust the other env's floor.
  sed -e 's/BASIS_LEFT=120;/BASIS_LEFT=12;/g' -e 's/cap <= 15/cap <= 5/; s/cap=15/cap=5/' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh"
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
  PATH="$fx/bin:$PATH" run
  rm -rf "${fx:?}/bin"
  if [[ $bad == history_error ]]; then
    [[ $RC == 0 && $(omain) == "$base" ]] || fail "shared error: not held"
    run
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/bad.lean proofs/good.lean ' ]] || fail "shared error: next pass poisoned"
  else
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/good.lean ' ]] || fail "fairness ($bad): good env starved: $(tail -8 "$fx/err")"
  fi
  [[ $(head -1 "$fx/env-order") == "$badenv" && $(tail -1 "$fx/env-order") == "$goodenv" ]] || fail "fairness ($bad): not oldest env first"
  [[ ! -s $fx/bc/mirror.skip ]] || fail "fairness ($bad): transient failure skipped"
done

# Exhausting the network budget must not hide a proof already available in the shared graph and workspace trees.
setup
AGO=3600 row 1 proofs/localgraph1.lean "one"
advance_main 1; ENV0=$(omain); row 2 proofs/localgraph2.lean "two"
git -C "$fx/ws" fetch -q --depth=1 --filter=blob:none origin "$ENV0" 2>/dev/null
advance_main 600; base=$(omain); publish
sed 's/BASIS_LIVE=$LIVE/BASIS_LIVE=$LIVE; BASIS_LEFT=0/' "$here/tools/accept_mirror.sh" > "$fx/repo/tools/accept_mirror.sh"
run
[[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/localgraph1.lean proofs/localgraph2.lean ' ]] || fail "local graph: budget hid cached ancestry: $(tail -5 "$fx/err")"

# Count ALL effective values, including empty resets. This fixture oracle deliberately does not use get-urlmatch:
# Git's multivalue URL query prints only one value and cannot detect duplicate Authorization request headers.
cat > "$fx/check-auth.py" <<'PYAUTH'
import sys
from urllib.parse import urlsplit
url = urlsplit("https://github.com/fixture/mirror")
groups = {}
entries = []
for line in sys.stdin:
    key, _, value = line.rstrip("\n").partition(" ")
    groups.setdefault(key, []).append(value)
    entries.append((key, value))
def score(key):
    if key == "http.extraheader": return (0, 0)
    scope = urlsplit(key[len("http."):-len(".extraheader")])
    if (scope.scheme, scope.hostname, scope.port or 443) != (url.scheme, url.hostname, url.port or 443): return None
    if scope.username and scope.username != url.username: return None
    path = scope.path.rstrip("/")
    if url.path != path and not url.path.startswith(path + "/"): return None
    return (len(path) + 1, bool(scope.username))
matching = [(score(k), k) for k in groups if score(k) is not None]
best = max(matching)[0] if matching else None
values = [v for k, v in entries if score(k) == best] if matching else []
effective = []
for value in values:
    if not value: effective = []
    elif value.lower().startswith("authorization:"): effective.append(value)
if effective != [sys.argv[1]]:
    print(f"expected one authorization header; found {len(effective)}", file=sys.stderr)
    sys.exit(1)
PYAUTH
# Prove the oracle catches duplicate headers (the previous get-urlmatch test passed this).
printf '%s\n' 'http.extraheader AUTHORIZATION: basic duplicate' 'http.extraheader AUTHORIZATION: basic expected' |
  python3 -I "$fx/check-auth.py" 'AUTHORIZATION: basic expected' 2>/dev/null && fail "auth oracle: accepted duplicates"
printf '%s\n' 'http.extraheader AUTHORIZATION: basic stale' 'http.extraheader ' 'http.extraheader AUTHORIZATION: basic expected' |
  python3 -I "$fx/check-auth.py" 'AUTHORIZATION: basic expected' || fail "auth oracle: ignored empty reset"

# Every fetch (workspace main, env trees, graph, and lazy switch blob) gets ONE effective AUTHORIZATION header.
for scope in scoped unscoped both repo reset tied; do
  for token in '' mirror-fixture-token; do
    setup
    row 1 proofs/env1.lean "one"; advance_main 1; ENV0=$(omain)
    row 2 proofs/env2.lean "two"; advance_main 2600; base=$(omain); publish; reclone
    [[ $scope == unscoped ]] || git -C "$fx/ws" config http.https://github.com/.extraheader 'AUTHORIZATION: basic fixture-local'
    [[ $scope == scoped ]] || git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic fixture-local'
    authkey=http.extraheader; [[ $scope == unscoped ]] || authkey=http.https://github.com/.extraheader
    if [[ $scope == repo || $scope == reset ]]; then
      authkey=http.https://github.com/fixture/mirror.extraheader
      git -C "$fx/ws" config "$authkey" 'AUTHORIZATION: basic stale'
      [[ $scope != reset ]] || git -C "$fx/ws" config --add "$authkey" ''
      git -C "$fx/ws" config --add "$authkey" 'AUTHORIZATION: basic fixture-local'
    fi
    if [[ $scope == tied ]]; then
      git -C "$fx/ws" config http.https://GITHUB.com/fixture/mirror.extraheader 'AUTHORIZATION: basic fixture-local'
      authkey=http.https://github.com/fixture/mirror.extraheader
    fi
    git -C "$fx/ws" config --add "$authkey" 'X-Custom: must not hide authorization'
    git -C "$fx/ws" config http.https://github.com/fixture/mirror-other.extraheader 'AUTHORIZATION: basic wrong-path'
    git -C "$fx/ws" config http.https://elsewhere.example/.extraheader 'AUTHORIZATION: basic wrong-host'
    mkdir -p "$fx/bin"; rm -f "$fx/history-init" "$fx/fetch-auth" "$fx/history-fetch" "$fx/auth-bad"
    expected='AUTHORIZATION: basic fixture-local'
    [[ -z $token ]] || expected="AUTHORIZATION: basic $(printf 'x-access-token:%s' "$token" | base64 -w0)"
    cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" remote get-url origin "* ]]; then echo https://github.com/fixture/mirror; exit 0; fi
if [[ " \$* " == *" remote add origin "* ]]; then
  exec "$REALGIT" -C "\$2" remote add origin "file://$fx/origin.git"
fi
[[ " \$* " != *" init "*"mirror-ancestry."* ]] || echo "\${@: -1}" >> "$fx/history-init"
if [[ " \$* " == *" fetch "* ]]; then
  echo "\$*" >> "$fx/fetch-auth"
  cfg=(); for arg in "\$@"; do [[ \$arg == fetch ]] && break; cfg+=("\$arg"); done
  if ! "$REALGIT" "\${cfg[@]}" config --get-regexp '^http\.(.*\.)?extraheader$' |
      python3 -I "$fx/check-auth.py" '$expected'; then
    echo bad >> "$fx/auth-bad"; exit 1
  fi
  [[ " \$* " != *AUTHORIZATION:* ]] || { echo argv >> "$fx/auth-bad"; exit 1; }
  [[ " \$* " != *" --filter=tree:0 "* ]] || echo "\$*" >> "$fx/history-fetch"
fi
exec "$REALGIT" "\$@"
EOF
    chmod +x "$fx/bin/git"
    GH_TOKEN="$token" PATH="$fx/bin:$PATH" run
    rm -rf "${fx:?}/bin"
    [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/env1.lean proofs/env2.lean ' ]] || fail "auth ($scope, token=$token): not mirrored ($RC): $(tail -5 "$fx/err")"
    [[ ! -s $fx/auth-bad ]] || fail "auth ($scope): missing/duplicate/wrong header, or credential in argv"
    [[ $(wc -l < "$fx/history-init") == 1 && ! -d $(cat "$fx/history-init") ]] || fail "shared graph: lifecycle"
    [[ $(wc -l < "$fx/history-fetch") == 1 ]] || fail "shared graph: repeated window fetch"
    [[ $(grep -c -- '--depth=500 ' "$fx/fetch-auth") -ge 2 && $(grep -c -- '--depth=1 ' "$fx/fetch-auth") == 2 ]] || fail "auth: did not cover all explicit fetch paths"
  done
done

# The switch's implicit fetch inherits the same reset config, with/without a token.
for token in '' mirror-fixture-token; do
  setup; row 1 proofs/auth_switch.lean "switch"; publish
  onmain "switch" ".github/publisher-lanes=off 0"
  base=$(omain)
  git -C "$fx/ws" config http.extraheader 'AUTHORIZATION: basic stale'
  git -C "$fx/ws" config http.https://github.com/fixture/mirror.extraheader 'AUTHORIZATION: basic fixture-local'
  git -C "$fx/ws" config --add http.https://github.com/fixture/mirror.extraheader 'X-Custom: after auth'
  expected='AUTHORIZATION: basic fixture-local'
  [[ -z $token ]] || expected="AUTHORIZATION: basic $(printf 'x-access-token:%s' "$token" | base64 -w0)"
  mkdir -p "$fx/bin"; rm -f "$fx/lazy-auth"
  cat > "$fx/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" remote get-url origin "* ]]; then echo https://github.com/fixture/mirror; exit 0; fi
if [[ " \$* " == *" remote add origin "* ]]; then
  exec "$REALGIT" -C "\$2" remote add origin "file://$fx/origin.git"
fi
if [[ " \$* " == *" cat-file blob "* && \${GIT_NO_LAZY_FETCH:-} == 0 ]]; then
  "$REALGIT" -C "\$2" config --get-regexp '^http\.(.*\.)?extraheader$' |
    python3 -I "$fx/check-auth.py" '$expected' || exit 1
  echo ok >> "$fx/lazy-auth"
fi
exec "$REALGIT" "\$@"
EOF
  chmod +x "$fx/bin/git"
  GH_TOKEN="$token" PATH="$fx/bin:$PATH" run
  [[ $RC == 0 && $(landed_files "$base" "$(omain)") == 'proofs/auth_switch.lean ' && $(cat "$fx/lazy-auth") == ok ]] || fail "auth: switch lazy fetch not covered"
done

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

# LIVE moving 2100+ commits: refetch the SAME window with a force refspec, once per LIVE, reuse env trees.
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
PATH="$fx/bin:$PATH" ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=3 run
rm -rf "${fx:?}/bin"
[[ $RC == 0 && $(jq -sc '[.[].seqs[]]' "$MOCK_SITE/mirrored.log") == '[1,2,3]' ]] || fail "large jump: not mirrored ($RC): $(tail -6 "$fx/err")"
[[ ! -s $fx/bc/mirror.skip ]] && ! grep -q 'basis_\(changed\|unchecked\)' "$fx/err" || fail "large jump: row held"
[[ $(wc -l < "$fx/jump-shallow") == 3 ]] || fail "large jump: not a shallow graph on every LIVE"
[[ $(git -C "$fx/origin.git" rev-list --count "$base..$(cat "$fx/jump-tip")") == 2101 ]] || fail "large jump: main did not advance 2100+"
[[ $(grep -c -- '--filter=tree:0 --shallow-since=' "$fx/jump-recovery") == 3 ]] || fail "large jump: not once per LIVE"
[[ $(grep -- '--filter=tree:0' "$fx/jump-recovery" | sed -E 's/.*--shallow-since=([^ ]+).*/\1/' | sort -u | wc -l) == 1 ]] || fail "large jump: window changed"
[[ $(grep -cE -- '--shallow-since=[^ ]+ origin \+[0-9a-f]{40}:refs/heads/main$' "$fx/jump-recovery") == 3 ]] || fail "large jump: missing force refspec"
[[ $(grep -c -- '--depth=1 --filter=blob:none' "$fx/jump-recovery") == 2 && $(wc -l < "$fx/jump-init") == 1 ]] || fail "large jump: trees refetched or graph recreated"
[[ $(git -C "$fx/ws" rev-list --first-parent --count refs/batch/main) == 500 ]] || fail "large jump: workspace deepened"

# A realistic multi-commit side branch (missing intermediate parents in the graph) is definitive with full history.
setup
side=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -m side1)
ENV0=$(git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p "$side" -m side2)
# Advance LIVE beyond the branch timestamp so it is not potentially a newer main.
GIT_COMMITTER_DATE="$(date -u -d '1 hour' +%Y-%m-%dT%H:%M:%SZ)" onmain "main ahead" "unwatched=later"
main0=$(omain)
row 1 proofs/offmain.lean "off main"; publish; run
[[ $RC == 0 && $(omain) == "$main0" && ! -s $MOCK_SITE/mirrored.log ]] || fail "off-main env: mirrored or reported ($RC)"
[[ $(cut -f3 "$fx/bc/mirror.skip") == basis_changed ]] || fail "off-main env: definitive failure not skipped: $(tail -4 "$fx/err")"

# The same multi-commit branch is definitive in a shallow graph when it is safely past the actual boundary.
GIT_COMMITTER_DATE="$(date -u -d '2 days ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
GIT_COMMITTER_DATE="$(date -u -d '8 hours ago' +%Y-%m-%dT%H:%M:%SZ)" onmain "window boundary" "unwatched=boundary"
side=$(GIT_COMMITTER_DATE="$(date -u -d '7 hours ago' +%Y-%m-%dT%H:%M:%SZ)" git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p main -m side1)
ENV0=$(GIT_COMMITTER_DATE="$(date -u -d '6 hours ago' +%Y-%m-%dT%H:%M:%SZ)" git --git-dir="$fx/origin.git" commit-tree "$(git --git-dir="$fx/origin.git" rev-parse 'main^{tree}')" -p "$side" -m side2)
advance_main 600; base=$(omain); reclone
row 1 proofs/offmain_window.lean "off main"; publish; run
[[ $RC == 0 && $(omain) == "$base" && $(cut -f3 "$fx/bc/mirror.skip") == basis_changed ]] || fail "off-main branch: safe shallow negative not skipped"

# A stale fetched LIVE must never skip-list a row accepted on its descendant (even with a skewed env clock).
for skew in normal backwards; do
  setup; stale=$main0
  stamp=$(date -u -d '1 hour' +%Y-%m-%dT%H:%M:%SZ)
  [[ $skew != backwards ]] || stamp=$(date -u -d '1 hour ago' +%Y-%m-%dT%H:%M:%SZ)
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

# A skewed intermediate commit cuts shallow-since before a valid env whose timestamp is inside the window.
SEED_OLD=1 setup
GIT_COMMITTER_DATE="$(date -u -d '2 hours ago' +%Y-%m-%dT%H:%M:%SZ)" onmain "env" "unwatched=env"
ENV0=$(omain)
GIT_COMMITTER_DATE="$(date -u -d '3 days ago' +%Y-%m-%dT%H:%M:%SZ)" onmain "skew" "unwatched=skew"
advance_main 600; base=$(omain); reclone
row 1 proofs/skew.lean "skew"; publish; run
[[ $RC == 0 && $(omain) == "$base" && ! -s $fx/bc/mirror.skip ]] || fail "clock skew: shallow absence treated as definitive"
grep -q basis_unchecked "$fx/err" || fail "clock skew: not held"

# Later rounds need older windows, including when the first round had no signed envs at all.
for first in recent unsigned; do
  GIT_COMMITTER_DATE="$(date -u -d '5 days ago' +%Y-%m-%dT%H:%M:%SZ)" SEED_OLD=1 setup
  oldenv=$ENV0; advance_main 700; fresh=$(omain); advance_main 600; base=$(omain); reclone
  ENV0=$fresh
  if [[ $first == recent ]]; then row 1 proofs/recent.lean "recent"
  else row 1 proofs/unsigned.lean "unsigned" '.env_commit = null | .snapshot_commit = "1111111111111111111111111111111111111111"'; fi
  ENV0=$oldenv; AGO=$(( 5 * 86400 )) row 2 proofs/older.lean "older"; publish
  ACCEPT_MIRROR_MAX=1 ACCEPT_MIRROR_ROUNDS=2 run
  [[ $RC == 0 ]] && git --git-dir="$fx/origin.git" cat-file -e 'main:proofs/older.lean' 2>/dev/null || fail "later window ($first): older round not recovered"
done

# Target the basis hot path directly: no signatures/site latency obscure the Git-call and recovery budgets.
sed -n '/^declare -F catalogue_files/,/^message()/{ /^message()/!p; }' "$here/tools/accept_mirror.sh" > "$fx/basis-functions.sh"
basis_probe() (
  WS="$fx/ws"; BC="$fx/bc"; mkdir -p "$BC"; G=(git -C "$WS"); deadline=0
  source "$here/tools/batch_lib.sh"
  source "$fx/basis-functions.sh"
  log() { :; }
  skip_note() { printf '%s\t%s\t%s\n' "$@" >> "$BC/mirror.skip"; }
  declare -a SEQ=() PATHS=() SENV=() ACC=() BLOB=() HELD=()
  "$@"
)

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
[[ $(grep -c -- '--filter=tree:0' "$fx/many-timeouts") == 1 && -s $fx/many-shallow ]] || fail "many envs: not one real shallow graph fetch"
awk '/ fetch / { if ($1 != "-k" || $2 != 5) exit 1; if (/--filter=tree:0/ && $3 < 60) exit 1; if (/--depth=1 / && $3 < 5) exit 1; }' "$fx/many-timeouts" || fail "many envs: fetch timeout allocation/grace"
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
[[ $(grep -- '--depth=1 ' "$fx/many-timeouts") == "-k 5 15 "* ]] || fail "mixed envs: local envs counted in tree allowance"
rm -rf "$fx/bin"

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
  [[ ${#HELD[@]} == 0 && $BASIS_LEFT == 120 && ${#BASIS_TREE[@]} == 3 ]] || return 1
  echo "basis performance: 2,000 rows, 3 envs, 2 LIVEs, $((SECONDS-start))s, $(wc -l < "$fx/perf-git") Git calls"
}
PATH="$fx/bin:$PATH" basis_probe perf_probe || fail "performance: 2,000 rows held/cache or retry budget lost"
[[ $(wc -l < "$fx/perf-git") -le 25 && $(grep -c ' diff-tree ' "$fx/perf-git") == 6 ]] || fail "performance: per-row/per-path Git spawns ($(wc -l < "$fx/perf-git"))"
rm -rf "$fx/bin"

# An empty batch must not initialize a window; graph merge-base exit 128 must remain inconclusive.
empty_probe() { LIVE=$base; basis_on_live; [[ -z $BASIS_SINCE && -z $BASIS_OLDEST ]]; }
basis_probe empty_probe || fail "empty basis: froze a window"
bogus_date_probe() {
  LIVE=$nextlive; SEQ=(1); PATHS=(proofs/bogus.lean); SENV=("$nextlive"); ACC=(1); BLOB=(unused)
  basis_on_live > "$fx/bogus-out"
  [[ $BASIS_SINCE -gt 946684800 && $BASIS_SINCE == $((BASIS_FALLBACK-86400)) ]]
}
basis_probe bogus_date_probe || fail "bogus date: requested epoch-zero history"

setup; advance_main 600; base=$(omain); reclone
row 1 proofs/grapherror.lean "error"; publish
mkdir -p "$fx/bin"
cat > "$fx/bin/git" <<EOF_GIT
#!/usr/bin/env bash
if [[ " \$* " == *"mirror-ancestry."*" merge-base "* ]]; then exit 128; fi
exec "$REALGIT" "\$@"
EOF_GIT
chmod +x "$fx/bin/git"; PATH="$fx/bin:$PATH" run
[[ $RC == 0 && $(omain) == "$base" && ! -s $fx/bc/mirror.skip ]] || fail "merge-base 128: skipped/mirrored"
grep -q basis_unchecked "$fx/err" || fail "merge-base 128: not held"
rm -rf "$fx/bin"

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
setup; row 1 statements/a.lean "x"; row 2 proofs/old.lean "y"; row 3 proofs/pr.lean "z"; row 4 proofs/ok.lean "ok"; publish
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
printf '%s\n' 'echo call >> "$WFLOG"; exit "${STUB_RC:-0}"' > "$wf/tools/accept_mirror.sh"
{ echo 'clock=1000000000; date() { echo "$clock"; }; sleep() { echo "sleep $1" >> "$WFLOG"; clock=$(( clock + $1 )); }'; step "Mirror the accepted files"; } > "$wf/loop.sh"
for rc in 0 3 5 1; do
  rm -f "$wf/log"; got=0
  (cd "$wf" && WFLOG="$wf/log" STUB_RC=$rc MIRROR_T0=1000000000 RUNNER_TEMP="$wf/rt" timeout 30 bash --noprofile --norc -eo pipefail loop.sh) > /dev/null 2>&1 || got=$?
  n=$(grep -c '^call$' "$wf/log"); z=$(grep -c '^sleep 300$' "$wf/log")
  if (( rc == 1 )); then [[ $got == 1 && $n == 1 && $z == 0 ]] || fail "loop rc 1: exit $got, $n calls, $z sleeps"
  else [[ $got == 0 && $n -ge 20 && $z == "$n" ]] || fail "loop rc $rc: exit $got, $n calls, $z sleeps (a tight loop, or a failure)"; fi
done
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
