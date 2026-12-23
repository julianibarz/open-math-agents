#!/usr/bin/env bash
# Offline claim-start regression: real Git objects, refused Git, file-backed REST.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
trap 'if [[ ${KEEP_FIXTURE:-0} == 1 ]]; then echo "fixture: $T"; else rm -rf "$T"; fi' EXIT
export REPO=o/r GITHUB_TOKEN=ghs_job_fixture GH_TOKEN=ghp_personal_fixture
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z GIT_COMMITTER_DATE=2026-12-01T00:00:00Z
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
export REST_REAL_GIT=$(command -v git) REST_FIXTURE=$T SITE_OIDC=fixture SITE_MAIN_RETRY_SECONDS=0
export SITE_CLAIM_REST_MAIN_BUDGET_DIR=$T/budget SITE_CLAIM_REST_MAIN_SECONDS=45
unset GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_NO_LAZY_FETCH BATCH_MAIN_REF SITE_CLAIM_REST_MAIN_JOB SITE_DEADLINE BATCH_PR_DEADLINE
fail() { echo "FAIL: $*" >&2; [[ ! -f $T/err ]] || tail -15 "$T/err" >&2; exit 1; }
g() { "$REST_REAL_GIT" -C "$T/src" "$@"; }
commit() { g add -A; g commit -qm "$1"; }
mkdir -p "$T/bin" "$T/src" "$T/repo/tools" "$T/repo/.github"
cp "$here/tools/batch_lib.sh" "$T/repo/tools/"
cp "$here/.github/batch_map_rest_main.py" "$here/.github/site_claim_rest_objects.py" "$T/repo/.github/"
cp "$here/tests/mock_batch_map_rest_main.py" "$T/bin/rest-curl"; chmod +x "$T/bin/rest-curl"
cat > "$T/bin/curl" <<'WRAP'
#!/usr/bin/env bash
if [[ ${1:-} == -q ]]; then
  [[ ${REST_STALL:-0} == 0 ]] || sleep "$REST_STALL"
  exec "$REST_FIXTURE/bin/rest-curl" "$@"
fi
if [[ " $* " == *' --data-binary '* ]]; then
  exec python3 "$REST_FIXTURE/queue.py" "$@"
fi
printf '{"live":true,"counts":{"queued":10000}}\n'
WRAP
cat > "$T/queue.py" <<'PY'
import json, os, sys
from pathlib import Path
args=sys.argv[1:]; request=json.load(sys.stdin)
assert request['action']=='claim', request['action']
Path(os.environ['REST_FIXTURE'], 'claim-sent').write_text(request['main'])
Path(args[args.index('-o')+1]).write_text('{"files":[]}')
print('200', end='')
PY
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
case " $* " in
  *' rev-list --objects '*)
    # Count commits actually emitted by each object walk, including depth passes.
    walk=$(mktemp)
    "$REST_REAL_GIT" "$@" > "$walk" || { rc=$?; rm -f "$walk"; exit "$rc"; }
    "$REST_REAL_GIT" -C "$REST_FIXTURE/src" cat-file --batch-check='%(objecttype)' < "$walk" |
      grep -c '^commit$' >> "$REST_FIXTURE/walks"
    cat "$walk"; rm -f "$walk"; exit 0 ;;
  *' fetch '*'+refs/heads/main:'*)
    echo "$*" >> "$REST_FIXTURE/fetches"
    [[ " $* " == *' --refmap= '* ]] || exit 99
    if (( $(wc -l < "$REST_FIXTURE/fetches") <= ${FAIL_GIT_TRIES:-99} )); then
      echo 'fatal: HTTP 429 (fixture)' >&2; exit 128
    fi ;;
  *'http:'*|*'https:'*) echo 'network forbidden' >&2; exit 99 ;;
esac
exec "$REST_REAL_GIT" "$@"
WRAP
chmod +x "$T/bin/"*; export PATH="$T/bin:$PATH"
# Run the actual startup and added_index; stop before unrelated site APIs. The
# full script's check/landing path is covered by test_site_batch.sh separately.
python3 - "$here/tools/site_batch.sh" "$T/repo/tools/probe.sh" <<'PY'
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
s=s[:s.index("# --- the site's index of main")]
s+='''
START=$("${G[@]}" rev-parse "$MAIN_REF")
idx=$(added_index) || die "first-parent trees incomplete"
cat "$idx" > "$BC/additions"
GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree -r "$START" > "$BC/tree"
printf 'proceeded %s lazy=%s\\n' "$START" "${GIT_NO_LAZY_FETCH:-0}"
'''
Path(sys.argv[2]).write_text(s)
PY
g init -q -b main; g config uploadpack.allowFilter true; g config receive.denyCurrentBranch ignore
mkdir -p "$T/src/.github" "$T/src/statements" "$T/src/tools" "$T/src/proofs"
printf 'on\n' > "$T/src/.github/site-claim-rest-main"
echo old > "$T/src/statements/old.lean"; echo base > "$T/src/README"; echo tool > "$T/src/tools/check"
echo excluded > "$T/src/proofs/excluded.lean"; commit base
# A substantial local history must not be re-walked on each missing-tree pass.
for (( i = 0; i < 40; i++ )); do echo "$i" > "$T/src/README"; commit "old $i"; done
base=$(g rev-parse HEAD)
"$REST_REAL_GIT" clone -q --filter=blob:none --no-checkout "file://$T/src" "$T/seed"
"$REST_REAL_GIT" -C "$T/seed" sparse-checkout set tools statements .github
"$REST_REAL_GIT" -C "$T/seed" checkout -q main
# Added then removed: history trees still needed by added_index, even though
# neither the statement nor its blob exists at the selected tip.
echo transient > "$T/src/statements/transient.lean"; commit transient; transient=$(g rev-parse HEAD)
rm "$T/src/statements/transient.lean"; echo newer > "$T/src/statements/new.lean"
echo unread > "$T/src/proofs/new.lean"; echo changed > "$T/src/tools/check"; commit tip
main=$(g rev-parse HEAD)
new() {
  rm -rf "$T/ws" "$T/bc" "$T/budget"; cp -a "$T/seed" "$T/ws"
  mkdir -p "$T/bc"; : > "$T/calls"; : > "$T/fetches"; : > "$T/walks"; echo '{}' > "$T/settings"
}
bounded_walks() {
  [[ $(g rev-list --count "$main") -gt 40 && $(wc -l < "$T/walks") -ge 2 ]] || fail 'history fixture/depth passes missing'
  [[ -s $T/walks ]] && ! grep -vx 2 "$T/walks" || fail 'object walk included local history'
}
terminal_failure() {
  [[ $(grep -cxE '[0-9]{2}:[0-9]{2}:[0-9]{2} cannot fetch main' "$T/err") == 1 ]] || fail 'terminal failure line changed'
  tail -1 "$T/err" | grep -qxE '[0-9]{2}:[0-9]{2}:[0-9]{2} cannot fetch main' || fail 'terminal failure line is not last'
  if [[ -s $T/calls ]] || grep -q 'starting main fetch' "$T/err"; then
    tail -2 "$T/err" | head -1 | grep -qxE '[0-9]{2}:[0-9]{2}:[0-9]{2} main fetch: Git [0-9]+ tries \([0-9]+s\), REST refused: .+' || fail 'failure detail is not a separate preceding line'
  fi
}
probe() {
  local rc=0
  WS="$T/ws" BC="$T/bc" bash "$T/repo/tools/probe.sh" > "$T/out" 2> "$T/err" || rc=$?
  if (( rc )); then terminal_failure; fi
  return "$rc"
}
new
probe || fail 'REST did not resume the claim'
bounded_walks
grep -qx "proceeded $main lazy=1" "$T/out" || fail 'unverified or wrong main'
[[ $(wc -l < "$T/fetches") == 3 ]] || fail 'not three Git tries'
grep -qxE '[0-9:]+ main read over REST in [0-9]+s after 3 refused Git tries' "$T/err" || fail 'REST timing'
[[ $(grep -c 'main read over REST\|main fetched by Git\|main fetch: Git' "$T/err") == 1 ]] || fail 'duplicate timing'
grep -q 'starting main fetch' "$T/err" || fail 'missing first start'
grep -q $'statements/transient.lean\t' "$T/bc/additions" || fail 'missing historical first addition'
[[ $("$REST_REAL_GIT" -C "$T/ws" rev-parse origin/main) == "$base" ]] || fail 'origin/main moved'
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" show "$main:tools/check" | grep -qx changed || fail 'checkout blob absent'
! grep -q "git/blobs/$(g rev-parse "$main:proofs/new.lean")" "$T/calls" || fail 'excluded proof fetched'
# A normal push on a REST main is accepted while current, then rejects a race.
tree=$("$REST_REAL_GIT" -C "$T/ws" rev-parse "$main^{tree}")
c=$(printf 'claim landing\n' | "$REST_REAL_GIT" -C "$T/ws" commit-tree "$tree" -p "$main")
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" push -q origin "$c:refs/heads/main" || fail 'normal FF push failed'
g reset -q --hard "$c"; echo race > "$T/src/race"; commit race
other=$(printf 'another landing\n' | "$REST_REAL_GIT" -C "$T/ws" commit-tree "$tree" -p "$c")
if GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" push -q origin "$other:refs/heads/main" 2> "$T/push.err"; then fail 'stale push forced main'; fi
grep -q 'rejected' "$T/push.err" || fail 'no FF refusal'
g reset -q --hard "$main"
# Ordinary clones remain fully connected too, including blobs deleted in history.
g reset -q --hard "$base"; "$REST_REAL_GIT" clone -q --no-local "$T/src" "$T/full-seed"; g reset -q --hard "$main"
new; rm -rf "$T/ws"; cp -a "$T/full-seed" "$T/ws"
probe || fail 'full clone recovery'
bounded_walks
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" fsck --full --no-reflogs > "$T/fsck.log" 2>&1 || fail 'full clone left missing objects'
# The complete site_batch script must actually send a claim naming the REST tip.
new; cp "$here/tools/site_batch.sh" "$T/repo/tools/site_batch.sh"
WS="$T/ws" BC="$T/bc" SITE_MAIN_SYNC=0 bash "$T/repo/tools/site_batch.sh" > "$T/out" 2> "$T/err" || fail 'full claim startup'
[[ $(cat "$T/claim-sent") == "$main" ]] || fail 'claim request did not name verified main'
# Final startup failures use the same terminal line in the complete script.
new; printf '{"status":429}\n' > "$T/settings"; rm -f "$T/claim-sent"
if WS="$T/ws" BC="$T/bc" SITE_MAIN_SYNC=0 bash "$T/repo/tools/site_batch.sh" > "$T/out" 2> "$T/err"; then fail 'full failed startup continued'; fi
terminal_failure
[[ ! -e $T/claim-sent ]] || fail 'claim sent after failed fetch'
# Git succeeds on its third try: no REST call, one timing line.
new; FAIL_GIT_TRIES=2 probe || fail 'third Git try'
[[ ! -s $T/calls ]] && grep -qE 'main fetched by Git in [0-9]+s \(try 3\)' "$T/err" || fail 'Git path timing or unexpected REST'
# Every non-exact switch is OFF, and leaves the old terminal message unchanged.
for mode in absent off extra blanks crlf; do
  new
  case $mode in
    absent) rm "$T/src/.github/site-claim-rest-main" ;;
    off) printf off > "$T/src/.github/site-claim-rest-main" ;;
    extra) printf 'on extra\n' > "$T/src/.github/site-claim-rest-main" ;;
    blanks) printf 'on\n\n' > "$T/src/.github/site-claim-rest-main" ;;
    crlf) printf 'on\r\n' > "$T/src/.github/site-claim-rest-main" ;;
  esac
  commit "$mode"
  "$REST_REAL_GIT" -C "$T/ws" fetch -q origin '+refs/heads/main:refs/batch/main'
  if probe; then fail "OFF continued ($mode)"; fi
  [[ ! -s $T/calls && $(wc -l < "$T/fetches") == 3 ]] || fail "OFF tried REST ($mode)"
  grep -qxE '[0-9:]+ cannot fetch main' "$T/err" || fail "OFF terminal changed ($mode)"
  ! grep -q 'first claim\|main fetched by\|REST' "$T/err" || fail "OFF logs changed ($mode)"
  g reset -q --hard "$main"
done
# No trailing newline is ON too.
g checkout -q -b no-newline "$base"; printf on > "$T/src/.github/site-claim-rest-main"; commit on
nn=$(g rev-parse HEAD); new
"$REST_REAL_GIT" -C "$T/ws" fetch -q origin "$nn:refs/batch/main"
g update-ref refs/heads/main "$nn"; probe || fail 'on without newline'
g checkout -q main; g reset -q --hard "$main"
# Corrupt/partial REST data, outage, missing ancestry and budgets fail closed:
# no claim ref, no unverified commit installed in the fetch clone.
for settings in '{"status":429}' '{"remaining":199}' '{"bad_commit":true}' '{"bad_tree":true}' '{"truncated":true}' '{"bad_list":true}' \
    '{"missing_list_parent":true}' '{"bad_blob":true}' "{\"bad_tree\":\"$(g rev-parse "$transient^{tree}")\"}"; do
  new; printf '%s\n' "$settings" > "$T/settings"
  if probe; then fail "bad REST accepted: $settings"; fi
  grep -qE 'main fetch: Git 3 tries \([0-9]+s\), REST refused: .+' "$T/err" || fail 'missing failure timing'
  ! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'failed read moved claim ref'
  ! GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" cat-file -e "$main^{commit}" 2>/dev/null || fail 'partial commit leaked into WS'
done
new; if SITE_CLAIM_REST_MAIN_CALLS=1 probe; then fail 'ignored call cap'; fi
grep -q 'REST refused: window call/time cap' "$T/err" || fail 'call cap reason'
new; "$REST_REAL_GIT" -C "$T/ws" fetch -q origin '+refs/heads/main:refs/batch/main'
g reset -q --hard "$base"
if probe; then fail 'REST moved main backwards'; fi
[[ $("$REST_REAL_GIT" -C "$T/ws" rev-parse refs/batch/main) == "$main" ]] || fail 'newer local main overwritten'
g reset -q --hard "$main"
new; printf '%s\n' "$base" > "$T/ws/.git/shallow"
if probe; then fail 'shallow ancestry accepted'; fi
[[ ! -s $T/calls ]] && grep -q 'REST refused: shallow main ancestry' "$T/err" || fail 'shallow history was not refused before API calls'
new; if GITHUB_TOKEN=ghp_personal_fixture probe; then fail 'PAT accepted'; fi
[[ ! -s $T/calls ]] && grep -q 'REST refused: lane token unavailable' "$T/err" || fail 'PAT was used'
new; rc=0; SITE_DEADLINE=$(( $(date +%s) + 4 )) probe || rc=$?
[[ $rc == 1 && ! -s $T/calls && ! -s $T/fetches ]] &&
  grep -qE 'main fetch: Git 0 tries \([0-9]+s\), REST refused: deadline' "$T/err" || fail 'deadline did not stop before fetch'
new; before=$(date +%s)
if SITE_DEADLINE=$(( before + 9 )) REST_STALL=20 probe; then fail 'stalled REST accepted'; fi
(( $(date +%s) - before <= 9 )) || fail 'REST ran past the claim deadline'
grep -q 'REST refused: reader exited 124' "$T/err" || fail 'REST timeout diagnostic'
# Fresh remote OFF overrides a local ON before any parent-history calls.
new; printf off > "$T/src/.github/site-claim-rest-main"; commit disabled
if probe; then fail 'remote OFF ignored'; fi
! grep -q '^commits?\|^compare/' "$T/calls" || fail 'OFF read history'
probe && fail 'latched OFF resumed'
[[ $(grep -c '^git/ref/heads/main' "$T/calls") == 1 ]] || fail 'OFF not latched'
g reset -q --hard "$main"
# A job-identified GH_TOKEN is usable; arbitrary GH_TOKEN remains ignored.
new; SITE_CLAIM_REST_MAIN_JOB=1 GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture probe || fail 'Actions token bridge'
# Slot ref isolation under the same startup path.
new; BATCH_MAIN_REF=refs/batch/main-s1 probe || fail 'slot startup'
[[ $("$REST_REAL_GIT" -C "$T/ws" rev-parse refs/batch/main-s1) == "$main" ]] || fail 'slot ref'
! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'shared ref moved'
echo 'site claim REST main: all checks passed'
