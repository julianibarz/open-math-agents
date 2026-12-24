#!/usr/bin/env bash
# Offline claim-start regression: real Git objects, refused Git, file-backed REST.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
trap 'if [[ ${KEEP_FIXTURE:-0} == 1 ]]; then echo "fixture: $T"; else rm -rf "$T"; fi' EXIT
export REST_CLAIM_FIXTURE=1 REPO=o/r GITHUB_TOKEN=ghs_job_fixture GH_TOKEN=ghp_personal_fixture
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z GIT_COMMITTER_DATE=2026-12-01T00:00:00Z
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=file
export REST_REAL_TIMEOUT=$(command -v timeout)
export REST_REAL_GIT=$(command -v git) REST_FIXTURE=$T SITE_OIDC=fixture SITE_MAIN_RETRY_SECONDS=0
export BATCH_MAP_REST_MAIN_BUDGET_DIR=$T/budget SITE_CLAIM_REST_MAIN_SECONDS=180
unset SITE_CLAIM_REST_FIRST_CALLS SITE_CLAIM_REST_FIRST SITE_CLAIM_REST_ACTIVE
unset SITE_CLAIM_REST_MAIN_LANES SITE_LANE_COUNT SITE_CLAIM_REST_SHARDS
unset BATCH_MAP_REST_MAIN_JOB SITE_CLAIM_REST_MAIN_BUDGET_DIR GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_NO_LAZY_FETCH BATCH_MAIN_REF SITE_CLAIM_REST_MAIN_JOB SITE_DEADLINE BATCH_PR_DEADLINE
fail() { echo "FAIL: $*" >&2; [[ ! -f $T/err ]] || tail -15 "$T/err" >&2; exit 1; }
g() { "$REST_REAL_GIT" -C "$T/src" "$@"; }
commit() { g add -A; g commit -qm "$1"; }
mkdir -p "$T/bin" "$T/src" "$T/repo/tools" "$T/repo/.github"
cp "$here/tools/api_objects.py" "$here/tools/batch_lib.sh" "$here/tools/site_batch.sh" "$T/repo/tools/"
cp "$here/.github/batch_map_rest_main.py" "$here/.github/site_claim_rest_objects.py" "$here/.github/site_claim_rest_main.py" "$T/repo/.github/"
cp "$here/tests/mock_site_claim_rest_main.py" "$T/bin/rest-curl"; chmod +x "$T/bin/rest-curl"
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
if [[ ${REST_PROBE_AUDIT:-0} == 1 ]]; then
  case " $* " in
    *' rev-parse '*|*' cat-file -e '*) echo "${GIT_NO_LAZY_FETCH:-0}|$*" >> "$REST_FIXTURE/probes" ;;
  esac
fi
case " $* " in
  *' index-pack --stdin '*)
    if [[ ${REST_DROP_PACK:-0} == 1 ]]; then cat > /dev/null; exit 0; fi ;;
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
cat > "$T/bin/timeout" <<'WRAP'
#!/usr/bin/env bash
if [[ ${REST_PROBE_AUDIT:-0} == 1 ]]; then
  args=("$@"); [[ $1 != -k ]] || args=("${args[@]:2}")
  echo "${args[0]}" >> "$REST_FIXTURE/timeouts"
fi
exec "$REST_REAL_TIMEOUT" "$@"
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
objects=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-list --objects --filter=blob:none --missing=print --no-object-names "$START") || die "incomplete commits"
[[ $objects != *'?'* ]] || die "incomplete trees"
if [[ ${REST_LAZY_READ:-0} == 1 ]]; then
  "${G[@]}" show "$START:proofs/new.lean" > "$BC/lazy-read" || die "lazy fetch unavailable"
fi
if [[ ${REST_LAZY_READ:-0} != 0 ]]; then
  _sob_fetch 1800000000 "$BC/shared-list" || die "shared batch list unavailable after import"
fi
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
"$REST_REAL_GIT" clone -q --filter=tree:0 --no-checkout "file://$T/src" "$T/tree-seed"
"$REST_REAL_GIT" -C "$T/tree-seed" sparse-checkout set tools statements .github
"$REST_REAL_GIT" -C "$T/tree-seed" checkout -q main
# Added then removed: history trees still needed by added_index, even though
# neither the statement nor its blob exists at the selected tip.
echo transient > "$T/src/statements/transient.lean"; commit transient; transient=$(g rev-parse HEAD)
rm "$T/src/statements/transient.lean"; echo newer > "$T/src/statements/new.lean"
echo unread > "$T/src/proofs/new.lean"; echo changed > "$T/src/tools/check"; commit tip
main=$(g rev-parse HEAD)
# The actual shared-list reader fetches the orphan commit without its blobs,
# then lazily reads meta/queue/paths after the claim's REST import.
list_meta=$(printf 'at 1800000000 count 1\n' | g hash-object -w --stdin)
list_queue=$(printf '101 alice 2026-12-01T00:00:00Z\n' | g hash-object -w --stdin)
list_paths=$(printf '101\tproofs/other.lean\n' | g hash-object -w --stdin)
list_tree=$(printf '100644 blob %s\tmeta\n100644 blob %s\tqueue\n100644 blob %s\tpaths\n' "$list_meta" "$list_queue" "$list_paths" | g mktree)
list_commit=$(printf 'shared batch list\n' | g commit-tree "$list_tree")
g update-ref refs/tags/oma-open-batches/list/1800000000 "$list_commit"
new() {
  rm -rf "$T/ws" "$T/bc" "$T/budget"; cp -a "$T/seed" "$T/ws"
  mkdir -p "$T/bc"; : > "$T/calls"; : > "$T/fetches"; : > "$T/walks"; echo '{}' > "$T/settings"
}
bounded_walks() {
  [[ $(g rev-list --count "$main") -gt 40 && $(wc -l < "$T/walks") -ge 1 ]] || fail 'history fixture/depth passes missing'
  # Only the delta is walked in production; 43 is this test's full-history check.
  ! grep -vxE '2|43' "$T/walks" || fail 'object walk included unexpected history'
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
REST_LAZY_READ=1 probe || fail 'REST did not resume the claim'
grep -qx unread "$T/bc/lazy-read" || fail 'missing blob not lazily fetched'
grep -qx "101 alice 2026-12-01T00:00:00Z" "$T/bc/shared-list" || fail 'shared list read'
bounded_walks
grep -qx "proceeded $main lazy=0" "$T/out" || fail 'unverified or wrong main'
[[ $(wc -l < "$T/fetches") == 3 ]] || fail 'not three Git tries'
grep -qxE '[0-9:]+ main read over REST in [0-9]+s after 3 refused Git tries' "$T/err" || fail 'REST timing'
[[ $(grep -c 'main read over REST\|main fetched by Git\|main fetch: Git' "$T/err") == 1 ]] || fail 'duplicate timing'
grep -q 'starting main fetch' "$T/err" || fail 'missing first start'
grep -q $'statements/transient.lean\t' "$T/bc/additions" || fail 'missing historical first addition'
[[ $("$REST_REAL_GIT" -C "$T/ws" rev-parse origin/main) == "$base" ]] || fail 'origin/main moved'
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" show "$main:tools/check" | grep -qx changed || fail 'checkout blob absent'
! grep -q "git/blobs/$(g rev-parse "$main:proofs/new.lean")" "$T/calls" || fail 'excluded proof fetched'
# Two synthetic workloads with ~1.4 total commits per first-parent commit:
# tree reuse, and changing trees on every first-parent step. Side commits and
# their merge have the same tree, as when a branch is merged unchanged.
make_gap() {
  python3 - "$base" "$1" "$2" <<'PYGAP' | g fast-import --quiet --force
import sys
base, count, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3]
main, side = base, None
for i in range(count):
    is_side = i % 7 in (0, 3) and i + 1 < count
    branch = 'side' if is_side else 'main'
    body = f"gap {i}\n"
    mark = f":{i+1}"
    print(f"commit refs/heads/{branch}\nmark {mark}\ncommitter t <t@t> 1796083200 +0000\ndata {len(body)}\n{body}", end="")
    print(f"from {main}")
    if not is_side and side:
        print(f"merge {side}")
    if mode == 'distinct':
        # Merge commits copy their side parent's tree.
        data = f"gap {i-1 if side and not is_side else i}\n"
        print(f"M 100644 inline proofs/nested/new.lean\ndata {len(data)}\n{data}", end="")
    print()
    if is_side:
        side = mark
    else:
        main, side = mark, None
print("done")
PYGAP
}
for workload in reuse distinct; do
  for gap in ${SITE_REST_TEST_GAPS-300 1000 3000}; do
    make_gap "$gap" "$workload"; gap_head=$(g rev-parse main)
    fp=$(g rev-list --first-parent --count "$base..$gap_head")
    new
    if [[ $workload == reuse && $gap == 300 ]]; then
      # Reproduce GitHub's 250-total compare limit across explicit pages.
      python3 - "$T" "$base" "$gap_head" <<'PY'
import json, subprocess, sys
from pathlib import Path
root = Path(sys.argv[1]); have, head = sys.argv[2:]
for page, expected in ((1, 100), (2, 100), (3, 50), (4, 0)):
    subprocess.run([str(root/'bin/rest-curl'), '-q', '--dump-header', str(root/'cap-headers'),
                    '--output', str(root/'cap-body'), '-K', '-',
                    f'https://api.github.com/repos/o/r/compare/{have}...{head}?per_page=100&page={page}'],
                   input='Authorization: Bearer ghs_job_fixture', text=True, check=True)
    response = json.loads((root/'cap-body').read_text())
    assert response['total_commits'] == 300 and len(response['commits']) == expected
PY
      : > "$T/calls"
    fi
    if [[ $workload == reuse ]]; then
      probe || fail "$gap $workload complete import"
      grep -qx "proceeded $gap_head lazy=0" "$T/out" || fail 'gap tip or lazy state'
      GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" merge-base --is-ancestor "$base" "$gap_head" || fail 'compare ancestry'
      [[ $(grep -c '^compare/' "$T/calls") == 1 ]] || fail 'more than one compare call'
      grep -qx "compare/$base...$gap_head?per_page=1" "$T/calls" || fail 'compare metadata size'
      [[ $(grep -c '^commits?' "$T/calls") == $(( (gap + 99) / 100 )) ]] || fail 'commit list pages'
      grep -q "commit cap=$gap" "$T/err" || fail 'commit cap did not follow observed gap'
      [[ $(GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" rev-list --count "$base..$gap_head") == "$gap" ]] || fail 'full merge DAG missing'
      [[ ! -e $T/ws/.git/oma-site-claim-rest-main/imports && ! -e $T/ws/.git/oma-site-claim-rest-main/repair ]] || fail 'history modes retained'
      result=COMPLETE
    else
      if probe; then fail "$gap $workload bypassed budget"; fi
      grep -q 'import call lower bound' "$T/err" || fail 'missing import budget explanation'
      ! grep -q 'recursive=1' "$T/calls" || fail 'infeasible import spent recursive tree calls'
      ! GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" cat-file -e "$gap_head^{commit}" 2>/dev/null || fail 'failed import leaked commits'
      ! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'failed import published ref'
      result=FAILED
    fi
    calls=$(wc -l < "$T/calls" | tr -d ' ')
    trees=$(grep -c '^git/trees/' "$T/calls" || :)
    echo "gap=$gap first_parent=$fp workload=$workload calls=$calls trees=$trees result=$result"
    if [[ $workload == distinct && $gap == 1000 ]]; then
      new
      if SITE_CLAIM_REST_FIRST_CALLS=9999 probe; then fail '1000 distinct exceeded hard 60 first allowance'; fi
      ! grep -q 'recursive=1' "$T/calls" || fail 'hard cap preflight spent tree burst'
      grep -q 'calls=.*\/60;' "$T/err" || fail 'first allowance was not clamped at 60'
      echo "gap=1000 first_parent=$fp workload=distinct first_cap=60 calls=$(wc -l < "$T/calls" | tr -d ' ') trees=$(grep -c '^git/trees/' "$T/calls") result=FAILED"
    fi
    if [[ $workload == reuse && $gap == 300 ]]; then
      g reset -q --hard "$gap_head"
      for i in 1 2 3; do echo "$i" > "$T/src/statements/delta.lean"; commit delta; done
      : > "$T/calls"
      probe || fail 'later delta import'
      [[ $(grep -c '^compare/' "$T/calls") == 1 ]] || fail 'later claim walked old gap'
      grep -q 'history: 3 commits in 1 compare + 1 list calls; commit cap=3' "$T/err" || fail 'later compare delta'
      grep -q 'first=False' "$T/err" || fail 'later allowance renewed'
    fi
    if [[ $workload == reuse && $gap == 9000 ]]; then
      new
      # Consuming the first opportunity leaves the normal 40-call pass limit.
      python3 -I "$T/repo/.github/site_claim_rest_main.py" --claim-first > /dev/null
      if probe; then fail '9000 later claim exceeded 40 calls'; fi
      [[ $(grep -c '^compare/' "$T/calls") == 1 ]] || fail 'normal pass admission cap'
      grep -q 'import call lower bound' "$T/err" || fail 'normal pass admission reason'
      echo "gap=9000 workload=reuse later_claim calls=$(wc -l < "$T/calls" | tr -d ' ') result=FAILED"
    fi
    g reset -q --hard "$main"
  done
done
# Realistic sparse-clone shape: every new main commit changes proofs, so every
# root is distinct. Measure a small gap and the default allowance boundary.
for gap in 10 55 56; do
  python3 - "$base" "$gap" <<'PY' | g fast-import --quiet --force
import sys
previous, count = sys.argv[1], int(sys.argv[2])
for i in range(count):
    mark = f':{i+1}'; body = f'proof change {i}\n'
    print(f'commit refs/heads/main\nmark {mark}\ncommitter t <t@t> 1796083200 +0000\ndata {len(body)}\n{body}', end='')
    print(f'from {previous}\nM 100644 inline proofs/nested/new.lean\ndata {len(body)}\n{body}')
    previous = mark
print('done')
PY
  churn_head=$(g rev-parse main)
  [[ $(g log --format=%T "$base..$churn_head" | sort -u | wc -l) == "$gap" ]] || fail 'proof roots not distinct'
  new
  if (( gap <= 55 )); then
    probe || fail "proof-changing gap $gap did not complete"
    [[ $(wc -l < "$T/calls") == $(( gap + 5 )) ]] || fail 'proof-changing call estimate'
    [[ $(GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" rev-list --count "$base..$churn_head") == "$gap" ]] || fail 'proof-changing delta missing'
    result=COMPLETE
  else
    if probe; then fail '56 proof-changing roots bypassed 60-call cap'; fi
    grep -q 'import call lower bound' "$T/err" || fail 'proof-changing budget explanation'
    ! grep -q 'recursive=1' "$T/calls" || fail 'proof-changing refusal spent tree burst'
    ! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'proof-changing refusal published ref'
    result=FAILED
  fi
  echo "gap=$gap workload=every-commit-changes-proofs calls=$(wc -l < "$T/calls" | tr -d ' ') result=$result"
done
g reset -q --hard "$main"
# A merge whose first parent is have, with an older side branch crossing the
# page boundary. have and baseline ancestors precede pending delta rows.
# The side branch ends at have^5, which must be proved an ancestor locally.
fork=$(g rev-parse "$base~5")
python3 - "$base" "$fork" <<'PY' | g fast-import --quiet --force
import sys
base, previous = sys.argv[1:]
for i in range(105):
    mark = f':{i+1}'
    body = f'old side {i}\n'
    print(f'commit refs/heads/old-side\nmark {mark}\ncommitter t <t@t> 1796083100 +0000\ndata {len(body)}\n{body}', end='')
    print(f'from {previous}\n')
    previous = mark
body = 'merge older side\n'
print(f'commit refs/heads/main\ncommitter t <t@t> 1796083400 +0000\ndata {len(body)}\n{body}', end='')
print(f'from {base}\nmerge {previous}\n\ndone')
PY
old_side=$(g rev-parse old-side); merge_head=$(g rev-parse main)
[[ $(g rev-list --date-order "$merge_head" | sed -n '2p') == "$base" ]] || fail 'have-before-side fixture order'
new; probe || fail 'merge side after have not imported'
[[ $(grep -c '^commits?' "$T/calls") == 2 ]] || fail 'merge side did not cross pages'
[[ $(GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" rev-list --count "$base..$merge_head") == 106 ]] || fail 'merge side commits missing'
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" cat-file -e "$old_side^{commit}" || fail 'second parent absent'
# Existing objects outside have's ancestry must still count in the delta.
new; "$REST_REAL_GIT" -C "$T/ws" fetch -q --no-tags origin old-side
probe || fail 'locally cached side incorrectly excluded'
for settings in '{"changed_list_page":true}' '{"duplicate_list":true}' '{"truncated_list":true}' \
    '{"reordered_list":true}' "{\"missing_list_commit\":\"$old_side\"}"; do
  new; printf '%s\n' "$settings" > "$T/settings"
  if probe; then fail "accepted broken merge list: $settings"; fi
  ! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'broken merge list published ref'
  ! GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" cat-file -e "$merge_head^{commit}" 2>/dev/null || fail 'broken merge list leaked commits'
done
g reset -q --hard "$main"
# Forged recursive descendants, duplicate entries, commits and compare parents
# are rejected before any object or ref is exposed in the fetch checkout.
make_gap 7 distinct; gap_head=$(g rev-parse main)
for corruption in bad_recursive omit_subtree duplicate_tree bad_commit; do
  new; printf '{"%s":true}\n' "$corruption" > "$T/settings"
  if probe; then fail "accepted $corruption"; fi
  ! GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" cat-file -e "$gap_head^{commit}" 2>/dev/null || fail 'forged import leaked'
done
g reset -q --hard "$main"
# Observed gap sizes set the commit cap, with a separate absolute safety bound.
# Invalid ahead/count metadata is rejected before paging or tree bursts.
for settings in '{"compare_total":20001,"compare_ahead":20001}' '{"compare_total":2,"compare_ahead":3}' \
    '{"compare_status":"diverged"}' '{"compare_base":"0000000000000000000000000000000000000000"}' \
    '{"compare_total":1,"compare_ahead":1}' '{"compare_total":3,"compare_ahead":3}'; do
  new; printf '%s\n' "$settings" > "$T/settings"
  if probe; then fail 'invalid compare count accepted'; fi
  [[ $(grep -c '^compare/' "$T/calls") == 1 ]] || fail 'invalid count spent extra compare pages'
  ! grep -q 'recursive=1' "$T/calls" || fail 'invalid count spent tree burst'
  ! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'invalid count published ref'
done
# A later claim with only 40 calls refuses an excessive page count immediately.
new; printf '{"compare_total":9000,"compare_ahead":9000}\n' > "$T/settings"
python3 -I "$T/repo/.github/site_claim_rest_main.py" --claim-first > /dev/null
if probe; then fail 'later claim ignored compare page allowance'; fi
[[ $(grep -c '^compare/' "$T/calls") == 1 ]] || fail 'later claim spent infeasible compare pages'
grep -q 'import call lower bound' "$T/err" || fail 'later claim admission reason'
# Restore the ordinary small import for push tests below.
new; probe || fail 'small import after gap tests'
# The production parent guard plus an exact-tip lease implements a checked
# fast-forward. A lease alone is not an ancestry proof.
tree=$("$REST_REAL_GIT" -C "$T/ws" rev-parse "$main^{tree}")
c=$(printf 'claim landing\n' | "$REST_REAL_GIT" -C "$T/ws" commit-tree "$tree" -p "$main")
wrong=$(printf 'wrong parent\n' | "$REST_REAL_GIT" -C "$T/ws" commit-tree "$tree" -p "$base")
parent_guard=$(sed -n '/^    \[\[ \$(GIT_NO_LAZY_FETCH=1.*unexpected landing parent/p' "$here/tools/site_batch.sh")
[[ -n $parent_guard ]] || fail 'landing parent guard missing'
if ( source "$here/tools/batch_lib.sh"; G=("$REST_REAL_GIT" -C "$T/ws"); C=$wrong; LIVE=$main; die() { exit 1; }; eval "$parent_guard" ); then fail 'wrong landing parent passed'; fi
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" push -q origin --force-with-lease="refs/heads/main:$main" "$c:refs/heads/main" || fail 'checked FF push failed'
g reset -q --hard "$c"; echo race > "$T/src/race"; commit race
other=$(printf 'another landing\n' | "$REST_REAL_GIT" -C "$T/ws" commit-tree "$tree" -p "$c")
if GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" push -q origin --force-with-lease="refs/heads/main:$c" "$other:refs/heads/main" 2> "$T/push.err"; then fail 'stale push forced main'; fi
grep -q 'rejected' "$T/push.err" || fail 'no FF refusal'
g reset -q --hard "$main"
# Ordinary clones remain fully connected too, including blobs deleted in history.
g reset -q --hard "$base"; "$REST_REAL_GIT" clone -q --no-local "$T/src" "$T/full-seed"; g reset -q --hard "$main"
new; rm -rf "$T/ws"; cp -a "$T/full-seed" "$T/ws"
probe || fail 'full clone recovery'
bounded_walks
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" fsck --full --no-reflogs > "$T/fsck.log" 2>&1 || fail 'full clone left missing objects'
# Retry after an interruption left all delta objects in staging, including
# a historical blob deleted before the tip. The transfer manifest must still
# include it; staging availability is not destination completeness.
new; rm -rf "$T/ws"; cp -a "$T/full-seed" "$T/ws"
stage="$T/ws/.git/oma-site-claim-rest-main/read.git"
"$REST_REAL_GIT" init -q --bare "$stage"
cp -a "$T/src/.git/objects/." "$stage/objects/"
probe || fail 'full clone staged retry'
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" cat-file -e "$transient:statements/transient.lean" || fail 'staged historical blob omitted'
GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" fsck --full --no-reflogs > "$T/fsck.log" 2>&1 || fail 'staged retry published incomplete history'
# A successful pack-process exit is insufficient: check the receiving object
# store before CAS, even when index-pack failed to install any object.
new
if REST_DROP_PACK=1 probe; then fail 'destination missing objects accepted'; fi
grep -q 'claim objects incomplete' "$T/err" || fail 'destination verification skipped'
! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'incomplete destination published ref'
# A tree:0 baseline can lack old first-parent trees even for a tiny new gap.
# The availability probe must prevent cached or partial history conclusions.
new; rm -rf "$T/ws"; cp -a "$T/tree-seed" "$T/ws"
if probe; then fail 'tree-less anchor accepted'; fi
grep -q 'no complete local main' "$T/err" || fail 'missing baseline trees reason'
# A failed earlier pass may have left complete trees only in the staging store.
# Those cannot certify the anchor excluded from the receiving clone's delta.
new; rm -rf "$T/ws"; cp -a "$T/tree-seed" "$T/ws"
stage="$T/ws/.git/oma-site-claim-rest-main/read.git"
"$REST_REAL_GIT" init -q --bare "$stage"
cp -a "$T/seed/.git/objects/." "$stage/objects/"
if probe; then fail 'staging-only anchor trees accepted'; fi
grep -q 'no complete local main' "$T/err" || fail 'staging-only anchor reason'
new; rm -rf "$T/ws"; cp -a "$T/tree-seed" "$T/ws"
# Run startup only: Git's success is authoritative, even if old partial-clone
# history was already incomplete. The claim path must not re-walk old trees.
python3 - "$T/repo/tools/probe.sh" "$T/repo/tools/startup.sh" <<'PYHEALTHY'
from pathlib import Path
import sys
s = Path(sys.argv[1]).read_text()
Path(sys.argv[2]).write_text(s[:s.index('START=$("${G[@]}"')])
PYHEALTHY
WS="$T/ws" BC="$T/bc" FAIL_GIT_TRIES=0 bash "$T/repo/tools/startup.sh" > "$T/out" 2> "$T/err" || fail 'healthy Git startup'
[[ ! -s $T/calls && ! -s $T/walks ]] || fail 'healthy Git walked history or called REST'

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
    '{"missing_list_parent":true}' '{"bad_list_parent":true}' '{"bad_blob":true}' "{\"bad_tree\":\"$(g rev-parse "$transient^{tree}")\"}"; do
  new; printf '%s\n' "$settings" > "$T/settings"
  if probe; then fail "bad REST accepted: $settings"; fi
  grep -qE 'main fetch: Git 3 tries \([0-9]+s\), REST refused: .+' "$T/err" || fail 'missing failure timing'
  ! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'failed read moved claim ref'
  ! GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" cat-file -e "$main^{commit}" 2>/dev/null || fail 'partial commit leaked into WS'
done
new; if SITE_CLAIM_REST_FIRST_CALLS=1 probe; then fail 'ignored call cap'; fi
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
new; rc=0; SITE_DEADLINE=$(( $(date +%s) - 1 )) probe || rc=$?
[[ $rc == 1 && ! -s $T/calls && ! -s $T/fetches ]] || fail 'expired deadline fell through to OFF fetches'
new; before=$(date +%s)
if SITE_DEADLINE=$(( before + 9 )) REST_STALL=20 probe; then fail 'stalled REST accepted'; fi
(( $(date +%s) - before <= 9 )) || fail 'REST ran past the claim deadline'
grep -qE 'REST refused: (reader exited 124|rate headers unread|window call/time cap)' "$T/err" || fail 'REST timeout diagnostic'
# Fresh remote OFF overrides a local ON before any parent-history calls.
new; printf off > "$T/src/.github/site-claim-rest-main"; commit disabled
if probe; then fail 'remote OFF ignored'; fi
! grep -q '^commits?\|^compare/' "$T/calls" || fail 'OFF read history'
probe && fail 'latched OFF resumed'
[[ $(grep -c '^git/ref/heads/main' "$T/calls") == 1 ]] || fail 'OFF not latched'
g reset -q --hard "$main"
# A job-identified GH_TOKEN is usable; arbitrary GH_TOKEN remains ignored.
new; SITE_CLAIM_REST_MAIN_JOB=1 GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture probe || fail 'Actions token bridge'
new; BATCH_MAP_REST_MAIN_JOB=1 GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture probe || fail 'shared Actions token bridge'
# Slot ref isolation under the same startup path.
new; BATCH_MAIN_REF=refs/batch/main-s1 probe || fail 'slot startup'
[[ $("$REST_REAL_GIT" -C "$T/ws" rev-parse refs/batch/main-s1) == "$main" ]] || fail 'slot ref'
! "$REST_REAL_GIT" -C "$T/ws" rev-parse --verify refs/batch/main > /dev/null 2>&1 || fail 'shared ref moved'
# Overlapping slots publish only complete graphs in their own refs. The second
# importer reuses the first one's complete objects, even while the map fetches.
new; mkdir -p "$T/bc0" "$T/bc1"
WS="$T/ws" BC="$T/bc0" BATCH_MAIN_REF=refs/batch/main-s0 bash "$T/repo/tools/probe.sh" > "$T/slot0.out" 2> "$T/slot0.err" & p0=$!
WS="$T/ws" BC="$T/bc1" BATCH_MAIN_REF=refs/batch/main-s1 bash "$T/repo/tools/probe.sh" > "$T/slot1.out" 2> "$T/slot1.err" & p1=$!
wait "$p0" || { cat "$T/slot0.err"; fail 'overlapping slot 0'; }
wait "$p1" || { cat "$T/slot1.err"; fail 'overlapping slot 1'; }
for slot in 0 1; do
  [[ $("$REST_REAL_GIT" -C "$T/ws" rev-parse "refs/batch/main-s$slot") == "$main" ]] || fail 'overlap slot tip'
done
[[ $(grep -c '^compare/' "$T/calls") == 1 ]] || fail 'overlap refetched history'
[[ $(grep -h -c 'first=True' "$T/slot0.err" "$T/slot1.err" | awk '{n+=$1} END{print n}') == 1 ]] || fail 'overlap first allowance reused'
# A map fetch winning the same-ref race cannot be overwritten by the importer.
new; printf '{"race_fetch":true}\n' > "$T/settings"
if probe; then fail 'CAS race accepted'; fi
[[ $("$REST_REAL_GIT" -C "$T/ws" rev-parse refs/batch/main) == "$main" ]] || fail 'map fetch lost'
! GIT_NO_LAZY_FETCH=1 "$REST_REAL_GIT" -C "$T/ws" rev-list --objects --filter=blob:none --missing=print "$main" | grep -q '^?' || fail 'map race exposed missing trees'
# Exercise the actual publisher/outbox probes with lazy fetching enabled in the
# caller. Missing commits go through explicit fetches; every probe is local.
new
publisher=$(printf 'publisher\n' | g commit-tree "$(g rev-parse "$main^{tree}")" -p "$main")
g update-ref refs/heads/publisher "$publisher"
(
  source "$here/tools/batch_lib.sh"
  eval "$(sed -n '/^lu_cap() {/,/^}/p' "$here/tools/site_batch.sh")"
  eval "$(sed -n '/^lu_fetch() {/,/^}/p' "$here/tools/site_batch.sh")"
  eval "$(sed -n '/^lane_commit_readable() {/,/^}/p' "$here/tools/site_batch.sh")"
  export REST_PROBE_AUDIT=1
  WS="$T/ws"; BC="$T/bc"; G=(git -C "$WS"); SITE_CLAIM_REST_ACTIVE=1
  land_until=$(( $(date +%s) + 20 )); deadline=$(( $(date +%s) + 7 ))
  lane_commit_readable "$publisher" || fail 'bounded publisher commit fetch'
  outbox_commit_readable "$publisher" || fail 'local outbox probe'
  [[ -s $T/probes && -s $T/timeouts ]] || fail 'probe audit missing'
  ! grep -v '^1|' "$T/probes" || fail 'probe permitted lazy fetch'
  awk '$1 < 1 || $1 > 6 {bad=1} END{exit bad}' "$T/timeouts" || fail 'probe/fetch exceeded remaining deadline'
  : > "$T/timeouts"; deadline=$(( $(date +%s) - 1 ))
  if lane_commit_readable 0000000000000000000000000000000000000001; then fail 'expired publisher probe succeeded'; fi
  [[ ! -s $T/timeouts ]] || fail 'expired deadline invoked git'
)
# Focused deadline checks use shell mocks and the actual production functions.
(
set -euo pipefail
source "$here/tools/batch_lib.sh"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export SITE_CLAIM_REST_ACTIVE=1
G=(git); MAIN_REF=refs/batch/main; ROOT=$T; WS=$T; BC=$T; REPO=o/r
SITE_MAIN_FETCH_SECONDS=300
SITE_MAIN_RETRY_SECONDS=0
log() { :; }
python3() { printf '0\n'; }
timeout() {
  [[ $1 != -k ]] || shift 2
  echo "$1" >> "$T/timeouts"
  shift; "$@"
}
git() {
  printf '%s|%s\n' "${GIT_NO_LAZY_FETCH:-0}" "$*" >> "$T/git"
  case " $* " in
    *' cat-file -e '*) return 1 ;;
    *' cat-file blob '*) printf 'blob bytes\n' ;;
    *' rev-parse '*) printf 'unchanged\n' ;;
    *' hash-object '*) printf '%s\n' "$oid" ;;
    *' fetch '*) [[ ${FAIL_FETCH:-0} == 0 ]] || { echo 'fatal: HTTP 429 (fixture)' >&2; return 1; } ;;
  esac
}
gh() { printf 'blob bytes\n'; }
site_claim_main_fetch
! grep -q 'rev-list' "$T/git"
grep -q '^1|fetch .*--recurse-submodules=no' "$T/git"
# ON keeps this base's refusal backoff without spending real time in the test.
sleep() { printf '%s\n' "$1" >> "$T/sleeps"; }
FAIL_FETCH=1; SITE_MAIN_RETRY_SECONDS=10
if site_claim_main_fetch; then fail 'refused startup fetch succeeded'; fi
[[ $(wc -l < "$T/sleeps") == 2 ]]
awk 'NR == 1 && ($1 < 60 || $1 > 90) {bad=1} NR == 2 && ($1 < 120 || $1 > 180) {bad=1} END {exit bad}' "$T/sleeps"
grep -q 'HTTP 429' "$BC.main.err"
unset -f sleep
FAIL_FETCH=0; SITE_MAIN_RETRY_SECONDS=0
: > "$T/git"; : > "$T/timeouts"
SITE_DEADLINE=$(( $(date +%s) + 7 ))
[[ $(site_claim_read_blob 60 "$WS" oid) == 'blob bytes' ]]
! grep -q '^0|' "$T/git"
grep -q 'fetch .*--no-write-fetch-head --recurse-submodules=no origin oid' "$T/git"
awk '$1 > 6 { exit 1 }' "$T/timeouts"
SITE_DEADLINE=$(( $(date +%s) - 1 ))
: > "$T/git"
! site_claim_read_blob 60 "$WS" oid
[[ ! -s $T/git ]]
SITE_DEADLINE=$(( $(date +%s) + 7 )); land_until=0; LIVE=unchanged
main_tips() { MAIN_TIPS=(); }
eval "$(sed -n '/^lu_fetch() {/,/^}/p' "$here/tools/site_batch.sh")"
LAND_REFUSED=2; LAND_WAITED=180; FAIL_FETCH=1
if lu_fetch; then fail 'refused landing fetch succeeded'; fi
[[ $LAND_REFUSED == 2 && $LAND_WAITED == 180 ]]
grep -q 'HTTP 429' "$BC.main.err"
FAIL_FETCH=0
lu_fetch
[[ $LAND_REFUSED == 0 && $LAND_WAITED == 0 ]]
eval "$(sed -n '/^retip() {/,/^}/p' "$here/tools/site_batch.sh")"
: > "$T/git"; : > "$T/timeouts"
retip
grep -q '^1|fetch .*--recurse-submodules=no' "$T/git"
awk '$1 > 6 { exit 1 }' "$T/timeouts"
: > "$T/timeouts"
oid=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
FAIL_FETCH=1
[[ $(review_blob commit "$oid") == 'blob bytes' ]]
awk '$1 > 6 { exit 1 }' "$T/timeouts"
SITE_DEADLINE=$(( $(date +%s) - 1 )); : > "$T/timeouts"
! review_blob commit "$oid"
[[ ! -s $T/timeouts ]]
echo 'healthy fetch, sparse blob deadline, retip and review REST deadline: PASS'

)
echo 'site claim REST main: all checks passed'
