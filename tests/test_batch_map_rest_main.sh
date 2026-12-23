#!/usr/bin/env bash
# Offline BUILD 6: file-backed curl, local Git only; no sockets or GitHub access.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export REPO=o/r GITHUB_TOKEN=ghs_job_fixture GH_TOKEN=ghp_personal_fixture
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE=2026-12-01T00:00:00Z
export GIT_COMMITTER_DATE=$GIT_AUTHOR_DATE
export BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_RETRY_SLEEP=0 BATCH_MAP_REST=0 BATCH_HEADS_SHARE=0
export BATCH_MAP_REST_MAIN_SECONDS=30 REST_FIXTURE=$T REST_REAL_GIT=$(command -v git)
export BATCH_MAP_REST_MAIN_BUDGET_DIR=$T/budget
export RUNNER_NAME=fixture-runner
unset BATCH_MAIN_REF GIT_NO_LAZY_FETCH GIT_ALTERNATE_OBJECT_DIRECTORIES LANES_REST ROOT BATCH_MAP_REST_MAIN_JOB SHARD
fail() { echo "FAIL: $*" >&2; exit 1; }
g() { "$REST_REAL_GIT" -C "$T/src" "$@"; }
commit() { g add -A; g commit -qm "$1"; }
mkdir -p "$T/bin" "$T/src"
cp "$here/tests/mock_batch_map_rest_main.py" "$T/bin/curl"; chmod +x "$T/bin/curl"
cat > "$T/bin/git" <<'WRAP'
#!/usr/bin/env bash
case " $* " in
  *https:*|*http:*) echo 'unexpected network git' >&2; exit 99 ;;
  *' fetch '*'+refs/heads/main:'*)
    echo "$*" >> "$REST_FIXTURE/fetches"
    if [[ ${MAIN_FAIL:-0} == 1 ]]; then
      [[ ${MAIN_EXPIRE:-0} != 1 ]] || touch "$REST_FIXTURE/expired"
      if [[ -n ${MOVE_MAIN:-} ]]; then "$REST_REAL_GIT" -C "$2" update-ref refs/batch/main "$MOVE_MAIN"; fi
      echo 'fatal: HTTP 429 (fixture)' >&2; exit 128
    fi ;;
  *' fetch '*refs/pull/104/head*|*' fetch '*refs/pull/105/head*) echo 'fatal: head unavailable (fixture)' >&2; exit 128 ;;
esac
exec "$REST_REAL_GIT" "$@"
WRAP
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"
echo '{}' > "$T/settings"
g init -q -b main
mkdir -p "$T/src/.github" "$T/src/files"
printf 'on\n' > "$T/src/.github/batch-map-rest-main"
echo old > "$T/src/files/old"; echo base > "$T/src/README"; commit base
base=$(g rev-parse HEAD)
"$REST_REAL_GIT" clone -q --no-local "$T/src" "$T/seed"
git -C "$T/seed" config core.quotePath false
export ROOT=$T/seed   # the job's own main checkout, independent of its cached WS
g checkout -qb p101; echo taken > "$T/src/files/taken"; commit taken; taken=$(g rev-parse HEAD)
echo own > "$T/src/files/own"; commit own; h101=$(g rev-parse HEAD)
g checkout -q main; g merge -q --no-ff -m land "$taken"; mid=$(g rev-parse HEAD)
g checkout -qb p102; g mv files/old files/renamed; echo changed > "$T/src/files/renamed"
echo unicode > "$T/src/files/é"; commit rename; h102=$(g rev-parse HEAD)
g checkout -qb side "$base"; echo side > "$T/src/files/side"; commit side; side=$(g rev-parse HEAD)
mkdir -p "$T/src/proofs"; echo big > "$T/src/proofs/unread"
echo two > "$T/src/files/two"; commit two; h105=$(g rev-parse HEAD)
g checkout -q main; g merge -q --no-ff -m side side
# This main and the side branch are absent from the batch heads and the seed clone.
echo latest > "$T/src/README"; echo newer > "$T/src/proofs/unread"; echo control > "$T/src/.github/readme"; commit latest; main=$(g rev-parse HEAD)
g checkout -q --orphan unrelated; g rm -qrf .; echo orphan > "$T/src/orphan"; commit orphan; h103=$(g rev-parse HEAD)
g checkout -qb p104 "$base"; echo missing > "$T/src/files/missing"; commit missing; h104=$(g rev-parse HEAD)
g checkout -q main
for n in 101 102 103 104 105; do var=h$n; g update-ref "refs/pull/$n/head" "${!var}"; done
printf '101 alice 2026-12-01T00:00:00Z\n102 bob 2026-12-02T00:00:00Z\n103 carol 2026-12-03T00:00:00Z\n104 dave 2026-12-04T00:00:00Z\n105 erin 2026-12-05T00:00:00Z\n' > "$T/q"
source "$here/tools/batch_lib.sh"
new() {
  cp -a "$T/seed" "$T/$1"; mkdir -p "$T/$1.keep" "$T/$1.out"
  # One stale cache entry: main has taken the head's first commit since it was made.
  (WS=$T/src; _open_map_entry "$T/$1.keep" "$h101" "$base" "$(g diff --name-only --no-renames "$base" "$h101")")
}
map() {
  local label=$1
  rm -rf "$T/budget"   # production hourly persistence is tested explicitly below
  (export WS=$T/$label BATCH_MAP_KEEP=$T/$label.keep; [[ -z ${MAP_LIB:-} ]] || source "$MAP_LIB"; build_open_paths "$T/q" "$T/$label.out/map" "${MAP_NEED:-}") > "$T/$label.stdout" 2> "$T/$label.stderr"
}

new git; MAIN_FAIL=0 map git || fail "Git map: $(cat "$T/git.stderr")"
: > "$T/calls"
new rest; MAIN_FAIL=1 map rest || fail "REST map: $(cat "$T/rest.stderr")"
diff -ru "$T/git.out" "$T/rest.out" || fail 'Git/REST map bytes differ'
for h in "$h101" "$h102" "$h105"; do cmp "$T/git.keep/$h" "$T/rest.keep/$h" || fail 'cache entry differs'; done
[[ $(cut -f1 "$T/rest.out/map" | LC_ALL=C sort | xargs) == 'files/old files/own files/renamed files/é' ]] || fail 'stale cache survived or paths lost'
[[ $(cat "$T/rest.out/map.nohead") == 103 && $(cat "$T/rest.out/map.missing") == 104 ]] || fail 'unrelated/unread classification'
[[ $(open_unread_firsts "$T/rest.out/map" "$T/q") == '104 dave 0' ]] || fail 'filing order'
[[ $(open_unread_firsts "$T/rest.out/map" "$T/q") == "$(open_unread_firsts "$T/git.out/map" "$T/q")" ]] || fail 'filing order differs'
! grep -q 'main could not be fetched' "$T/rest.stderr" || fail 'whole map unread'
[[ $(cat "$T/rest.out/map.main") == "$main" ]] || fail 'map not pinned'
store=$T/rest/.git/oma-map-rest-main/read.git
[[ $(git -C "$store" rev-parse refs/oma/main-rest) == "$main" ]] || fail 'REST ref'
WS=$T/git BATCH_MAIN_REF=$main _open_map_valid "$T/git.keep" "$T/git.out/map.heads" > "$T/git.valid"
WS=$store BATCH_MAIN_REF=$main _open_map_valid "$T/rest.keep" "$T/rest.out/map.heads" > "$T/rest.valid"
cmp "$T/git.valid" "$T/rest.valid" || fail 'cache-validity answers differ'
for ref in refs/batch/main refs/oma/main-git refs/oma/main-rest; do
  ! git -C "$T/rest" rev-parse --verify "$ref" > /dev/null 2>&1 || fail "source ref written: $ref"
done
! GIT_NO_LAZY_FETCH=1 git -C "$T/rest" cat-file -e "$main" 2>/dev/null || fail 'REST main in Git store'
[[ ! -e $T/rest/.git/objects/info/alternates ]] || fail 'reverse alternate'
! grep -q 'main-rest\|negotiation-tip=[0-9a-f]' "$T/fetches" || fail 'REST fetch negotiation'
# Reuse and revalidate identical entries with both main transports.
MAIN_FAIL=0 map git || fail 'warm Git map'; MAIN_FAIL=1 map rest || fail 'warm REST map'
diff -ru "$T/git.out" "$T/rest.out" || fail 'warm map bytes differ'
grep -q '3 heads from the kept file lists' "$T/rest.stderr" || fail 'cache validity against REST main'
# Only main's tip root and .github may be fetched, never proofs or a history tree.
root_tree=$(g rev-parse "$main^{tree}"); github_tree=$(g rev-parse "$main:.github")
while IFS= read -r call; do
  case $call in
    git/trees/*) [[ $call == "git/trees/$root_tree?" || $call == "git/trees/$github_tree?" ]] || fail "history/subtree fetch: $call" ;;
  esac
done < "$T/calls"
[[ $(grep -c "^git/trees/$root_tree?" "$T/calls") == 1 && $(grep -c "^git/trees/$github_tree?" "$T/calls") == 1 ]] || fail 'tip controls did not use one tree call per level'
! GIT_NO_LAZY_FETCH=1 git -C "$store" cat-file -e "$main:proofs" 2>/dev/null || fail 'main proofs tree downloaded'
! GIT_NO_LAZY_FETCH=1 git -C "$store" cat-file -e "$h105^{tree}" 2>/dev/null || fail 'history tree downloaded'
! GIT_NO_LAZY_FETCH=1 git -C "$T/rest" cat-file -e "$h105" 2>/dev/null || fail 'REST-only head promoted'
[[ -f $T/rest.keep/$h105 && $(sed -n '1p' "$T/rest.keep/$h105") == "oma-open-map 3 $h105 0 0" ]] || fail 'contained REST-only head not empty'
echo "same-SHA equality: $main; all map files, cache entries, warm cache, unread filing order identical"
# Exercise the actual batch_pr callers that retain a good map or mark all unread.
eval "$(sed -n '/^    keep_last_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
eval "$(sed -n '/^    no_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
BC=$T/caller
for suffix in '' .missing .nohead .heads .main; do cp "$T/rest.out/map$suffix" "$BC.open-paths.good$suffix"; done
cp "$T/q" "$BC.queue"; cp "$T/q" "$BC.open-paths.good.queue"
cp "$T/rest.out/map.heads" "$BC.open-paths.heads"; : > "$BC.open-paths.unheard"
keep_last_map || fail 'caller lost good map'
[[ $(cat "$BC.open-paths.main") == "$main" ]] || fail 'caller lost pinned main'
no_map || fail 'caller no_map'
[[ ! -e $BC.open-paths.main && $(open_unread_firsts "$BC.open-paths" "$T/q") == '101 alice 102' ]] || fail 'caller no_map semantics'
# Moved shared head: recheck must use the pinned map main, not a missing/older Git ref.
g checkout -qb moved "$mid"; echo rechecked > "$T/src/files/rechecked"; commit rechecked; moved=$(g rev-parse HEAD)
g update-ref refs/pull/102/head "$moved"; g checkout -q main
for label in git rest; do
  printf '102\t%s\n' "$h102" > "$T/$label.out/map.tagged"
  WS=$T/$label open_blocker_first "$T/$label.out/map" files/rechecked 102 > "$T/$label.answer" || fail 'shared recheck unread'
done
cmp "$T/git.answer" "$T/rest.answer" || fail 'shared recheck differs'
[[ $(cat "$T/rest.answer") == 102 ]] || fail 'shared recheck answer'
g update-ref refs/pull/102/head "$h102"
# Main X contains p; Y deletes p; a repush on Y restores X's exact bytes.
# The map pin stays X, but both directions must choose the newest of pin and Git main.
g checkout -qb freshness "$main"; echo original > "$T/src/files/p"; commit X; x=$(g rev-parse HEAD)
g rm -q files/p; commit Y; y=$(g rev-parse HEAD)
echo original > "$T/src/files/p"; commit restore; restored=$(g rev-parse HEAD)
g update-ref refs/pull/102/head "$restored"; g checkout -q main
new recheck; git -C "$T/recheck" fetch -q origin refs/pull/102/head
for direction in git pin; do
  if [[ $direction == git ]]; then latest=$y; pinned=$x; else latest=$x; pinned=$y; fi
  git -C "$T/recheck" update-ref refs/batch/main "$latest"
  printf '%s\n' "$pinned" > "$T/recheck.out/map.main"
  printf '102\t%s\n' "$h102" > "$T/recheck.out/map.tagged"
  printf '102\t%s\tls\n' "$restored" > "$T/recheck.out/map.recheck"
  WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || fail "fresh recheck ($direction) missed restored file"
done
# Divergence and missing ancestry hold instead of answering an empty diff.
for pinned in "$h101" 0000000000000000000000000000000000000001; do
  printf '%s\n' "$pinned" > "$T/recheck.out/map.main"
  git -C "$T/recheck" fetch -q origin refs/pull/101/head
  rc=0; WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || rc=$?
  [[ $rc == 2 && $(cat "$T/answer") == 102 ]] || fail 'uncertain recheck did not hold'
done
# Killed read-store initialization must not replace the working clone's object view.
incomplete=$T/recheck/.git/oma-map-rest-main/read.git
mkdir -p "$incomplete"; git -C "$incomplete" init -q --bare --template=
printf '%s\n' "$x" > "$T/recheck.out/map.main"
git -C "$T/recheck" update-ref refs/batch/main "$y"
WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || fail 'half-initialized read store selected'
# A ready marker without the matching alternates file is insufficient too.
printf '%s\n' "$T/recheck/.git/objects" > "$incomplete/oma-ready"
WS=$T/recheck open_blocker_first "$T/recheck.out/map" files/p 102 > "$T/answer" || fail 'unmatched read-store marker selected'
# Exercise the actual site reuse function, including cleanup of a stale destination pin.
eval "$(sed -n '/^reuse_open_paths() {/,/^}/p' "$here/tools/site_batch.sh")"
log() { :; }
BC=$T/site; mkdir -p "$BC"
cp "$T/recheck.out/map.main" "$T/rest.out/map.main"
: > "$T/rest.out/map.partial"; rm "$T/rest.out/map.partial"
SITE_MAP_REUSE_SECONDS=60 OPEN_FROM_LOOP=1 BATCH_OPEN_PATHS=$T/rest.out/map BATCH_OPEN_PATHS_AT=$(date +%s)
printf 'stale\n' > "$BC/open-paths.main"
reuse_open_paths || fail 'site reuse failed'
cmp "$T/rest.out/map.main" "$BC/open-paths.main" || fail 'site reuse lost main'
rm "$T/rest.out/map.main"
reuse_open_paths || fail 'legacy site reuse failed'
[[ ! -e $BC/open-paths.main ]] || fail 'site retained a stale destination pin'
printf '102\t%s\tls\n' "$restored" > "$BC/open-paths.recheck"
rc=0; WS=$T/recheck open_blocker_first "$BC/open-paths" files/p 102 > "$T/answer" || rc=$?
[[ $rc == 0 && $(cat "$T/answer") == 102 ]] || fail 'unpinned site reuse did not recheck Git main'
printf '%s\n' "$main" > "$T/rest.out/map.main"
g update-ref refs/pull/102/head "$h102"
echo 'fresh rechecks: newest Git/pin in either direction; divergent/unread history holds; site pin and initialization preserved'
# Ref moved during the failed main fetch: only a compatible, older main is accepted.
new moved; git -C "$T/moved" update-ref refs/batch/main "$base"
# Use an already-local different commit as the moved value.
git -C "$T/moved" fetch -q origin refs/pull/101/head
MAIN_FAIL=1 MOVE_MAIN=$taken map moved || fail 'main moved during fetch'
[[ $(git -C "$T/moved" rev-parse refs/batch/main) == "$taken" ]] || fail 'moved Git ref overwritten'
# Entire queue readable (unrelated head holds nothing): no blanket unread hold.
cp "$T/q" "$T/q.full"; head -n 3 "$T/q.full" > "$T/q"
new allread; MAIN_FAIL=1 map allread || fail 'pass unread'
[[ -s $T/allread.out/map && ! -s $T/allread.out/map.missing && ! -e $T/allread.out/map.partial ]] || fail 'pass still unread'
[[ -z $(open_unread_firsts "$T/allread.out/map" "$T/q") ]] || fail 'all batches held'
mv "$T/q.full" "$T/q"
# Controls are committed on cached main, never a checkout file. Exact bytes only.
control() {
  local label=$1 value=$2 kill=${3:-0} tree blob c
  new "$label"
  (
    export GIT_INDEX_FILE=$T/control-index
    g read-tree "$base"
    blob=$(printf '%s' "$value" | g hash-object -w --stdin)
    g update-index --add --cacheinfo "100644,$blob,.github/batch-map-rest-main"
    if [[ $kill == 1 ]]; then g update-index --add --cacheinfo "100644,$blob,.github/lanes-rest-off"; fi
    tree=$(g write-tree); c=$(echo control | g commit-tree "$tree" -p "$base")
    git -C "$T/$label" fetch -q origin "$c"
    git -C "$T/$label" update-ref refs/remotes/origin/main "$c"
  )
}
calls() { if [[ -f $T/calls ]]; then wc -l < "$T/calls"; else echo 0; fi; }
# The workflow's actual token opt-in now reaches site lanes and their claims too.
grep -qx '          export BATCH_MAP_REST_MAIN_JOB=1' "$here/.github/workflows/batch-pr.yml" || fail 'site lanes still gated out'
sed -n '/^  site_claim:/,/^  site_renew:/p' "$here/.github/workflows/batch-pr.yml" > "$T/split-job"
grep -q "BATCH_MAP_REST_MAIN_JOB: '1'" "$T/split-job" || fail 'split site token opt-in missing'
grep -qF 'SHARD: ${{ inputs.lane }}' "$T/split-job" || fail 'split site lane id missing'
printf 'files/own\n' > "$T/needed"
new siteclaim
GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture BATCH_MAP_REST_MAIN_JOB=1 SHARD=site-0 MAIN_FAIL=1 MAP_NEED=$T/needed map siteclaim || fail 'site REST main'
[[ $(cat "$T/siteclaim.out/map.main") == "$main" ]] || fail 'site main not pinned'
cmp "$T/git.out/map" "$T/siteclaim.out/map" || fail 'site claim file map differs'
grep -q 'main .* verified for readers' "$T/siteclaim.stderr" || fail 'site skipped REST main'
# Expiring the claim's hdl/mdl during the refused Git-main fetch leaves no REST time.
new siteexpired; git -C "$T/siteexpired" update-ref refs/batch/main "$base"
fixed=$(date +%s)
date() {
  if [[ $* == +%s ]]; then
    if [[ -f $T/expired ]]; then echo "$(( fixed + 61 ))"; else echo "$fixed"; fi
  else command date "$@"; fi
}
before=$(calls)
MAIN_FAIL=1 MAIN_EXPIRE=1 SITE_HEADS_READ_SECONDS=60 MAP_NEED=$T/needed map siteexpired || fail 'expired claim lost cached main'
[[ $(calls) == "$before" && ! -e $T/siteexpired.out/map.main ]] || fail 'site REST ran past heads deadline'
unset -f date; rm -f "$T/expired"
# A future heads deadline never overrides an expired lease, even with heads bounds disabled.
for hsecs in 60 0; do
  new lease$hsecs; git -C "$T/lease$hsecs" update-ref refs/batch/main "$base"
  lease_until() { echo "$(( $(date +%s) - 10 ))"; }
  hold_until() { echo "$(( $(date +%s) + 600 ))"; }
  before=$(calls)
  MAIN_FAIL=1 SITE_HEADS_READ_SECONDS=$hsecs SITE_DEADLINE=$(( $(date +%s) + 900 )) MAP_NEED=$T/needed map lease$hsecs || fail 'expired lease lost Git fallback'
  [[ $(calls) == "$before" && ! -e $T/lease$hsecs.out/map.main ]] || fail 'site REST ran past lease'
  unset -f lease_until hold_until
done
# Every supported bound can win; deadline retains its name and caller value.
(
  now=$(date +%s); want=$(( now + 20 ))
  for name in hdl SITE_DEADLINE BATCH_PR_DEADLINE hold_until lease_until land_until r_until deadline; do
    got=$(declare "$name=$want"; _bop_rest_bound "$(( now + 900 ))")
    [[ $got == "$want" ]] || fail "deadline bound ignored: $name"
  done
  hold_until() { echo "$want"; }; lease_until() { echo "$(( want + 100 ))"; }
  [[ $(_bop_rest_bound "$(( now + 900 ))") == "$want" ]] || fail 'hold function ignored'
)
# A moved shared head refused by Git: complete REST list, reused for other paths.
new blocker; MAIN_FAIL=1 map blocker || fail 'blocker map'
bm=$T/blocker.out/map
printf '104\t%s\n' "$h101" > "$bm.tagged"
before=$(calls)
WS=$T/blocker GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture BATCH_MAP_REST_MAIN_JOB=1 _open_blocker_has "$bm" 104 files/missing || fail 'REST blocker has'
[[ $(calls) -gt $before && $(tail -n +2 "$bm.recheck.rest.104") == files/missing ]] || fail 'REST list not saved'
[[ $(head -n 1 "$bm.recheck.rest.104") == "oma-rest-recheck 1 $h104 $main $base" ]] || fail 'REST cache identity missing'
tail -n +$((before + 1)) "$T/calls" > "$T/blocker.calls"
! grep -q '^git/ref/heads/main' "$T/blocker.calls" || fail 'blocker refreshed already-verified main'
before=$(calls); rc=0
WS=$T/blocker _open_blocker_has "$bm" 104 files/own || rc=$?
[[ $rc == 1 && $(calls) == "$before" ]] || fail 'REST absent/cache'
! GIT_NO_LAZY_FETCH=1 git -C "$T/blocker" cat-file -e "$h104" 2>/dev/null || fail 'REST head entered Git fetch store'
# A known SHA from ls-remote, but no Git object, uses the same fallback.
rm -f "$bm.recheck" "$bm.recheck.rest."*
WS=$T/blocker BATCH_HEADS_RECHECK_MAX=0 _open_blocker_has "$bm" 104 files/missing || fail 'listed unread head not rechecked'
# Renamed-away and Unicode paths, plus a verified empty list, keep exact Git semantics.
for target in "$h102" "$base"; do
  g update-ref refs/pull/104/head "$target"
  rm -f "$bm.recheck" "$bm.recheck.rest."*
  rc=0; WS=$T/blocker _open_blocker_has "$bm" 104 files/old || rc=$?
  if [[ $target == "$h102" ]]; then
    [[ $rc == 0 ]] || fail 'REST omitted renamed-away path'
    WS=$T/blocker _open_blocker_has "$bm" 104 files/é || fail 'REST omitted Unicode path'
  else [[ $rc == 1 && $(wc -l < "$bm.recheck.rest.104") == 1 ]] || fail 'verified empty list'; fi
done
g update-ref refs/pull/104/head "$h104"
# An incomplete comparison/commit, full response or REST failure never proves absence.
# Each failure is attempted once per map, including after a fresh process sources the library.
for setting in '{"omit_file":true}' '{"bad_head_commit":true}' '{"full_files":true}' '{"status":429}'; do
  rm -f "$bm.recheck" "$bm.recheck.rest."*; rm -rf "$T/budget"
  echo "$setting" > "$T/settings"; before=$(calls); rc=0
  WS=$T/blocker _open_blocker_has "$bm" 104 files/missing || rc=$?
  [[ $rc == 2 && $(calls) -gt $before ]] || fail "incomplete blocker accepted: $setting"
  grep -qx $'104\trestfail\trest' "$bm.recheck" || fail 'missing per-map restfail'
  [[ ! -e $bm.recheck.rest.104 ]] || fail 'incomplete list published'
  before=$(calls); rc=0
  (source "$here/tools/batch_lib.sh"; WS=$T/blocker _open_blocker_has "$bm" 104 files/own) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail 'failed REST repeated for another file'
done
echo '{}' > "$T/settings"; rm -rf "$T/budget"
# Blockers share the main reader's hard hourly budget; no separate head allowance.
rm -f "$bm.recheck" "$bm.recheck.rest."*; before=$(calls); rc=0
WS=$T/blocker BATCH_MAP_REST_MAIN_HOUR=1 _open_blocker_has "$bm" 104 files/missing || rc=$?
[[ $rc == 2 && $(calls) == $((before + 1)) ]] || fail 'blocker bypassed main budget'
MAIN_FAIL=1 map blocker || fail 'next blocker map'
[[ ! -e $bm.recheck && ! -e $bm.recheck.rest.104 ]] || fail 'recheck cache survived next map'
# Deadlines apply before a batch sets deadline, and before every blocker REST read.
for name in hdl SITE_DEADLINE BATCH_PR_DEADLINE hold_until lease_until land_until r_until deadline; do
  rm -f "$bm.recheck" "$bm.recheck.rest."*
  printf '104\t%s\n' "$h101" > "$bm.tagged"
  before=$(calls); rc=0
  (hdl=$(( $(date +%s) + 900 )); declare "$name=$(( $(date +%s) - 10 ))"
   WS=$T/blocker _open_blocker_has "$bm" 104 files/missing) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail "expired blocker bound ignored: $name"
done
for kind in lease hold; do
  rm -f "$bm.recheck" "$bm.recheck.rest."*
  before=$(calls); rc=0
  (hdl=$(( $(date +%s) + 900 ))
   lease_until() { if [[ $kind == lease ]]; then echo "$(( $(date +%s) - 10 ))"; else echo "$hdl"; fi; }
   hold_until() { if [[ $kind == hold ]]; then echo "$(( $(date +%s) - 10 ))"; else echo "$hdl"; fi; }
   WS=$T/blocker _open_blocker_has "$bm" 104 files/missing) || rc=$?
  [[ $rc == 2 && $(calls) == "$before" ]] || fail "expired blocker $kind function ignored"
done
# Three blockers exhaust the map's attempt cap, also across fresh shell processes.
rm -f "$bm.recheck" "$bm.recheck.rest."*; rm -rf "$T/budget"
for n in 104 106 107 108; do
  g update-ref "refs/pull/$n/head" "$h104"
  printf '%s\t%s\n' "$n" "$h101" >> "$bm.tagged"
  printf '%s\tunknown\tfetch\n' "$n" >> "$bm.recheck"
  before=$(calls); rc=0
  (source "$here/tools/batch_lib.sh"; WS=$T/blocker _open_blocker_has "$bm" "$n" files/missing) || rc=$?
  if [[ $n == 108 ]]; then
    [[ $rc == 2 && $(calls) == "$before" ]] || fail 'fourth blocker exceeded map cap'
  else [[ $rc == 0 && $(calls) == $((before + 2)) ]] || fail 'blocker did not reuse verified main'; fi
done
[[ $(cat "$bm.recheck.rest.count") == 3 ]] || fail 'map cap not persisted'
for n in 106 107 108; do g update-ref -d "refs/pull/$n/head"; done
# Codex X/Y/H: H restores X's p after Y deleted it. Against X the cached list is
# empty; after another recheck sees Y, the old absence for p must become unknown.
new restfresh; rm -rf "$T/budget"
git -C "$T/restfresh" fetch -q origin "$y"
git -C "$T/restfresh" update-ref refs/batch/main "$x"
g update-ref refs/heads/main "$x"; g update-ref refs/pull/104/head "$restored"
fm=$T/restfresh.out/map
printf '%s\n' "$x" > "$fm.main"
printf '104\t%s\n106\t%s\n' "$h101" "$h101" > "$fm.tagged"
WS=$T/restfresh _bop_main_rest 0 > /dev/null || fail 'X main read'
rc=0; WS=$T/restfresh _open_blocker_has "$fm" 104 files/own || rc=$?
[[ $rc == 1 && $(head -n 1 "$fm.recheck.rest.104") == "oma-rest-recheck 1 $restored $x $x" ]] || fail 'X/H empty cache fixture'
rc=0; WS=$T/restfresh _open_blocker_has "$fm" 104 files/p || rc=$?
[[ $rc == 1 ]] || fail 'X/H unchanged cache not reused'
g update-ref refs/heads/main "$y"; g update-ref refs/pull/106/head "$restored"
WS=$T/restfresh _bop_main_rest 0 > /dev/null || fail 'Y main read'
printf '106\tunknown\tfetch\n' >> "$fm.recheck"
WS=$T/restfresh _open_blocker_has "$fm" 106 files/p || fail 'new recheck missed H adding p against Y'
before=$(calls); rc=0
WS=$T/restfresh _open_blocker_has "$fm" 104 files/p || rc=$?
[[ $rc == 2 && $(calls) == "$before" ]] || fail 'cached REST absence survived X to Y'
# Unknown identity and unknown/divergent newest-main ancestry also hold.
cp "$fm.recheck.rest.106" "$T/rest-entry"
for invalid in 'files/p' "oma-rest-recheck 1 unknown $y $y" "oma-rest-recheck 1 $restored $y unknown" \
  "oma-rest-recheck 1 0000000000000000000000000000000000000001 $y $y" "oma-rest-recheck 1 $restored $y $x"; do
  printf '%s\n' "$invalid" > "$fm.recheck.rest.106"
  rc=0; WS=$T/restfresh _open_blocker_has "$fm" 106 files/absent || rc=$?
  [[ $rc == 2 ]] || fail 'unknown REST cache identity accepted'
done
cp "$T/rest-entry" "$fm.recheck.rest.106"
for pin in "$h101" 0000000000000000000000000000000000000001; do
  printf '%s\n' "$pin" > "$fm.main"
  rc=0; WS=$T/restfresh _open_blocker_has "$fm" 106 files/absent || rc=$?
  [[ $rc == 2 ]] || fail 'unknown/divergent newest main accepted from REST cache'
done
g update-ref refs/heads/main "$main"; g update-ref refs/pull/104/head "$h104"; g update-ref -d refs/pull/106/head
# Both batch map fallbacks remove REST entries and their per-map attempt counter.
(
  eval "$(sed -n '/^    keep_last_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
  eval "$(sed -n '/^    no_map() {/,/^    }/p' "$here/tools/batch_pr.sh")"
  BC=$T/cleanup
  for suffix in queue open-paths.heads open-paths.unheard open-paths.good.heads open-paths.good.missing open-paths.good.queue open-paths.good open-paths.good.nohead; do : > "$BC.$suffix"; done
  for action in keep_last_map no_map; do
    touch "$BC.open-paths.recheck.rest.104" "$BC.open-paths.recheck.rest.count"
    "$action" || fail "$action cleanup fixture"
    ! compgen -G "$BC.open-paths.recheck.rest.*" > /dev/null || fail "$action retained REST state"
  done
)
echo 'fix round 1: X/Y/H cache invalidation; all deadline/lease bounds; three blockers/map; verified main reuse; fallback cleanup'
# Switch off: identical unknown-head return, metadata and logs to BUILD 5; no REST calls.
control blockoff $'off\n'; before=$(calls)
for version in old new; do
  om=$T/blockoff.out/$version
  printf '104\t%s\n' "$h101" > "$om.tagged"
  lib=$here/tools/batch_lib.sh; [[ $version != old ]] || lib=${BATCH_MAP_BASE_LIB:-$lib}
  rc=0; (source "$lib"; WS=$T/blockoff _open_blocker_has "$om" 104 files/missing) > "$om.stdout" 2> "$om.stderr" || rc=$?
  [[ $rc == 2 && ! -e $om.recheck.rest.104 ]] || fail 'disabled blocker changed'
done
for suffix in recheck stdout stderr; do cmp "$T/blockoff.out/old.$suffix" "$T/blockoff.out/new.$suffix" || fail "disabled blocker $suffix differs"; done
[[ $(calls) == "$before" ]] || fail 'disabled blocker called REST'
echo 'BUILD 6: site REST main/deadline; verified blocker has/absent/empty; restfail once; shared budget; switch-off parity'
for value in on $'on\n\n' $'off\n'; do
  label=off$RANDOM; control "$label" "$value"; before=$(calls)
  if MAIN_FAIL=1 map "$label"; then fail 'inexact switch enabled'; fi
  [[ $(calls) == "$before" ]] || fail 'off made a REST call'
  grep -qx 'open batches map: main could not be fetched (1 tries)' "$T/$label.stderr" || fail 'off failure changed'
  [[ ! -e $T/$label.out/map.main ]] || fail 'off metadata'
done
control killed $'on\n' 1; before=$(calls)
if MAIN_FAIL=1 map killed; then fail 'lanes-rest-off ignored'; fi
[[ $(calls) == "$before" ]] || fail 'kill switch made a call'
# ROOT's exact committed ON is required, independently of cached WS controls.
g update-ref refs/remotes/origin/main "$main"
new legacy_on
WS=$T/legacy_on ROOT=$T/src _bop_main_rest_on || fail 'newer code main unavailable'
"$REST_REAL_GIT" clone -q --depth=1 "file://$T/src" "$T/shallowroot"
WS=$T/git ROOT=$T/shallowroot _bop_main_rest_on || fail 'shallow ROOT rejected despite complete local ancestry'
WS=$T/legacy_on ROOT=$T/shallowroot _bop_main_rest_on || fail 'shallow ROOT required missing ancestry'
! GIT_NO_LAZY_FETCH=1 git -C "$T/legacy_on" cat-file -e "$main" 2>/dev/null || fail 'stale WS fixture has ROOT main'
! GIT_NO_LAZY_FETCH=1 git -C "$T/shallowroot" cat-file -e "$main^" 2>/dev/null || fail 'ROOT fixture has parent history'
new shallow_on; MAIN_FAIL=1 ROOT=$T/shallowroot map shallow_on || fail 'shallow ROOT with stale ON cache lost REST fallback'
if WS=$T/legacy_on ROOT= _bop_main_rest_on; then fail 'missing ROOT enabled REST'; fi
control legacy $'off\n'; before=$(calls)
if ROOT=$T/src MAIN_FAIL=1 map legacy; then fail 'diverging code main enabled REST'; fi
[[ $(calls) == "$before" ]] || fail 'diverging mains made REST calls'
g checkout -q p101; before=$(calls)
if ROOT=$T/src MAIN_FAIL=1 map legacy_on; then fail 'PR checkout supplied the switch'; fi
[[ $(calls) == "$before" ]] || fail 'PR checkout enabled REST'
g checkout -q main
# An OFF job checkout rejects stale ON caches, even with an uncommitted ON file.
for mode in off kill absent; do
  control root$mode $'off\n'
  git -C "$T/root$mode" checkout -q --detach refs/remotes/origin/main
  if [[ $mode == kill ]]; then
    printf 'on\n' > "$T/root$mode/.github/batch-map-rest-main"; touch "$T/root$mode/.github/lanes-rest-off"
  elif [[ $mode == absent ]]; then rm "$T/root$mode/.github/batch-map-rest-main"; fi
  git -C "$T/root$mode" add -A; git -C "$T/root$mode" commit --allow-empty -qm "ROOT $mode"
  git -C "$T/root$mode" update-ref refs/remotes/origin/main HEAD
  printf 'on\n' > "$T/root$mode/.github/batch-map-rest-main"
  before=$(calls)
  if ROOT=$T/root$mode MAIN_FAIL=1 map legacy_on; then fail "ROOT $mode enabled REST"; fi
  [[ $(calls) == "$before" ]] || fail "ROOT $mode made REST calls"
done
# An OFF in either newer WS ref beats an older ROOT whose HEAD is its origin/main.
g checkout -qb control_newer "$main"; printf 'off\n' > "$T/src/.github/batch-map-rest-main"; commit newer-off; newer_off=$(g rev-parse HEAD)
g checkout -q main
for ref in refs/batch/main refs/remotes/origin/main; do
  label=newer$RANDOM; new "$label"; git -C "$T/$label" fetch -q origin "$newer_off"
  git -C "$T/$label" update-ref "$ref" "$newer_off"
  before=$(calls)
  if WS=$T/$label ROOT=$T/src _bop_main_rest_on; then fail 'old ROOT overrode newer OFF'; fi
  MAIN_FAIL=1 ROOT=$T/src map "$label" || true
  [[ $(calls) == "$before" ]] || fail 'newer OFF made REST calls'
done
# Missing on-blob is locally OFF, but a successful Git map can still pin its tree.
# Copy loose objects so removing exactly this blob does not remove any history/tree.
git init -q "$T/blobless"; git -C "$T/blobless" config remote.origin.url "$T/src"
while read -r oid kind; do
  [[ $kind != blob ]] || continue
  "$REST_REAL_GIT" -C "$T/src" cat-file "$kind" "$oid" | "$REST_REAL_GIT" -C "$T/blobless" hash-object -w -t "$kind" --stdin > /dev/null
done < <(g cat-file --batch-all-objects --batch-check='%(objectname) %(objecttype)')
git -C "$T/blobless" update-ref refs/batch/main "$main"
if WS=$T/blobless _bop_main_rest_on; then fail 'missing switch blob enabled REST'; fi
WS=$T/blobless _bop_main_switch "$T/blobless" "$main" tree-only || fail 'blobless Git snapshot could not be pinned'
git -C "$T/blobless" update-ref refs/remotes/origin/main "$main"; git -C "$T/blobless" update-ref HEAD "$main"
ROOT=$T/blobless WS=$T/legacy_on _bop_main_rest_on || fail 'ROOT switch required its blob instead of its tree entry'
mkdir -p "$T/blobless.keep" "$T/blobless.out"
MAIN_FAIL=0 map blobless || fail 'blobless Git map'
[[ $(cat "$T/blobless.out/map.main") == "$main" ]] || fail 'blobless Git map unpinned'
# A missing tree needed by a head diff is unread; neither REST nor Git may fill it.
missing_tree=$(g rev-parse "$h102:files")
git init -q "$T/missingtree"; git -C "$T/missingtree" config remote.origin.url "$T/src"
while read -r oid kind; do
  [[ $oid != "$missing_tree" && ( $kind != blob || $oid == b3d86404ab540b6e27a80c1e6db0d9c0113e2ddd ) ]] || continue
  "$REST_REAL_GIT" -C "$T/src" cat-file "$kind" "$oid" | "$REST_REAL_GIT" -C "$T/missingtree" hash-object -w -t "$kind" --stdin > /dev/null
done < <(g cat-file --batch-all-objects --batch-check='%(objectname) %(objecttype)')
git -C "$T/missingtree" update-ref refs/batch/main "$main"
mkdir -p "$T/missingtree.keep" "$T/missingtree.out"
before=$(calls)
MAIN_FAIL=1 map missingtree || fail 'missing-tree map failed as a whole'
grep -qx 102 "$T/missingtree.out/map.missing" || fail 'missing head tree was not unread'
! GIT_NO_LAZY_FETCH=1 git -C "$T/missingtree" cat-file -e "$missing_tree" 2>/dev/null || fail 'diff lazily fetched its tree'
tail -n +$((before + 1)) "$T/calls" > "$T/missingtree.calls"
! grep -q '^git/trees/' "$T/missingtree.calls" || fail 'missing diff tree fetched via REST'
# The workflow token alias is accepted only explicitly, and does not export GITHUB_TOKEN.
new scoped
(GITHUB_TOKEN= GH_TOKEN=ghs_job_fixture BATCH_MAP_REST_MAIN_JOB=1 MAIN_FAIL=1 map scoped) || fail 'scoped workflow token unavailable'
! grep -q 'export GITHUB_TOKEN' "$here/.github/workflows/batch-pr.yml" || fail 'step-wide GITHUB_TOKEN export'
new no_token; before=$(calls)
if GITHUB_TOKEN= MAIN_FAIL=1 map no_token; then fail 'missing token enabled'; fi
[[ $(calls) == "$before" ]] || fail 'GH_TOKEN used'
new env_off; before=$(calls)
if LANES_REST=0 MAIN_FAIL=1 map env_off; then fail 'LANES_REST=0 ignored'; fi
[[ $(calls) == "$before" ]] || fail 'disabled lanes called REST'
# Failure keeps precisely the original map/return result, with a diagnostic for REST.
new failed; rm -rf "$T/budget"; echo '{"status":503}' > "$T/settings"
if MAIN_FAIL=1 map failed; then fail 'failed REST produced a map'; fi
new baseline; if GITHUB_TOKEN= MAIN_FAIL=1 MAP_LIB=${BATCH_MAP_BASE_LIB:-$here/tools/batch_lib.sh} map baseline; then fail 'baseline unexpectedly succeeded'; fi
diff -ru "$T/baseline.out" "$T/failed.out" || fail 'REST failure output changed'
grep -qx 'open batches map: main could not be fetched (1 tries)' "$T/failed.stderr" || fail 'failure changed'
[[ ! -f $T/failed/.git/oma-map-rest-main/read.git/refs/oma/main-rest ]] || fail 'failed REST published ref'
# An unchanged old Git main still uses the pre-existing fallback after REST fails.
new stale_old; new stale_new
for label in stale_old stale_new; do git -C "$T/$label" update-ref refs/batch/main "$base"; done
GITHUB_TOKEN= MAIN_FAIL=1 MAP_LIB=${BATCH_MAP_BASE_LIB:-$here/tools/batch_lib.sh} map stale_old || fail 'original cached-main fallback'
MAIN_FAIL=1 map stale_new || fail 'cached-main fallback lost'
diff -ru "$T/stale_old.out" "$T/stale_new.out" || fail 'failed REST changed cached-main fallback'
# Against the original library if supplied: disabled mode has identical files/stdout/stderr.
control off_old $'off\n'; control off_new $'off\n'
if GITHUB_TOKEN=ghs_job_fixture MAIN_FAIL=1 MAP_LIB=${BATCH_MAP_BASE_LIB:-$here/tools/batch_lib.sh} map off_old; then fail 'baseline switch off'; fi
if MAIN_FAIL=1 map off_new; then fail 'switch off'; fi
diff -ru "$T/off_old.out" "$T/off_new.out" || fail 'off map files changed'
cmp "$T/off_old.stdout" "$T/off_new.stdout"; cmp "$T/off_old.stderr" "$T/off_new.stderr"
# Disabled successful Git reads also keep the original bytes (freeze only shell timings).
g checkout -q main; printf 'off\n' > "$T/src/.github/batch-map-rest-main"; commit disabled
new gitoff_old; new gitoff_new
fixed=$(date +%s)
date() { if [[ $* == +%s ]]; then echo "$fixed"; else command date "$@"; fi; }
MAIN_FAIL=0 MAP_LIB=${BATCH_MAP_BASE_LIB:-$here/tools/batch_lib.sh} map gitoff_old || fail 'disabled baseline Git'
MAIN_FAIL=0 map gitoff_new || fail 'disabled Git'
diff -ru "$T/gitoff_old.out" "$T/gitoff_new.out" || fail 'disabled successful map differs'
cmp "$T/gitoff_old.stdout" "$T/gitoff_new.stdout"; cmp "$T/gitoff_old.stderr" "$T/gitoff_new.stderr"
unset -f date
# Switch-OFF maps keep the legacy recheck even in a shallow clone: a moved head
# already contained in main holds nothing (1), not an unread ancestry hold (2).
"$REST_REAL_GIT" clone -q --depth=2 --branch main "file://$T/src" "$T/shallowoff"
mkdir -p "$T/shallowoff.keep" "$T/shallowoff.out"
before=$(calls)
MAIN_FAIL=0 map shallowoff || fail 'shallow switch-OFF map'
[[ ! -e $T/shallowoff.out/map.main ]] || fail 'shallow switch-OFF map pinned'
[[ $(calls) == "$before" ]] || fail 'shallow switch-OFF map called REST'
[[ $(git -C "$T/shallowoff" show refs/batch/main:.github/batch-map-rest-main) == off ]] || fail 'shallow fixture switch is not OFF'
printf '102\t%s\n' "$h102" > "$T/shallowoff.out/map.tagged"
g update-ref refs/pull/102/head "$main"
rc=0; WS=$T/shallowoff _open_blocker_has "$T/shallowoff.out/map" 102 files/renamed || rc=$?
[[ $rc == 1 ]] || fail "shallow unpinned contained head returned $rc, expected legacy 1"
[[ $(git -C "$T/shallowoff" rev-parse --is-shallow-repository) == true ]] || fail 'recheck fixture lost its shallow boundary'
[[ $(git -C "$T/shallowoff" merge-base refs/batch/main "$main") == "$main" ]] || fail 'moved head not contained in main'
if [[ -n ${BATCH_MAP_BASE_LIB:-} ]]; then
  rc=0; (source "$BATCH_MAP_BASE_LIB"; WS=$T/shallowoff _open_blocker_has "$T/shallowoff.out/map" 102 files/renamed) || rc=$?
  [[ $rc == 1 ]] || fail 'baseline shallow unpinned recheck differs'
fi
g update-ref refs/pull/102/head "$h102"
echo 'shallow switch-OFF unpinned recheck: contained moved head returns legacy 1'
# Actual switch-OFF and REST-failure maps have no pin. Reusing them with a moved
# shared head must still recheck refs/batch/main and answer present/absent, not 2.
cp "$T/q" "$T/q.full"; printf '102 bob 2026-12-02T00:00:00Z\n' > "$T/q"
for mode in off failure; do
  new site$mode
  if [[ $mode == off ]]; then MAIN_FAIL=0 map site$mode || fail 'site OFF map'
  else
    g reset -q --hard "$main"
    git -C "$T/site$mode" update-ref refs/batch/main "$base"
    MAIN_FAIL=1 map site$mode || fail 'site failed-REST map'
  fi
  [[ ! -e $T/site$mode.out/map.main ]] || fail "site $mode source unexpectedly pinned"
  printf '102\t%s\n' "$h102" > "$T/site$mode.out/map.tagged"
  BATCH_OPEN_PATHS=$T/site$mode.out/map BATCH_OPEN_PATHS_AT=$(date +%s)
  printf 'stale\n' > "$BC/open-paths.main"
  reuse_open_paths || fail "site $mode reuse"
  [[ ! -e $BC/open-paths.main ]] || fail "site $mode invented/retained a pin"
  g update-ref refs/pull/102/head "$moved"
  rc=0; WS=$T/site$mode open_blocker_first "$BC/open-paths" files/rechecked 102 > "$T/answer" || rc=$?
  [[ $rc == 0 && $(cat "$T/answer") == 102 ]] || fail "site $mode moved head not rechecked against Git main"
  rc=0; WS=$T/site$mode open_blocker_first "$BC/open-paths" files/renamed 102 > "$T/answer" || rc=$?
  [[ $rc == 1 && ! -s $T/answer ]] || fail "site $mode removed path still held"
  g update-ref refs/pull/102/head "$h102"
done
mv "$T/q.full" "$T/q"; g reset -q --hard "$main"
echo 'off/failure equality: original map files and return status; switch-off stdout/stderr byte-identical'
# Direct reader tests exercise the same isolated transport, without repeating head reads.
reader() { python3 -I "$here/tools/batch_map_rest_main.py" "$T/$1/.git" 30 > "$T/reader.out" 2> "$T/reader.err"; }
for setting in '{"bad_commit":true}' '{"bad_parent":true}' '{"bad_tree":true}' '{"truncated":true}' '{"status":302}' '{"headerless":true}'; do
  label=bad$RANDOM; new "$label"; rm -rf "$T/budget"; echo "$setting" > "$T/settings"
  if reader "$label"; then fail "unverified main: $setting"; fi
  [[ ! -s $T/reader.out ]] || fail 'failure printed main'
done
# A direct reader may fetch only the exact ON blob, and stores it for subsequent local controls.
for mode in good bad; do
  cp -a "$T/blobless" "$T/blob$mode"; rm -rf "$T/blob$mode/.git/oma-map-rest-main" "$T/budget"
  # blobless was built without blobs; ensure its switch did not arrive during the Git-map fixture.
  onpath=$T/blob$mode/.git/objects/b3/d86404ab540b6e27a80c1e6db0d9c0113e2ddd
  rm -f "$onpath"
  if GIT_NO_LAZY_FETCH=1 git -C "$T/blob$mode" cat-file -e b3d86404ab540b6e27a80c1e6db0d9c0113e2ddd 2>/dev/null; then fail 'blob fixture unexpectedly packed'; fi
  if [[ $mode == bad ]]; then echo '{"bad_blob":true}' > "$T/settings"; else echo '{}' > "$T/settings"; fi
  before=$(calls)
  if reader blob$mode; then [[ $mode == good ]] || fail 'bad switch blob accepted'
  else [[ $mode == bad ]] || fail 'valid switch blob rejected'; fi
  tail -n +$((before + 1)) "$T/calls" > "$T/blob.calls"
  [[ $(grep -c '^git/blobs/' "$T/blob.calls") == 1 ]] || fail 'exact ON blob was not fetched once'
  if [[ $mode == good ]]; then WS=$T/blobgood _bop_main_rest_on || fail 'verified ON blob not locally reusable'; fi
done
# Floor, cap and Retry-After persist across processes and separate read caches.
for setting in '{"remaining":3999}' '{"status":429,"retry":"120"}' '{"status":403,"retry":"Wed, 01 Jan 2099 00:00:00 GMT"}'; do
  label=rate$RANDOM; new "$label"; rm -rf "$T/budget"; echo "$setting" > "$T/settings"
  if reader "$label"; then fail 'rate refusal accepted'; fi
  before=$(calls); echo '{}' > "$T/settings"; other=rate$RANDOM; new "$other"
  if SHARD=site-5 reader "$other"; then fail 'cross-shard shared rate refusal ignored'; fi
  [[ $(calls) == "$before" ]] || fail 'call made while rate limited'
done
rm -rf "$T/budget"; new cap; before=$(calls)
if BATCH_MAP_REST_MAIN_HOUR=1 reader cap; then fail 'hour cap ignored'; fi
[[ $(calls) == $((before + 1)) ]] || fail 'hour cap exceeded'
if BATCH_MAP_REST_MAIN_HOUR=1 reader cap; then fail 'cap reset by new process'; fi
[[ $(calls) == $((before + 1)) ]] || fail 'hour cap not persistent'
rm -rf "$T/budget"; new passcap; before=$(calls)
if BATCH_MAP_REST_MAIN_CALLS=2 reader passcap; then fail 'per-pass cap ignored'; fi
[[ $(calls) == $((before + 2)) ]] || fail 'per-pass cap exceeded'
# An actual long absent history hits the hard 40 calls even with oversized env values.
g checkout -qb long "$main"
for (( i=0; i<70; i++ )); do g commit --allow-empty -qm "history $i"; done
long=$(g rev-parse HEAD); g update-ref refs/heads/main "$long"; g checkout -q main
rm -rf "$T/budget"; new hardcap; before=$(calls)
if BATCH_MAP_REST_MAIN_CALLS=999 BATCH_MAP_REST_MAIN_HOUR=999 BATCH_MAP_REST_MAIN_HISTORY_MAX=999 reader hardcap; then fail 'hard pass cap ignored'; fi
[[ $(calls) == $((before + 40)) ]] || fail 'hard pass cap did not stop at 40'
before=$(calls)
if BATCH_MAP_REST_MAIN_CALLS=999 BATCH_MAP_REST_MAIN_HOUR=999 reader hardcap; then fail 'hard hour cap ignored'; fi
[[ $(calls) == $((before + 20)) ]] || fail 'hard hour cap did not stop at 60'
# Other shards on the same runner share the exhausted allowance. Another runner has its own.
new shardcap; before=$(calls)
if SHARD=1 BATCH_MAP_REST_MAIN_CALLS=1 reader shardcap; then fail 'shard pass cap ignored'; fi
[[ $(calls) == "$before" ]] || fail 'another shard bypassed the runner cap'
if RUNNER_NAME=other-runner SHARD=1 BATCH_MAP_REST_MAIN_CALLS=1 reader shardcap; then fail 'runner pass cap ignored'; fi
[[ $(calls) == $((before + 1)) ]] || fail 'runner allocation not independent'
g reset -q --hard "$main"
echo 'load bounds: no history/proofs trees; 40 calls per reader and 60 per runner/repository per hour enforced'
# The hard history bound and rolling-hour accounting cannot be raised/reset by env/window changes.
python3 - "$here/tools/batch_map_rest_main.py" "$T" <<'PYTEST'
import importlib.util, json, os, pathlib, sys, time
spec = importlib.util.spec_from_file_location("reader", sys.argv[1])
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
os.environ["BATCH_MAP_REST_MAIN_HISTORY_MAX"] = "999"
os.environ["BATCH_MAP_REST_MAIN_BUDGET_DIR"] = sys.argv[2] + "/rolling"
reader = mod.Reader(sys.argv[2] + "/hardcap/.git", pathlib.Path(sys.argv[2]), 30)
assert reader.history_cap == 64 and reader.floor == 4000
now = time.time()
reader.state_path.write_text(json.dumps({"calls": [now - 3599] * 60, "window_started": now - 7200}))
reader.load_budget()
assert reader.state["used"] == 60
try:
    reader.get("git/ref/heads/main")
except mod.obj.NoAnswer:
    pass
else:
    raise AssertionError("rolling hour reset at an old fixed boundary")
reader.state_path.write_text(json.dumps({"calls": [now - 3601] * 60}))
reader.load_budget()
assert reader.state["used"] == 0
PYTEST
rm -rf "$T/budget"; new history
if BATCH_MAP_REST_MAIN_HISTORY_MAX=1 reader history; then fail 'history cap ignored'; fi
# Mid-job OFF: both ROOT and WS still say ON. The very first calls verify only
# the remote tip/control trees, with no parent-history read, then latch per job.
oldmain=$main
for mode in kill off absent; do
  g checkout -q main
  for (( i=0; i<3; i++ )); do g commit --allow-empty -qm "unread parent $mode $i"; done
  if [[ $mode == kill ]]; then echo no > "$T/src/.github/lanes-rest-off"
  elif [[ $mode == off ]]; then g rm -q .github/lanes-rest-off; printf 'off\n' > "$T/src/.github/batch-map-rest-main"
  else g rm -qr .github; fi
  commit "$mode"; new fresh$mode; new job$mode; rm -rf "$T/budget"
  remote_off=$(g rev-parse main)
  ROOT=$T/job$mode WS=$T/fresh$mode _bop_main_rest_on || fail 'mid-job ON fixture disabled too soon'
  before=$(calls)
  if ROOT=$T/job$mode WS=$T/fresh$mode _bop_main_rest 0 > "$T/reader.out" 2> "$T/reader.err"; then fail 'fresh main disabled but published'; fi
  tail -n +$((before + 1)) "$T/calls" > "$T/control.calls"
  {
    echo 'git/ref/heads/main?'
    echo "git/commits/$remote_off?"
    echo "git/trees/$(g rev-parse "$remote_off^{tree}")?"
    [[ $mode == absent ]] || echo "git/trees/$(g rev-parse "$remote_off:.github")?"
  } > "$T/control.expected"
  cmp "$T/control.expected" "$T/control.calls" || fail 'OFF probe walked history or made extra calls'
  ! grep -q '^git/blobs/' "$T/control.calls" || fail 'OFF switch fetched its blob'
  job=$(ROOT=$T/job$mode _bop_main_job_dir)
  [[ $(cat "$job/off") == "$remote_off" ]] || fail 'remote OFF not remembered for job'
  if ROOT=$T/job$mode WS=$T/fresh$mode _bop_main_rest_on; then fail 'last verified REST OFF ignored'; fi
  before=$(calls)
  MAIN_FAIL=1 ROOT=$T/job$mode map fresh$mode || true
  # Even a direct/new-WS reader in the same job respects the latch.
  if ROOT=$T/job$mode WS=$T/job$mode _bop_main_rest 0 > "$T/reader.out" 2> "$T/reader.err"; then fail 'new WS forgot job OFF'; fi
  [[ $(calls) == "$before" ]] || fail 'REST OFF repeated calls'
  GITHUB_RUN_ID=newjob ROOT=$T/job$mode WS=$T/job$mode _bop_main_rest_on || fail 'OFF latch leaked into another job'
done
g update-ref refs/heads/main "$oldmain"
# A shallow clone cannot prove unrelated histories or cache validity.
"$REST_REAL_GIT" clone -q --depth=1 "file://$T/src" "$T/shallow"
rm -rf "$T/budget"; before=$(calls)
if reader shallow; then fail 'shallow ancestry accepted'; fi
[[ $(calls) == "$before" ]] || fail 'shallow reader called REST'
# The cheaper stale-main alternative has the same semantics for either ref, but
# the old comment's "only more paths" claim is not universal: a revert can vanish.
g reset -q --hard "$main"; g checkout -qb revert
printf 'base\n' > "$T/src/README"; commit revert; reverted=$(g rev-parse HEAD)
[[ $(g diff --name-only "$main" "$reverted" -- README) == README ]] || fail 'revert fixture'
[[ -z $(g diff --name-only "$base" "$reverted" -- README) ]] || fail 'stale-main counterexample'
echo 'stale-main alternative: reverting README to the cached version is missed against that older merge-base'
echo 'batch map REST main: all checks passed'
