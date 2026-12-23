#!/usr/bin/env bash
# File-based Git + REST refusals. No network or live tokens.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export REST_FIXTURE=$T REST_REAL_GIT=$(command -v git)
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GITHUB_TOKEN=ghs_job_fixture GH_TOKEN=ghp_personal_fixture REPO=o/r
export BATCH_HEADS_SHARE=0 BATCH_MAP_RETRY_SLEEP=0 BATCH_MAP_MAIN_TRIES=1 BATCH_MAP_NAMED_MAX=300
export SITE_REST_CONTEXT=1 SITE_REST_MAX_CALLS=200 SITE_REST_FLOOR=3000
fail() { echo "FAIL: $*" >&2; tail -n 30 "$T"/*.log >&2 2>/dev/null || :; exit 1; }
mkdir -p "$T/root/tools" "$T/root/.github" "$T/bin"
cp "$here/tools/api_objects.py" "$here/tools/site_rest_read.py" "$T/root/tools/"
ROOT=$T/root; source "$here/tools/batch_lib.sh"
git init -q -b main "$T/src"
git -C "$T/src" config uploadpack.allowFilter true
mkdir -p "$T/src/.github" "$T/src/proofs"
printf 'use\n' > "$T/src/.github/publisher-lanes"
echo base > "$T/src/README"
git -C "$T/src" add .; git -C "$T/src" commit -qm base
BASE=$(git -C "$T/src" rev-parse HEAD)
git clone -q --no-local --single-branch "$T/src" "$T/seed"
git -C "$T/seed" update-ref refs/batch/main "$BASE"
git -C "$T/src" checkout -qb pr
echo 'theorem x : True := by trivial' > "$T/src/proofs/x.lean"
git -C "$T/src" add .; git -C "$T/src" commit -qm proof
HEAD_PR=$(git -C "$T/src" rev-parse HEAD)
git -C "$T/src" checkout -q main
mkdir -p "$T/src/statements"
echo 'theorem x : True := by trivial' > "$T/src/statements/x.lean"
git -C "$T/src" add .
echo middle > "$T/src/README"; git -C "$T/src" commit -qam middle
MIDDLE=$(git -C "$T/src" rev-parse HEAD)
echo tip > "$T/src/README"; git -C "$T/src" commit -qam tip
TIP=$(git -C "$T/src" rev-parse HEAD)
cat > "$T/bin/git" <<'SH'
#!/usr/bin/env bash
if [[ " $* " == *" ls-remote "* && -n ${REST_LOCAL_HEAD:-} ]]; then
  printf '%s\trefs/pull/1/head\n' "$REST_LOCAL_HEAD"; exit 0
fi
case " $* " in
  *" ls-remote "*|*" fetch "*)
    printf '%s\n' "$*" | sed -E 's/-C [^ ]+/-C WS/' >> "$REST_FIXTURE/git.calls"
    echo 'fatal: unable to access origin: HTTP 429; RPC failed' >&2; exit 128 ;;
esac
exec "$REST_REAL_GIT" "$@"
SH
cp "$here/tests/mock_site_rest.py" "$T/bin/curl"
chmod +x "$T/bin/git" "$T/bin/curl"; export PATH="$T/bin:$PATH"
printf 'proofs/x.lean\n' > "$T/need"
for n in $(seq 1 301); do printf '%s alice 2026-12-01T00:00:00Z\n' "$n"; done > "$T/queue"
reset_case() {
  WS="$T/ws-$1"; cp -R "$T/seed" "$WS"
  BC="$T/bc-$1"; mkdir -p "$BC"
  BATCH_MAP_KEEP="$T/cache-$1"; export WS BC BATCH_MAP_KEEP
  SITE_REST_BUDGET_DIR="$T/budget-$1"; export SITE_REST_BUDGET_DIR
  printf '{}\n' > "$T/settings"; : > "$T/calls"; : > "$T/git.calls"; : > "$T/answers"
  SITE_REST_ROUND="$1"; export SITE_REST_ROUND
}
map_case() { build_open_paths "$T/queue" "$BC/map" "$T/need" > "$T/map.out" 2> "$T/map.log"; }

# Missing/empty/malformed switch: old Git calls and map outputs identical, no
# budget/cache/ref mutations, including when the token would otherwise work.
reset_case off
map_case || fail 'off map'
cp "$T/git.calls" "$T/old.calls"
cp "$BC/map.missing" "$T/old.missing"
[[ $(wc -l < "$BC/map.missing") == 301 && ! -s $T/calls ]] || fail 'off unread'
for value in '' 'ON' 'on ' $'on\nextra' $'on\n' 'on'; do
  printf '%s' "$value" > "$ROOT/.github/site-rest-fallback"
  # on\n is the ONE valid case, exercised below.
  [[ $value != $'on\n' ]] || continue
  reset_case "off-$RANDOM"; map_case || fail 'malformed map'
  cmp "$T/git.calls" "$T/old.calls" && cmp "$BC/map.missing" "$T/old.missing" || fail 'off changed old path'
  [[ ! -s $T/calls && ! -d $BATCH_MAP_KEEP/site-rest ]] || fail 'off invoked REST'
done
echo 'PASS: exact switch / old Git and unread outputs unchanged'

printf 'on\n' > "$ROOT/.github/site-rest-fallback"
(
  unset GITHUB_TOKEN
  reset_case no_token
  site_rest_begin 2> "$T/no-token.log"
  site_rest_on 2>> "$T/no-token.log" && fail 'missing token enabled REST'
  map_case || fail 'no-token map'
  cmp "$T/git.calls" "$T/old.calls" && cmp "$BC/map.missing" "$T/old.missing" || fail 'no token changed old Git path'
  [[ ! -s $T/calls && ! -d $BATCH_MAP_KEEP/site-rest && ! -d $SITE_REST_BUDGET_DIR ]] || fail 'no token invoked REST'
  [[ $(wc -l < "$T/no-token.log") == 1 ]] || fail 'missing token not logged once'
) || fail 'no-token map parity'
echo 'PASS: no token uses switch-off Git/map behavior; logged once'

reset_case on
map_case || fail 'on map'
[[ $(wc -l < "$BC/map") == 301 && ! -s $BC/map.missing ]] || fail 'REST map incomplete'
[[ $(wc -l < "$BC/map.heads") == 301 ]] || fail 'REST heads not retained'
! grep -q '^git/trees/' "$T/calls" || fail 'small deltas unnecessarily listed whole trees'
grep -q 'over 300.*none read by name' "$T/map.log" || fail 'named cap not exercised'
[[ $(git -C "$WS" rev-parse refs/batch/main) == "$BASE" ]] || fail 'REST moved Git main'
! git -C "$WS" rev-parse --verify refs/oma/main-git 2>/dev/null || fail 'REST promoted Git marker'
REST_STORE="$BATCH_MAP_KEEP/site-rest/heads.git"
[[ $(git --git-dir="$REST_STORE" rev-parse refs/oma/main-rest) == "$TIP" ]] || fail 'REST main absent'
git --git-dir="$REST_STORE" merge-base --is-ancestor "$MIDDLE" "$TIP" || fail 'main history lost'
! git -C "$WS" cat-file -e "$TIP" 2>/dev/null || fail 'REST main polluted Git store'
[[ $(git --git-dir="$REST_STORE" rev-parse "$TIP^{tree}") == $(git -C "$T/src" rev-parse "$TIP^{tree}") ]] || fail 'main tree id'
! git -C "$WS" cat-file -e "$HEAD_PR" 2>/dev/null || fail 'REST head polluted Git store'
blob=$(git -C "$T/src" rev-parse "$HEAD_PR:proofs/x.lean")
! grep -q '^git/blobs/' "$T/calls" || fail 'map downloaded PR blobs'
! git --git-dir="$REST_STORE" cat-file -e "$blob" 2>/dev/null || fail 'map installed unused PR blob'
before=$(wc -l < "$T/calls"); SITE_REST_ROUND=warm; map_case || fail 'warm map'
after=$(wc -l < "$T/calls")
(( after - before == 5 )) || fail "immutable cache missed: $((after-before)) calls, want ref + 4 list pages"
# REST main's destination is fixed in the read store; callers cannot publish it
# to a Git/landing ref, even by explicitly supplying one.
before=$(git -C "$WS" for-each-ref --format='%(refname) %(objectname)')
site_rest_read 20 main refs/batch/main 2> "$T/destination.log" && fail 'caller chose REST main destination'
[[ $(git -C "$WS" for-each-ref --format='%(refname) %(objectname)') == "$before" ]] || fail 'REST changed checkout refs'
echo 'PASS: 301 heads, verified paths without blobs, main tip/tree/history, separate refs, warm cache'
# The two-commit main comparison is paginated to its FIRST commit, not its head.
jq -es 'any(.[] | select(type == "object"); has("base_commit") and has("merge_base_commit") and has("commits") and
  (has("head_commit") | not) and .total_commits == 2 and (.commits | length) == 1)' \
  "$T/answers" >/dev/null || fail 'real paginated compare shape not exercised'

# The successful production map fetch records main-git directly with Git,
# while a failed fetch never bootstraps/promotes it from any REST ref.
(
  reset_case git_marker
  timeout() {
    case " $* " in
      *' fetch '*'+refs/heads/main:refs/batch/main'*) shift; "$@" ;;
      *) command timeout "$@" ;;
    esac
  }
  git() {
    case " $* " in
      *' fetch '*'+refs/heads/main:refs/batch/main'*) "$REST_REAL_GIT" "$@" ;;
      *) command git "$@" ;;
    esac
  }
  map_case || fail 'Git marker map'
  [[ $(git -C "$WS" rev-parse refs/oma/main-git) == "$TIP" &&
     $(git -C "$WS" rev-parse refs/batch/main) == "$TIP" ]] || fail 'Git fetch did not record marker'
) || fail 'Git marker regression'

echo '{}' > "$T/settings"
# Shared blockers must be checked at a fresh head before deciding a hold.
printf '1\t%s\n' "$BASE" > "$BC/map.tagged"
_open_blocker_has "$BC/map" 1 proofs/x.lean 2> "$T/blocker.log" || fail 'blocker head fallback'
_open_blocker_has "$BC/map" 1 proofs/other.lean 2>> "$T/blocker.log" && fail 'absent path held as present'
reset_case partial; echo '{"pulls":300}' > "$T/settings"
map_case || fail 'partial list map'
[[ $(cat "$BC/map.missing") == 301 && ! -s $BC/map.nohead && $(wc -l < "$BC/map") == 300 ]] || fail 'omitted pull dropped'
echo 'PASS: live blocker verification, omitted heads held'

reset_case low; echo '{"remaining":2999}' > "$T/settings"
map_case || fail 'low map'
[[ $(wc -l < "$BC/map.missing") == 301 && ! -s $BC/map && $(wc -l < "$T/calls") == 1 ]] || fail 'low budget dropped/read heads'
[[ $(git -C "$WS" rev-parse refs/batch/main) == "$BASE" ]] || fail 'low moved main'
echo 'PASS: floor stops after response; all 301 heads remain unread'

for status in 403 429; do
  reset_case "http-$status"
  printf '{"status":%s,"retry":"120","remaining":2999,"curl_exit":22}\n' "$status" > "$T/settings"
  map_case || fail 'HTTP map'
  SITE_REST_ROUND=next; site_rest_read 20 main > /dev/null 2> "$T/http.log" && fail 'retry ignored'
  [[ $(wc -l < "$T/calls") == 1 && $(wc -l < "$BC/map.missing") == 301 ]] || fail 'HTTP lost wait'
  jq -e '.remaining == 2999 and .reset > now and .wait_until > now + 100' "$SITE_REST_BUDGET_DIR/o%2Fr/budget.json" >/dev/null || fail 'HTTP headers not persisted'
done
echo 'PASS: 403/429 error headers, rate reset and Retry-After honored across rounds'

reset_case secondary; echo '{"status":429,"remaining":4500,"retry":"120"}' > "$T/settings"
map_case || fail 'secondary rate limit map'
SITE_REST_ROUND=secondary_next; site_rest_read 20 main > /dev/null 2> "$T/http.log" && fail 'secondary retry ignored'
[[ $(wc -l < "$T/calls") == 1 ]] || fail 'Retry-After only enforced at low floor'
reset_case server; echo '{"status":503}' > "$T/settings"
map_case || fail '503 map'
[[ $(wc -l < "$BC/map.missing") == 301 ]] || fail '503 dropped heads'
echo 'PASS: secondary throttling above floor and REST 5xx remain unread'

for setting in bad_tree truncated; do
  reset_case "$setting"; printf '{"%s":true}\n' "$setting" > "$T/settings"
  map_case || fail 'bad tree map'
  [[ ! -s $BC/map && $(wc -l < "$BC/map.missing") == 301 ]] || fail 'bad/incomplete tree trusted'
done
echo 'PASS: wrong/truncated trees rejected'
echo '{}' > "$T/settings"; SITE_REST_ROUND=recovered
map_case || fail 'recovery after truncated tree'
[[ ! -s $BC/map.missing && $(wc -l < "$BC/map") == 301 ]] || fail 'bad tree answer poisoned later rounds'

reset_case cap; SITE_REST_MAX_CALLS=2
map_case || fail 'capped map'
(( $(wc -l < "$T/calls") == 2 )) || fail 'round cap exceeded'
[[ $(wc -l < "$BC/map.missing") == 301 ]] || fail 'cap dropped heads'
SITE_REST_MAX_CALLS=200
reset_case concurrent; SITE_REST_MAX_CALLS=2
site_rest_read 20 main > /dev/null 2> "$T/concurrent1.log" & one=$!
site_rest_read 20 main > /dev/null 2> "$T/concurrent2.log" & two=$!
wait "$one" || :; wait "$two" || :
[[ $(wc -l < "$T/calls") == 2 ]] || fail 'concurrent requests exceeded round cap'
SITE_REST_MAX_CALLS=200
reset_case redirect; echo '{"status":302}' > "$T/settings"
site_rest_read 20 main > /dev/null 2> "$T/redirect.log" && fail 'redirect accepted'
[[ $(wc -l < "$T/calls") == 1 ]] || fail 'redirect followed'
reset_case personal
GITHUB_TOKEN=ghp_personal_fixture site_rest_read 20 main > /dev/null 2> "$T/token.log" && fail 'PAT used'
GITHUB_TOKEN= site_rest_read 20 main > /dev/null 2>> "$T/token.log" && fail 'GH_TOKEN used'
[[ ! -s $T/calls && $(wc -l < "$T/token.log") == 1 ]] && grep -q 'no usable lane GITHUB_TOKEN' "$T/token.log" || fail 'token gate/log-once'
! grep -qE 'ghs_job_fixture|ghp_personal_fixture' "$T"/*.log || fail 'token logged'
echo 'PASS: call cap, no redirects, PAT/GH_TOKEN refused, tokens absent from argv/logs'

reset_case spoof_base; echo '{"spoof_merge_base":true}' > "$T/settings"
map_case || fail 'spoofed base map'
[[ ! -s $BC/map && $(wc -l < "$BC/map.missing") == 301 ]] || fail 'spoofed empty diff cleared hold'
site_rest_read 20 blocker 1 proofs/x.lean refs/batch/main > "$T/blocker" 2> "$T/spoof.log" && fail 'spoofed blocker absent'
[[ ! -s $T/blocker ]] || fail 'unverified blocker decision'
echo 'PASS: spoofed merge-base equal to head keeps map and blocker unread'
echo '{}' > "$T/settings"
map_case || fail 'compare recovery'
[[ ! -s $BC/map.missing && $(wc -l < "$BC/map") == 301 ]] || fail 'rejected comparison poisoned cache'
echo 'PASS: rejected comparison is retried and recovered on the same cache'
reset_case verified_empty
site_rest_read 20 main 2> "$T/empty-diff.log" || fail 'empty diff main'
printf '{"pull_head":"%s"}\n' "$BASE" > "$T/settings"
[[ $(site_rest_read 20 blocker 1 proofs/x.lean refs/batch/main 2>> "$T/empty-diff.log") == absent ]] || fail 'proven empty diff not accepted'
echo 'PASS: empty diff accepted only with complete ancestry and derived merge-base'

# A closed early PR must not cause pagination over thousands of unrelated PRs;
# a queue member beyond the page cap also remains unread, never nohead.
reset_case closed; echo '{"pulls":10000,"closed":[1]}' > "$T/settings"
printf '1 alice 2026-12-01T00:00:00Z\n' > "$T/small-queue"
build_open_paths "$T/small-queue" "$BC/map" "$T/need" > /dev/null 2> "$T/pages.log" || fail 'closed map'
[[ $(grep -c '^pulls?' "$T/calls") == 1 && $(cat "$BC/map.missing") == 1 && ! -s $BC/map.nohead ]] || fail 'closed pending paged or cleared'
reset_case pages; echo '{"pulls":10000}' > "$T/settings"
printf '9999 alice 2026-12-01T00:00:00Z\n' > "$T/small-queue"
build_open_paths "$T/small-queue" "$BC/map" "$T/need" > /dev/null 2> "$T/pages.log" || fail 'page cap map'
[[ $(grep -c '^pulls?' "$T/calls") == 4 && $(cat "$BC/map.missing") == 9999 ]] || fail 'page cap lost unread head'
echo 'PASS: closed/missing PRs stop paging and remain unread; four-page cap'

# One window budget across different caches, checkouts and newly minted rounds.
reset_case shared_budget; SITE_REST_MAX_CALLS=2
shared_budget=$SITE_REST_BUDGET_DIR
site_rest_read 20 main > /dev/null 2> "$T/shared1.log" & one=$!
BATCH_MAP_KEEP="$T/second-cache" SITE_REST_ROUND=second site_rest_read 20 main > /dev/null 2> "$T/shared2.log" & two=$!
wait "$one" || :; wait "$two" || :
[[ $(wc -l < "$T/calls") == 2 ]] || fail 'separate caches exceeded shared budget'
WS="$T/other-ws"; cp -R "$T/seed" "$WS"; BATCH_MAP_KEEP="$T/third-cache"; site_rest_begin
site_rest_read 20 main > /dev/null 2> "$T/shared3.log" && fail 'new round reset budget'
[[ $(wc -l < "$T/calls") == 2 ]] || fail 'new checkout reset budget'
budget_file="$shared_budget/o%2Fr/budget.json"
jq '.window_started = 0' "$budget_file" > "$T/budget-old"; mv "$T/budget-old" "$budget_file"
site_rest_read 20 main > /dev/null 2> "$T/shared4.log" || :
[[ $(wc -l < "$T/calls") == 4 ]] || fail 'elapsed window did not renew allowance'
SITE_REST_MAX_CALLS=200
for retry in 0 'Wed, 21 Oct 2015 07:28:00 GMT'; do
  reset_case "retry-$RANDOM"
  jq -n --arg r "$retry" '{status:429, remaining:4500, retry:$r}' > "$T/settings"
  site_rest_read 20 main > /dev/null 2> "$T/retry.log" && fail '429 accepted'
  site_rest_begin
  site_rest_read 20 main > /dev/null 2>> "$T/retry.log" && fail 'past/zero retry ignored'
  [[ $(wc -l < "$T/calls") == 1 ]] || fail 'zero/past Retry-After did not back off'
  jq -e '.wait_until > now + 50' "$SITE_REST_BUDGET_DIR/o%2Fr/budget.json" > /dev/null || fail 'fallback delay not saved'
done
echo 'PASS: repo budget shared across lanes/caches/rounds; window renews; zero/past Retry-After backs off'

# Deterministically exhaust the Git timeout without sleeping: SECONDS advances
# inside the shell function, exercising the former end-SECONDS failure exactly.
(
  timeout() {
    [[ ${1:-} != -k ]] || shift 2
    local seconds=$1; shift
    case " $* " in
      *' fetch '*|*' cat-file blob '*) SECONDS=$(( SECONDS + seconds + 1 )); return 124 ;;
    esac
    command timeout -k 2 "$seconds" "$@"
  }
  reset_case map_timeout
  BATCH_MAP_SECONDS=0 BATCH_MAP_DIFF_SECONDS=-1 map_case || fail 'map timeout'
  [[ ! -s $BC/map.missing && $(wc -l < "$BC/map") == 301 ]] || fail 'local Git deadline shadowed REST allowance'

  deadline=$(( $(date +%s) - 1 ))
  before=$(wc -l < "$T/calls")
  site_rest_read 20 main 2> "$T/timeout.log" && fail 'real run deadline ignored'
  [[ $(wc -l < "$T/calls") == "$before" ]] || fail 'REST exceeded run deadline'
) || fail 'separate REST allowance tests'
echo 'PASS: Git map timeouts leave REST time; actual run deadline still enforced'

# No empty-claim retry storm with REST enabled, including nongate lanes.
(
  reset_case empty_claim
  eval "$(sed -n '/^post_claim() {/,/^}/p' "$here/tools/site_lane.sh")"
  log() { :; }; sleep() { echo "$1" >> "$T/empty-sleeps"; }; backoff() { sleep 1; }
  : > "$T/empty.log"; : > "$T/empty-sleeps"
  gate=1; empty=0; empty_max=20; idle=0; landed=0
  post_claim 6 "$T/empty.log"; post_claim 6 "$T/empty.log"
  gate=0; post_claim 6 "$T/empty.log"
  [[ $(wc -l < "$T/empty-sleeps") == 3 ]] || fail 'empty claim skipped backoff'
) || fail 'empty claim backoff'
echo 'PASS: every empty REST claim backs off'

# A claim with 200 distinct missing blobs needs only verified path names. Two
# batches share that head, with a different head between them in queue order.
git -C "$T/src" checkout -qb budget-pr "$BASE"
mkdir -p "$T/src/proofs"
: > "$T/need-many"
for n in $(seq 1 200); do
  printf 'proof %s\n' "$n" > "$T/src/proofs/budget-$n.lean"
  printf 'proofs/budget-%s.lean\n' "$n" >> "$T/need-many"
done
git -C "$T/src" add .; git -C "$T/src" commit -qm '200 distinct blobs'
BUDGET_HEAD=$(git -C "$T/src" rev-parse HEAD)
git -C "$T/src" checkout -qb budget-next "$BASE"
echo next > "$T/src/next"; git -C "$T/src" add .; git -C "$T/src" commit -qm next
BUDGET_NEXT=$(git -C "$T/src" rev-parse HEAD)
git -C "$T/src" checkout -q main
printf '1 alice 2026-12-01T00:00:00Z\n2 bob 2026-12-01T00:00:00Z\n3 carol 2026-12-01T00:00:00Z\n' > "$T/budget-queue"
budget_settings() {
  jq -n --arg h "$BUDGET_HEAD" --arg next "$BUDGET_NEXT" \
    '{pulls:3, pull_heads:{"1":$h,"2":$next,"3":$h}}' > "$T/settings"
}
budget_map() { build_open_paths "$T/budget-queue" "$BC/map" "$T/need-many" > /dev/null 2> "$T/budget-map.log"; }
reset_case many_paths; budget_settings
budget_map || fail '200-file map'
[[ $(wc -l < "$BC/map") == 401 && ! -s $BC/map.missing ]] || fail '200-file map incomplete'
! grep -q '^git/blobs/' "$T/calls" || fail '200-file map fetched blobs'
(( $(wc -l < "$T/calls") < 20 )) || fail '200-file map used per-file calls'
# Stop after the second head's comparison but before its commit is available.
partial_cap=$(awk -v c="compare/$TIP...$BUDGET_NEXT?per_page=1" '$0 == c { print NR; exit }' "$T/calls")
[[ $partial_cap =~ ^[1-9][0-9]*$ ]] || fail 'second head comparison not exercised'
reset_case partial_budget; budget_settings
SITE_REST_MAX_CALLS=$partial_cap budget_map || fail 'partial budget map'
[[ $(wc -l < "$T/calls") == "$partial_cap" ]] || fail 'partial map exceeded cap'
[[ $(wc -l < "$BC/map") == 400 && $(cat "$BC/map.missing") == 2 && ! -s $BC/map.nohead ]] || fail 'cap discarded completed batches'
[[ $(wc -l < "$BC/map.heads") == 2 ]] || fail 'cap discarded verified heads'
! grep -q '^git/blobs/' "$T/calls" || fail 'partial map fetched blobs'
echo 'PASS: 200-file map uses no blob calls; mid-loop cap retains verified batches and shared heads'

(
  reset_case many_blockers; budget_settings
  BATCH_HEADS_SHARE=1
  printf '1\t%s\n' "$BASE" > "$BC/map.tagged"
  while IFS= read -r path; do
    result=$(open_blocker_first "$BC/map" "$path" 1 2>> "$T/many-blockers.log") || fail '200-file blocker'
    [[ $result == 1 ]] || fail 'wrong blocker'
  done < "$T/need-many"
  result=$(open_blocker_first "$BC/map" proofs/absent.lean 1 2>> "$T/many-blockers.log") && fail 'cached blocker held absent path'
  [[ $? == 1 && -z $result ]] || fail 'cached absence unread'
  [[ $(wc -l < "$T/calls") == 3 && $(grep -c '^pulls/1?' "$T/calls") == 1 ]] || fail 'blocker spent per-file REST calls'
  [[ $(grep -c '^site REST: blocker:' "$T/many-blockers.log") == 1 ]] || fail 'successful REST recheck repeated'
  [[ $(wc -l < "$T/git.calls") == 1 && $(wc -l < "$BC/map.recheck.rest.1") == 200 ]] || fail 'blocker recheck not retained'
  grep -qx $'1\trest\trest' "$BC/map.recheck" || fail 'REST success left unknown'
  ! grep -q '^git/blobs/' "$T/calls" || fail 'blocker downloaded blobs'

  # Rebuilding the same map clears the per-map result. A new round must see
  # the moved head, including a verified empty diff, and retain that too.
  SITE_REST_ROUND=blocker_next
  printf '{"pull_head":"%s"}\n' "$BASE" > "$T/settings"
  budget_map || fail 'rebuilt blocker map'
  [[ ! -e $BC/map.recheck && ! -e $BC/map.recheck.rest.1 ]] || fail 'rebuilt map kept stale recheck'
  printf '1\t%s\n' "$BUDGET_HEAD" > "$BC/map.tagged"
  before=$(wc -l < "$T/calls")
  while IFS= read -r path; do
    result=$(open_blocker_first "$BC/map" "$path" 1 2>> "$T/many-blockers.log") && fail 'empty diff held file'
    [[ $? == 1 && -z $result ]] || fail 'empty diff unread'
  done < "$T/need-many"
  [[ $(( $(wc -l < "$T/calls") - before )) == 2 && $(grep -c '^pulls/1?' "$T/calls") == 2 ]] || fail 'empty blocker cache or round refresh'
  [[ -f $BC/map.recheck.rest.1 && ! -s $BC/map.recheck.rest.1 ]] || fail 'empty diff not retained'
) || fail 'blocker reuse regressions'
echo 'PASS: 200 blocker checks reuse one REST recheck (3 calls); fresh round sees empty diff (2 calls)'
(
  reset_case failed_blocker; budget_settings
  budget_map || fail 'failed-blocker map'
  BATCH_HEADS_SHARE=1; SITE_REST_ROUND=blocker_fail
  printf '1\t%s\n' "$BASE" > "$BC/map.tagged"; : > "$BC/map.recheck"
  printf '{"status":404}\n' > "$T/settings"
  before=$(wc -l < "$T/calls")
  while IFS= read -r path; do
    open_blocker_first "$BC/map" "$path" 1 > /dev/null 2>> "$T/failed-blockers.log"
    [[ $? == 2 ]] || fail 'failed REST recheck did not hold'
  done < "$T/need-many"
  (( $(wc -l < "$T/calls") - before <= 3 )) || fail "failed REST recheck repeated per file ($(( $(wc -l < "$T/calls") - before )) calls)"
  grep -qx $'1\trestfail\trest' "$BC/map.recheck" || fail 'failed REST recheck not recorded'
) || fail 'failed blocker regression'
echo 'PASS: a failed REST blocker recheck holds all 200 files with at most 3 calls'

# All merge-parent commits must be present before main is advanced. Their trees
# are unnecessary to ancestry and must not turn this into an unbounded download.
git -C "$T/src" checkout -qb side "$BASE"
echo side > "$T/src/side"; git -C "$T/src" add .; git -C "$T/src" commit -qm side
SIDE=$(git -C "$T/src" rev-parse HEAD)
git -C "$T/src" checkout -q main
git -C "$T/src" merge -q --no-ff -m merge-side side
MERGE=$(git -C "$T/src" rev-parse HEAD)
reset_case merge_history
site_rest_read 20 main 2> "$T/history.log" || fail 'merge main'
REST_STORE="$BATCH_MAP_KEEP/site-rest/heads.git"
[[ $(git --git-dir="$REST_STORE" rev-parse refs/oma/main-rest) == "$MERGE" ]] || fail 'merge main not installed'
[[ $(git -C "$WS" rev-parse refs/batch/main) == "$BASE" ]] || fail 'merge moved Git main'
grep -qxF "git/commits/$SIDE?" "$T/calls" || fail 'missing second-parent commit'
side_tree=$(git -C "$T/src" rev-parse "$SIDE^{tree}")
! git --git-dir="$REST_STORE" cat-file -e "$side_tree" 2>/dev/null || fail 'unnecessary side tree downloaded'
GIT_NO_LAZY_FETCH=1 git --git-dir="$REST_STORE" rev-list --parents refs/oma/main-rest > "$T/parents" || fail 'broken rev-list'
git --git-dir="$REST_STORE" merge-base --is-ancestor "$SIDE" "$MERGE" || fail 'broken merge-base'
map_case || fail 'merge history map'
[[ $(wc -l < "$BC/map") == 301 && ! -s $BC/map.missing ]] || fail 'merge history broke map'

# Even after REST main/history reads, Git must fetch its own main; there is no
# recovery/refetch and no REST promotion. A normal local fetch supplies the trees.
"$REST_REAL_GIT" -C "$WS" fetch -q origin '+refs/heads/main:refs/batch/main' '+refs/heads/main:refs/oma/main-git'
[[ $(git -C "$WS" rev-parse refs/oma/main-git) == "$MERGE" ]] || fail 'Git marker'
GIT_NO_LAZY_FETCH=1 git -C "$WS" ls-tree -r -d "$SIDE" >/dev/null || fail 'Git fetch skipped REST-only ancestors'
! grep -q -- '--refetch' "$T/git.calls" || fail 'recovery refetch attempted'

reset_case history_cap
SITE_REST_HISTORY_MAX=1 site_rest_read 20 main 2> "$T/history.log" && fail 'history walk exceeded cap'
[[ $(git -C "$WS" rev-parse refs/batch/main) == "$BASE" ]] || fail 'incomplete history moved main'
git -C "$WS" rev-list --parents refs/batch/main >/dev/null || fail 'capped hydration broke original main'
reset_case shallow_history
printf '%s\n' "$BASE" > "$WS/.git/shallow"
site_rest_read 20 main 2> "$T/shallow.log" && fail 'REST main ignored shallow boundaries'
[[ $(git -C "$WS" rev-parse refs/batch/main) == "$BASE" && ! -s $T/calls ]] || fail 'shallow main did not wait'
echo 'PASS: isolated REST merge ancestry, bounded walks, normal Git recovery without refetch'

echo 'test_site_rest_fallback: PASS'
