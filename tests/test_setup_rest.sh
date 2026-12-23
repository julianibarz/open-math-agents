#!/usr/bin/env bash
# Offline integration: execute the workflow's actual inline scripts, with real Git and file:// REST fixtures.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
fail() { echo "FAIL: $*" >&2; [[ ! -f $T/out ]] || tail -20 "$T/out" >&2; exit 1; }
export FX=$T REAL_GIT=$(command -v git) REAL_CURL=$(command -v curl) REAL_TIMEOUT=$(command -v timeout)
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE='1797900000 +0530' GIT_COMMITTER_DATE='1797900000 -0700'
export GH_TOKEN=setup-fixture-secret GITHUB_REPOSITORY=o/r REPO=o/r GITHUB_API_URL="file://$T/api"
export RUNNER_TEMP=$T/temp GITHUB_WORKSPACE=$T/workspace GITHUB_ENV=$T/env GITHUB_OUTPUT=$T/output
mkdir -p "$T/bin" "$RUNNER_TEMP" "$GITHUB_WORKSPACE"
# No YAML dependency: the named block scalars are the exact scripts executed by the workflow.
python3 -I - "$here/.github/workflows/batch-pr.yml" "$T" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
for name, target in [("Main's checkout over REST", 'checkout.sh'), ("Main's work tree over REST", 'tree.sh')]:
    step = text.split('      - name: ' + name + '\n', 1)[1].split('      - ', 1)[0]
    assert "vars.SETUP_REST == '1'" in step and 'GH_TOKEN: ${{ github.token }}' in step
    body = step.split('        run: |\n', 1)[1]
    lines = []
    for line in body.splitlines():
        if not line.startswith('          '): break
        lines.append(line[10:])
    pathlib.Path(sys.argv[2], target).write_text('\n'.join(lines) + '\n')
assert text.count("&& vars.SETUP_REST != '1'") == 6
stagger = text.split('      - name: Stagger the checkout\n', 1)[1].split('      - name: ', 1)[0]
assert 'SETUP_REST' not in stagger
assert text.index('      - name: Stagger the checkout') < text.index("      - name: Main's checkout over REST")
bootstrap = text.split("      - name: Main's checkout over REST\n", 1)[1].split('      - ', 1)[0]
worktree = text.split("      - name: Main's work tree over REST\n", 1)[1].split('      - ', 1)[0]
assert int(re.search(r'timeout-minutes: (\d+)', bootstrap)[1]) * 60 >= 2 * (4 * 60 + 3 * 240) + 4 * 600 + 3 * 240 + 600
assert int(re.search(r'timeout-minutes: (\d+)', worktree)[1]) * 60 >= 4 * 600 + 3 * 240 + 600
assert 'SETUP_REST_REPO: ${{ steps.setup_rest.outputs.repo }}' in worktree
cleanup = text.split('      - name: Remove REST setup objects\n', 1)[1].split('      - ', 1)[0]
assert "always() && vars.SETUP_REST == '1'" in cleanup
pathlib.Path(sys.argv[2], 'cleanup.sh').write_text(cleanup.split("        run: '", 1)[1].split("'\n", 1)[0] + '\n')
assert "if: ${{ success() && vars.SETUP_REST != '1' }}" in text
PY
cat > "$T/bin/git" <<'STUB'
#!/usr/bin/env bash
if [[ " $* " == *" fetch "* ]]; then
  echo "$*" >> "$FX/fetches"
  [[ ${FETCH_OK:-0} == 1 ]] || { echo 'error: HTTP 429' >&2; exit 128; }
  exec "$REAL_GIT" -c "url.file://$FX/origin.insteadOf=https://github.com/o/r" "$@"
fi
exec "$REAL_GIT" "$@"
STUB
cat > "$T/bin/curl" <<'STUB'
#!/usr/bin/env bash
config=$(cat)
[[ $config == "header = \"Authorization: Bearer $GH_TOKEN\"" && " $* " == *' -K - '* && $* != *"$GH_TOKEN"* ]] || exit 90
[[ ${!#} == "file://$FX/api/"* ]] || exit 91  # no network, even on a broken test
printf '%s\n' "$*" >> "$FX/calls"
if [[ ${!#} == *'/tarball/'* ]] && (( $(grep -c /tarball/ "$FX/calls") <= ${ARCHIVE_FAILS:-0} )); then
  header= output=
  for (( i=1; i <= $#; i++ )); do
    case ${!i} in
      --dump-header) j=$((i + 1)); header=${!j} ;;
      --output) j=$((i + 1)); output=${!j} ;;
    esac
  done
  [[ -n $header && -n $output ]] || exit 93
  printf 'HTTP/2 %s\r\n' "${ARCHIVE_STATUS:-429}" > "$header"
  [[ -z ${RETRY_AFTER:-} ]] || printf 'rEtRy-AfTeR: %s\r\n' "$RETRY_AFTER" >> "$header"
  printf 'interrupted transfer' > "$output"
  exit "${ARCHIVE_EXIT:-22}"
fi
exec "$REAL_CURL" "$@" <<< "$config"
STUB
cat > "$T/bin/timeout" <<'STUB'
#!/usr/bin/env bash
[[ " $* " != *' fetch '* ]] || echo "$*" >> "$FX/caps"
exec "$REAL_TIMEOUT" "$@"
STUB
printf '#!/usr/bin/env bash\necho "$*" >> "$FX/waits"\n' > "$T/bin/sleep"
printf '#!/usr/bin/env bash\nexit 92\n' > "$T/bin/gh"  # lane_rest_on requires gh; setup must not call it
chmod +x "$T/bin/"*; export PATH="$T/bin:$PATH"
"$REAL_GIT" init -q -b main "$T/seed"
mkdir -p "$T/seed/"{tools,data,.github,statements,reductions,proofs,other}
printf '#!/usr/bin/env bash\necho never-executed\n' > "$T/seed/tools/run.sh"; chmod +x "$T/seed/tools/run.sh"
printf 'quoted\n' > "$T/seed/tools/a \"b\\c"; ln -s run.sh "$T/seed/tools/link"
echo root > "$T/seed/README.md"; echo hidden > "$T/seed/.rootfile"
echo '{}' > "$T/seed/data/catalog.json"; echo workflow > "$T/seed/.github/example.yml"
echo old > "$T/seed/statements/s.lean"; echo r > "$T/seed/reductions/r.lean"
echo proof > "$T/seed/proofs/p.lean"; echo ignored > "$T/seed/other/file"
"$REAL_GIT" -C "$T/seed" add -A; "$REAL_GIT" -C "$T/seed" commit -qm base
base=$("$REAL_GIT" -C "$T/seed" rev-parse HEAD)
echo new > "$T/seed/statements/s.lean"; "$REAL_GIT" -C "$T/seed" commit -qam main
main=$("$REAL_GIT" -C "$T/seed" rev-parse HEAD)
echo off > "$T/seed/.github/lanes-rest-off"
"$REAL_GIT" -C "$T/seed" add .github/lanes-rest-off; "$REAL_GIT" -C "$T/seed" commit -qm off
off=$("$REAL_GIT" -C "$T/seed" rev-parse HEAD)
"$REAL_GIT" -C "$T/seed" branch off
"$REAL_GIT" -C "$T/seed" reset -q --hard "$main"
"$REAL_GIT" clone -q --bare "$T/seed" "$T/origin"
"$REAL_GIT" -C "$T/origin" config uploadpack.allowFilter true
"$REAL_GIT" -C "$T/origin" config uploadpack.allowAnySHA1InWant true
# Responses from actual commit bytes, with a genuine signed-commit representation as an additional case.
python3 -I - "$T" "$REAL_GIT" "$base" "$main" "$off" <<'PY'
import json, pathlib, subprocess, sys, time
root, git, base, main, off = sys.argv[1:]; root = pathlib.Path(root)
run = lambda *a, **kw: subprocess.check_output([git, '-C', str(root / 'seed'), *a], **kw)
raw = run('cat-file', 'commit', main).decode(); head, body = raw.split('\n\n', 1)
signature = '-----BEGIN PGP SIGNATURE-----\nfixture\n-----END PGP SIGNATURE-----\n'
signed = []
lines = signature.rstrip('\n').replace('\n', '\n ')
for end in ('', '\n ', '\n \n '):
    signed.append(run('hash-object', '-t', 'commit', '-w', '--stdin', input=(head + '\ngpgsig ' + lines + end + '\n\n' + body).encode()).decode().strip())
(root / 'signed').write_text('\n'.join(signed) + '\n')
api = root / 'api/repos/o/r'
for d in ('git/ref/heads', 'git/commits', 'tarball'): (api / d).mkdir(parents=True, exist_ok=True)
for oid in (base, main, off, *signed):
    header, body = run('cat-file', 'commit', oid).decode().split('\n\n', 1)
    j = dict(sha=oid, parents=[], message=body.rstrip('\n')); payload = []
    for line in header.split('\n'):
        key, _, value = line.partition(' ')
        if key in ('gpgsig', ''): continue
        payload.append(line)
        if key == 'tree': j['tree'] = dict(sha=value)
        elif key == 'parent': j['parents'].append(dict(sha=value))
        else:
            who, at, zone = value.rsplit(' ', 2); name, mail = who[:-1].split(' <')
            j[key] = dict(name=name, email=mail, date=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(int(at))))
    if oid in signed: j['verification'] = dict(payload='\n'.join(payload) + '\n\n' + body, signature=signature)
    (api / 'git/commits' / oid).write_text(json.dumps(j))
    (api / 'tarball' / oid).write_bytes(run('archive', '--format=tar.gz', '--prefix=repo/', oid))
(api / 'git/ref/heads/main').write_text(json.dumps(dict(object=dict(sha=main))))
PY
api=$T/api/repos/o/r
reset_logs() { : > "$T/calls"; : > "$T/fetches"; : > "$T/waits"; : > "$T/caps"; : > "$T/trace"; export GIT_TRACE2_EVENT=$T/trace; }
no_fetch() {
  [[ ! -s $T/fetches ]] || fail 'explicit Git fetch'
  python3 -I - "$T/trace" <<'PY' || fail 'internal lazy fetch/upload-pack'
import json, sys
for line in open(sys.argv[1]):
    event = json.loads(line)
    if event.get('event') == 'child_start':
        assert not any('fetch' == a or 'upload-pack' in a or 'remote-http' in a for a in event.get('argv', [])), event
PY
}
checkout() {
  reset_logs; rm -f "$GITHUB_ENV"; : > "$GITHUB_OUTPUT"
  local rc=0
  bash -e "$T/checkout.sh" > "$T/out" 2>&1 || rc=$?
  bootstrap_repo=$(sed -n 's/^repo=//p' "$GITHUB_OUTPUT")
  if (( rc )); then [[ -z $(ls -A "$RUNNER_TEMP") ]] || fail 'failed bootstrap left scratch'; fi
  return "$rc"
}
clean_bootstrap() { SETUP_REST_REPO=$bootstrap_repo bash -e "$T/cleanup.sh"; }
retry_bounds() {
  [[ $(wc -l < "$T/waits") == 3 ]] || fail 'not three retry waits'
  awk 'NR == 1 && ($1 < 30 || $1 > 60) {exit 1} NR == 2 && ($1 < 60 || $1 > 120) {exit 1} NR == 3 && ($1 < 120 || $1 > 240) {exit 1}' "$T/waits" || fail 'REST jitter bounds'
}
# Wrong commit and wrong archive tree: not one workspace file is written, and no Git fallback.
cp "$api/git/commits/$main" "$T/commit.good"; cp "$api/tarball/$main" "$T/archive.good"
python3 -I - "$api/git/commits/$main" <<'PY'
import json, sys
p=sys.argv[1]; j=json.load(open(p)); j['message'] += '!'; open(p,'w').write(json.dumps(j))
PY
checkout && fail 'accepted bad commit'
grep -q 'main commit id mismatch' "$T/out" || fail 'bad commit reason'
[[ -z $(ls -A "$GITHUB_WORKSPACE") && $(wc -l < "$T/calls") == 2 ]] || fail 'bad commit wrote files/read archive'
no_fetch; cp "$T/commit.good" "$api/git/commits/$main"
cp "$api/tarball/$base" "$api/tarball/$main"
checkout && fail 'accepted bad tree'
grep -q 'main archive tree id mismatch' "$T/out" || fail 'bad tree reason'
[[ -z $(ls -A "$GITHUB_WORKSPACE") && ! -e $GITHUB_ENV ]] || fail 'bad tree wrote workspace/env'
no_fetch; cp "$T/archive.good" "$api/tarball/$main"
# A truncated gzip cannot leave workspace files either.
python3 -I - "$api/tarball/$main" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]); data=p.read_bytes(); p.write_bytes(data[:len(data)//2])
PY
checkout && fail 'accepted truncated archive'
[[ -z $(ls -A "$GITHUB_WORKSPACE") ]] || fail 'truncated archive wrote files'
no_fetch; cp "$T/archive.good" "$api/tarball/$main"
# The valid checkout is sparse, preserving modes, symlinks and unusual names. Three calls, token only on curl stdin.
checkout || fail 'valid checkout'; no_fetch
[[ $(wc -l < "$T/calls") == 3 && -x $GITHUB_WORKSPACE/tools/run.sh && -L $GITHUB_WORKSPACE/tools/link ]] || fail 'checkout calls/modes'
[[ -f $GITHUB_WORKSPACE/.rootfile && -f $GITHUB_WORKSPACE/.github/example.yml && ! -e $GITHUB_WORKSPACE/statements && ! -e $GITHUB_WORKSPACE/proofs && ! -e $GITHUB_WORKSPACE/other ]] || fail 'checkout sparse selection'
cmp "$T/seed/tools/a \"b\\c" "$GITHUB_WORKSPACE/tools/a \"b\\c" || fail 'quoted path'
! grep -F "$GH_TOKEN" "$T/out" "$T/calls" "$T/trace" "$GITHUB_ENV" || fail 'token leaked'
! grep -q '^GIT_NO_LAZY_FETCH=' "$GITHUB_ENV" || fail 'lazy-fetch environment leaked'
[[ $(cat "$GITHUB_ENV") == SETUP_REST=1 ]] || fail 'setup changed the later steps environment'
( export GIT_NO_LAZY_FETCH=0 GIT_TERMINAL_PROMPT=1 GIT_LFS_SKIP_SMUDGE=0
  source "$GITHUB_ENV"
  [[ $GIT_NO_LAZY_FETCH == 0 && $GIT_TERMINAL_PROMPT == 1 && $GIT_LFS_SKIP_SMUDGE == 0 ]]
) || fail 'setup overwrote inherited Git environment'
set -a; source "$GITHUB_ENV"; set +a
[[ $SETUP_REST == 1 && -z ${GIT_NO_LAZY_FETCH+x} && -d $bootstrap_repo/.git && ! -e $bootstrap_repo/main.tgz ]] || fail 'setup environment/archive lifetime'
! grep -rqaF "$GH_TOKEN" "$bootstrap_repo" "$GITHUB_WORKSPACE" || fail 'token stored in checkout'
grep -q 'core.compression=1.*fast-import.*--depth=0' "$T/trace" || fail 'bootstrap fast-import options'
clean_bootstrap; [[ ! -e $bootstrap_repo ]] || fail 'always cleanup failed'
# All three signed-commit gpgsig endings supported by api_objects.py, including two trailing space-only lines.
i=0
while read -r signed; do
  printf '{"object":{"sha":"%s"}}\n' "$signed" > "$api/git/ref/heads/main"
  GITHUB_WORKSPACE=$T/signed-work-$((++i)); export GITHUB_WORKSPACE; mkdir "$GITHUB_WORKSPACE"
  checkout || fail "signed checkout variant $i"; no_fetch; clean_bootstrap
done < "$T/signed"
printf '{"object":{"sha":"%s"}}\n' "$main" > "$api/git/ref/heads/main"
GITHUB_WORKSPACE=$T/workspace; export GITHUB_WORKSPACE
# Bootstrap transport retries: recover on the fourth attempt; exhaustion cannot write files or use Git.
ARCHIVE_FAILS=3 ARCHIVE_STATUS=503 checkout || fail 'bootstrap 503 recovery'; no_fetch; retry_bounds
[[ $(grep -c /tarball/ "$T/calls") == 4 ]] || fail 'bootstrap retry count'
clean_bootstrap
ARCHIVE_FAILS=1 ARCHIVE_EXIT=18 checkout || fail 'bootstrap interrupted-transfer recovery'; no_fetch
[[ $(grep -c /tarball/ "$T/calls") == 2 && $(wc -l < "$T/waits") == 1 ]] || fail 'bootstrap interrupted-transfer retries'
clean_bootstrap
ARCHIVE_FAILS=1 RETRY_AFTER=170 checkout || fail 'bootstrap Retry-After seconds'; no_fetch
[[ $(cat "$T/waits") == 170 ]] || fail 'bootstrap Retry-After ignored'; clean_bootstrap
retry_date=$(python3 -I -c 'import email.utils,time; print(email.utils.formatdate(time.time() + 180, usegmt=True))')
ARCHIVE_FAILS=1 RETRY_AFTER="$retry_date" checkout || fail 'bootstrap Retry-After date'; no_fetch
awk '$1 < 160 || $1 > 180 {exit 1}' "$T/waits" || fail 'bootstrap Retry-After date ignored'; clean_bootstrap
GITHUB_WORKSPACE=$T/refused-work; export GITHUB_WORKSPACE; mkdir "$GITHUB_WORKSPACE"
ARCHIVE_FAILS=4 RETRY_AFTER=999999 checkout && fail 'bootstrap accepted exhausted retries'; no_fetch
[[ $(grep -c /tarball/ "$T/calls") == 4 && $(wc -l < "$T/waits") == 3 && -z $(ls -A "$GITHUB_WORKSPACE") ]] || fail 'bootstrap exhaustion budget/workspace'
awk '$1 != 240 {exit 1}' "$T/waits" || fail 'bootstrap Retry-After not capped'
GITHUB_WORKSPACE=$T/workspace; export GITHUB_WORKSPACE
checkout || fail 'bootstrap for stale tree'
# Real blobless clones, then an unreachable origin. Trace2 observes internal fetch children as well as the shim.
clone_at() {
  unset GIT_TRACE2_EVENT
  rm -rf "$T/ws"
  "$REAL_GIT" -C "$T/origin" update-ref refs/heads/main "$1"
  "$REAL_GIT" clone -q --single-branch --branch main --filter=blob:none --no-checkout "file://$T/origin" "$T/ws"
  "$REAL_GIT" -C "$T/ws" config remote.origin.url "file://$T/unreachable"
  [[ $("$REAL_GIT" -C "$T/ws" cat-file --batch-all-objects --batch-check='%(objecttype)' | grep -c '^blob$' || :) == 0 ]] || fail 'fixture not blobless'
  export WS=$T/ws; reset_logs
}
tree_step() {
  local rc=0
  (cd "$here" && SETUP_REST_REPO=$bootstrap_repo bash -e "$T/tree.sh") > "$T/out" 2>&1 || rc=$?
  [[ -z $(ls -A "$RUNNER_TEMP") ]] || fail 'work-tree step left scratch'
  return "$rc"
}
refs() { "$REAL_GIT" -C "$WS" for-each-ref --format='%(refname) %(objectname)'; }
clone_at "$base"; refs > "$T/refs"
tree_step || fail 'stale work tree'; no_fetch
[[ $(wc -l < "$T/calls") == 1 && $(cat "$WS/statements/s.lean") == old && ! -e $WS/proofs ]] || fail 'stale files/calls'
[[ -z $("$REAL_GIT" -C "$WS" status --porcelain) ]] || fail 'stale work tree not clean'
diff "$T/refs" <(refs) || fail 'history refs refreshed from REST'
[[ $("$REAL_GIT" -C "$WS" rev-list --count main) == 1 && ! -f $WS/.git/shallow ]] || fail 'stale history changed'
[[ ! -e $bootstrap_repo ]] || fail 'unused bootstrap repository retained'
# Main equal to the bootstrap: reuse its objects, with zero REST reads and no imported synthetic commit.
checkout || fail 'bootstrap for reuse'
clone_at "$main"; refs > "$T/refs"; tree_step || fail 'reused bootstrap tree'; no_fetch
[[ ! -s $T/calls && $(cat "$WS/statements/s.lean") == new ]] || fail 'archive not reused'
diff "$T/refs" <(refs) || fail 'reused refs changed'
[[ $("$REAL_GIT" -C "$WS" cat-file --batch-all-objects --batch-check='%(objecttype)' | grep -c '^commit$') == 2 ]] || fail 'synthetic/history commit imported'
[[ ! -e $bootstrap_repo ]] || fail 'copied bootstrap repository retained'
# Stale archives use the opt-in retries, never a Git fallback, including stream failures.
clone_at "$base"; ARCHIVE_FAILS=3 ARCHIVE_STATUS=503 tree_step || fail 'stale 503 recovery'; no_fetch; retry_bounds
[[ $(wc -l < "$T/calls") == 4 && $(cat "$WS/statements/s.lean") == old ]] || fail 'stale retry contents/count'
clone_at "$base"; ARCHIVE_FAILS=1 ARCHIVE_EXIT=18 tree_step || fail 'stale interrupted transfer'; no_fetch
[[ $(wc -l < "$T/calls") == 2 && $(wc -l < "$T/waits") == 1 ]] || fail 'stale interrupted-transfer retries'
clone_at "$base"; ARCHIVE_FAILS=1 RETRY_AFTER=170 tree_step || fail 'stale Retry-After seconds'; no_fetch
[[ $(cat "$T/waits") == 170 ]] || fail 'stale Retry-After ignored'
retry_date=$(python3 -I -c 'import email.utils,time; print(email.utils.formatdate(time.time() + 180, usegmt=True))')
clone_at "$base"; ARCHIVE_FAILS=1 RETRY_AFTER="$retry_date" tree_step || fail 'stale Retry-After date'; no_fetch
awk '$1 < 160 || $1 > 180 {exit 1}' "$T/waits" || fail 'stale Retry-After date ignored'
clone_at "$base"; ARCHIVE_FAILS=4 RETRY_AFTER=999999 tree_step && fail 'stale accepted exhausted retries'; no_fetch
[[ $(wc -l < "$T/calls") == 4 && $(wc -l < "$T/waits") == 3 && ! -e $WS/statements ]] || fail 'stale exhaustion budget/workspace'
awk '$1 != 240 {exit 1}' "$T/waits" || fail 'stale Retry-After not capped'
# Default fill remains exactly one try for other callers.
clone_at "$base"
ARCHIVE_FAILS=4 GITHUB_SHA=$base bash "$here/.github/read_tree.sh" fill "$WS" > "$T/out" 2>&1 && fail 'default fill accepted refusal'
no_fetch; [[ $(wc -l < "$T/calls") == 1 && ! -s $T/waits ]] || fail 'default fill retry policy changed'
clone_at "$base"
GITHUB_SHA=$base bash "$here/.github/read_tree.sh" fill "$WS" > "$T/out" 2>&1 || fail 'default fill success changed'
no_fetch; [[ $(wc -l < "$T/calls") == 1 && ! -s $T/waits && $("$REAL_GIT" -C "$WS" show "$base:statements/s.lean") == old ]] || fail 'default fill contents/calls'
# Failed stale archive and both lane kill switches fail closed: no fallback, even a small tree, no partial checkout.
cp "$api/tarball/$base" "$T/base.good"; cp "$T/archive.good" "$api/tarball/$base"
clone_at "$base"; tree_step && fail 'bad stale archive accepted'; no_fetch
[[ ! -e $WS/statements ]] || fail 'bad archive checked out'
cp "$T/base.good" "$api/tarball/$base"
clone_at "$base"; LANES_REST=0 tree_step && fail 'LANES_REST=0 ignored'; no_fetch
[[ ! -s $T/calls ]] || fail 'REST despite kill switch'
clone_at "$off"; tree_step && fail 'lanes-rest-off file ignored'; no_fetch
[[ ! -s $T/calls ]] && grep -q '::error.*.github/lanes-rest-off' "$T/out" || fail 'cached kill file diagnostic/calls'
# Verified M can disable REST even when stale WS main has no kill file: bootstrap fails and the work-tree guard agrees.
printf '{"object":{"sha":"%s"}}\n' "$off" > "$api/git/ref/heads/main"
GITHUB_WORKSPACE=$T/kill-work; export GITHUB_WORKSPACE; mkdir "$GITHUB_WORKSPACE"
checkout && fail 'verified main kill file ignored in bootstrap'; no_fetch
grep -q '::error.*.github/lanes-rest-off' "$T/out" || fail 'verified kill file bootstrap diagnostic'
[[ -e $GITHUB_WORKSPACE/.github/lanes-rest-off && ! -e $GITHUB_ENV ]] || fail 'unverified kill file or setup enabled'
clone_at "$base"; tree_step && fail 'verified main kill file ignored for stale tree'; no_fetch
[[ ! -s $T/calls && ! -e $WS/statements ]] && grep -q '::error.*.github/lanes-rest-off' "$T/out" || fail 'verified kill file work-tree diagnostic/calls'
printf '{"object":{"sha":"%s"}}\n' "$main" > "$api/git/ref/heads/main"
GITHUB_WORKSPACE=$T/workspace; export GITHUB_WORKSPACE
# Cached-clone refresh: one 30 s Git try, stale accepted, note shared; no sleep and no REST history.
clone_at "$base"; "$REAL_GIT" -C "$WS" config remote.origin.url https://github.com/o/r
export URL=https://github.com/o/r TODAY=20261222 RESTORED=oma-ws-v1-20261222
: > "$GITHUB_OUTPUT"; bash "$here/tools/ws_cache_fetch.sh" > "$T/out" 2>&1
[[ $(wc -l < "$T/fetches") == 1 && ! -s $T/waits && ! -s $T/calls ]] || fail 'cache retry budget'
grep -q -- '^-k 20 30 git ' "$T/caps" || fail 'cache timeout'
grep -qx ok=1 "$GITHUB_OUTPUT" && grep -qx stale=1 "$GITHUB_OUTPUT" && grep -q 'ws-cache=stale-kept (1 tries)' "$T/out" || fail 'stale cache output'
[[ -s $WS/.git/oma-lane/git-refused ]] || fail 'no refusal note'
# Expired note cannot bring back the 600 s Git read during setup.
echo 1000000000 > "$WS/.git/oma-lane/git-refused"; reset_logs; tree_step || fail 'expired-note work tree'; no_fetch
# Successful refresh stays Git (local fixture transport), then no retry/note and no shallow history.
clone_at "$base"; "$REAL_GIT" -C "$WS" config remote.origin.url https://github.com/o/r
"$REAL_GIT" -C "$T/origin" update-ref refs/heads/main "$main"; : > "$GITHUB_OUTPUT"
FETCH_OK=1 bash "$here/tools/ws_cache_fetch.sh" > "$T/out" 2>&1
[[ $(wc -l < "$T/fetches") == 1 && ! -s $T/waits && ! -s $T/calls && ! -e $WS/.git/oma-lane/git-refused ]] || fail 'successful fetch path'
grep -qx ok=1 "$GITHUB_OUTPUT" && ! grep -q stale "$GITHUB_OUTPUT" && [[ $("$REAL_GIT" -C "$WS" rev-parse main) == "$main" ]] || fail 'successful refresh output'
# Off: the original four attempts and jitter ranges still hold.
clone_at "$base"; "$REAL_GIT" -C "$WS" config remote.origin.url https://github.com/o/r
: > "$GITHUB_OUTPUT"; SETUP_REST=0 bash "$here/tools/ws_cache_fetch.sh" > "$T/out" 2>&1
[[ $(wc -l < "$T/fetches") == 4 && $(wc -l < "$T/waits") == 3 && ! -e $WS/.git/oma-lane/git-refused ]] || fail 'switch-off retries changed'
awk 'NR == 1 && ($1 < 45 || $1 > 75) {exit 1} NR == 2 && ($1 < 90 || $1 > 150) {exit 1} NR == 3 && ($1 < 180 || $1 > 300) {exit 1}' "$T/waits" || fail 'switch-off jitter'
echo 'test_setup_rest: ok'
