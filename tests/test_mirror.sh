#!/usr/bin/env bash
# Offline real Git bundles/repos plus transport stubs, as in test_batch_setup.sh/test_ws_cache_fetch.sh.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export FX=$T REAL_GIT=$(command -v git) REAL_CP=$(command -v cp) GIT_ALLOW_PROTOCOL=file
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
mkdir -p "$T/bin" "$T/store" "$T/mnt/oma" "$T/workspace" "$T/runtime"
cat > "$T/bin/git" <<'GIT'
#!/usr/bin/env bash
[[ $* != *" remote get-url "* ]] || exec "$REAL_GIT" "$@"
for a in "$@"; do
  case "$a" in
    fetch)
      echo "fetch $*" >> "$FX/calls"
      [[ ${FAIL_FETCH:-0} != 1 ]] || exit 128
      [[ ${NOOP_FETCH:-0} != 1 ]] || exit 0 ;;
    ls-remote)
      echo "ls-remote $*" >> "$FX/calls"
      if [[ ${TIP_MISMATCH:-0} == 1 ]]; then printf '%040d\trefs/heads/main\n' 1; exit 0; fi ;;
    sparse-checkout) [[ ${FAIL_SPARSE:-0} != 1 ]] || exit 128 ;;
    clone)
      if [[ $* == *'https://github.com/o/r'* ]]; then echo github-clone >> "$FX/calls"; fi ;;
  esac
done
exec "$REAL_GIT" -c "url.file://$FX/origin.git.insteadOf=https://github.com/o/r" "$@"
GIT
cat > "$T/bin/curl" <<'CURL'
#!/usr/bin/env bash
out=; limit=; url=${!#}
while (( $# )); do
  case "$1" in
    --output) out=$2; shift;;
    --max-filesize) limit=$2; shift;;
  esac
  shift
done
name=${url##*/}; echo "download $name" >> "$FX/calls"
if [[ ${CURL_FAIL_ONCE:-0} == 1 && ! -f $FX/curl.failed ]]; then touch "$FX/curl.failed"; exit 22; fi
[[ -f $FX/store/$name ]] || exit 22
[[ $(wc -c < "$FX/store/$name") -le $limit ]] || exit 63
cp "$FX/store/$name" "$out"
CURL
cat > "$T/bin/sleep" <<'SLEEP'
#!/usr/bin/env bash
echo "sleep $*" >> "$FX/calls"
SLEEP
cat > "$T/bin/sudo" <<'SUDO'
#!/usr/bin/env bash
exec "$@"
SUDO
cat > "$T/bin/cp" <<'COPY'
#!/usr/bin/env bash
if [[ ${FAIL_PUBLISH:-0} == 1 && $1 == */main.bundle ]]; then exit 1; fi
exec "$REAL_CP" "$@"
COPY
chmod +x "$T/bin/"*
export PATH="$T/bin:$PATH"
git init -q --bare -b main "$T/origin.git"
git -C "$T/origin.git" config uploadpack.allowFilter true
git init -q -b main "$T/seed"
mkdir -p "$T/seed/tools" "$T/seed/data" "$T/seed/.github" "$T/seed/proofs"
printf 'old\n' > "$T/seed/tools/tool.sh"
printf 'data\n' > "$T/seed/data/a"
printf 'rules\n' > "$T/seed/.github/a"
printf 'excluded blob\n' > "$T/seed/proofs/excluded"
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm initial
git -C "$T/seed" tag ignore-tag
git -C "$T/seed" branch ignore-branch
git -C "$T/seed" push -q "$T/origin.git" main ignore-branch --tags
snapshot() {
  OMA_MIRROR_STATE="$T/state" OMA_MIRROR_STORE=path OMA_MIRROR_PATH="$T/store" OMA_MIRROR_REPO="file://$T/origin.git" \
    bash "$ROOT/tools/mirror_snapshot.sh" > "$T/producer.log" 2>&1
}
snapshot || fail "initial producer: $(cat "$T/producer.log")"
[[ $(git -C "$T/state/main.git" for-each-ref --format='%(refname)') == refs/heads/main ]] || fail 'producer fetched other refs'
[[ -z $(git -C "$T/state/main.git" config --get remote.origin.partialclonefilter) ]] || fail 'producer is filtered'
[[ ! -f $T/state/main.git/shallow ]] || fail 'producer is shallow'
OLD=$(git -C "$T/seed" rev-parse main)
cp "$T/store/manifest.json" "$T/old-manifest"
# Cache fixture at the snapshot; no blobs, no index. GitHub then advances beyond the bundle.
git clone -q --single-branch --branch main --no-tags --filter=blob:none --no-checkout "file://$T/origin.git" "$T/cache"
git -C "$T/cache" remote set-url origin https://github.com/o/r
printf 'new tool\n' > "$T/seed/tools/tool.sh"
git -C "$T/seed" add -A; git -C "$T/seed" commit -qm delta
git -C "$T/seed" push -q "$T/origin.git" main
TIP=$(git -C "$T/seed" rev-parse main)
export WS="$T/mnt/oma/ws" URL=https://github.com/o/r GITHUB_WORKSPACE="$T/workspace" RUNNER_TEMP="$T/runtime"
export OMA_MIRROR_URL=https://mirror.invalid GITHUB_OUTPUT="$T/output"
export TODAY=$(date -u +%Y%m%d) RESTORED="oma-ws-v1-$(date -u +%Y%m%d)"
reset_run() {
  rm -rf "$WS" "$GITHUB_WORKSPACE"; mkdir -p "$GITHUB_WORKSPACE"
  : > "$T/calls"; : > "$GITHUB_OUTPUT"
  cp "$T/old-manifest" "$T/store/manifest.json"
}
run() { RC=0; env "$@" bash "$ROOT/tools/ws_mirror_fetch.sh" mirror > "$T/log" 2>&1 || RC=$?; }
reset_run; run
(( RC == 0 )) && grep -qx ok=1 "$GITHUB_OUTPUT" || fail "bundle clone: $(cat "$T/log")"
[[ $(git -C "$WS" rev-parse main) == "$TIP" && $(git -C "$WS" remote get-url origin) == "$URL" ]] || fail 'WS tip/origin'
[[ $(git -C "$WS" config remote.origin.partialclonefilter) == blob:none && $(git -C "$WS" config remote.origin.promisor) == true && ! -e $WS/.git/index ]] || fail 'WS shape'
[[ $(git -C "$WS" rev-parse --is-shallow-repository) == false && $(git -C "$WS" tag) == '' ]] || fail 'WS shallow/tags'
[[ $(cat "$GITHUB_WORKSPACE/tools/tool.sh") == 'new tool' && ! -e $GITHUB_WORKSPACE/proofs/excluded ]] || fail 'bootstrap sparse checkout'
[[ $(git -C "$GITHUB_WORKSPACE" remote get-url origin) == "$URL" ]] || fail 'bootstrap origin'
[[ $(git -C "$GITHUB_WORKSPACE" rev-parse --is-shallow-repository) == true ]] || fail 'bootstrap depth'
[[ $(grep -c '^fetch ' "$T/calls") == 1 && $(grep -c '^ls-remote ' "$T/calls") == 1 ]] || fail "not one delta/advertisement: $(cat "$T/calls")"
grep -q -- "--negotiation-tip=$OLD" "$T/calls" || fail 'missing negotiation tip'
# Confirm WS truly omits blobs, rather than just setting the promisor config on a full clone.
blob=$(git -C "$T/seed" rev-parse main:proofs/excluded)
GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$blob" 2>/dev/null && fail 'WS retained excluded blob'
grep -qE 'oma-source=mirror result=ok bytes=[0-9]+ seconds=[0-9]+' "$T/log" || fail 'mirror accounting'
# Two producer passes preserve the bare repo, publish a new full bundle, and retain the previous object.
touch "$T/state/main.git/producer-marker"
snapshot || fail "incremental producer: $(cat "$T/producer.log")"
[[ -f $T/state/main.git/producer-marker && $(git -C "$T/state/main.git" rev-parse main) == "$TIP" ]] || fail 'bare repo replaced'
oldsha=$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["sha256"])' "$T/old-manifest")
[[ -f $T/store/$oldsha.bundle ]] || fail 'old publication removed'
# Failed producer fetch never publishes a fresh timestamp for an old snapshot.
cp "$T/store/manifest.json" "$T/current-manifest"
FAIL_FETCH=1 snapshot && fail 'failed producer fetch accepted'
cmp -s "$T/current-manifest" "$T/store/manifest.json" || fail 'failed snapshot published'
FAIL_PUBLISH=1 snapshot && fail 'failed path upload accepted'
cmp -s "$T/current-manifest" "$T/store/manifest.json" || fail 'manifest replaced after failed bundle upload'
mutate() { python3 - "$T/store/manifest.json" "$1" <<'PY'
import datetime, json, sys
p, case = sys.argv[1:]
m = json.load(open(p))
if case == 'sha': m['sha256'] = '0' * 64
elif case == 'size': m['size'] += 1
elif case == 'tip': m['tip_sha'] = '1' * 40
elif case == 'stale': m['created_at'] = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(hours=7)).strftime('%Y-%m-%dT%H:%M:%SZ')
elif case == 'future': m['created_at'] = '2099-01-01T00:00:00Z'
json.dump(m, open(p, 'w'))
PY
}
reset_run; mutate sha; cp "$T/store/$oldsha.bundle" "$T/store/$(printf '%064d' 0).bundle"; run
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && grep -q 'sha256 mismatch' "$T/log" || fail "bad sha: $(cat "$T/log")"
! grep -qE '^(fetch|ls-remote)' "$T/calls" || fail 'bad sha contacted GitHub'
for bad in stale future size tip; do
  reset_run; mutate "$bad"; run
  (( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] || fail "$bad accepted: $(cat "$T/log")"
  ! grep -qE '^(fetch|ls-remote)' "$T/calls" || fail "$bad contacted GitHub"
  if [[ $bad == stale || $bad == future ]]; then
    [[ $(grep -c '^download ' "$T/calls") == 1 ]] || fail "$bad downloaded bundle"
  fi
done
reset_run; run TIP_MISMATCH=1
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && grep -q 'GitHub tip mismatch' "$T/log" || fail "tip mismatch: $(cat "$T/log")"
reset_run; run NOOP_FETCH=1
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && grep -q 'GitHub tip mismatch' "$T/log" || fail 'fetch did not reach tip accepted'
reset_run; run FAIL_FETCH=1
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && [[ $(grep -c '^fetch ' "$T/calls") == 1 ]] || fail 'mirror retried delta or accepted failed fetch'
reset_run; run CURL_FAIL_ONCE=1
(( RC == 0 )) && grep -q '^sleep ' "$T/calls" || fail 'download retry/backoff'
# An internally valid unrelated bundle cannot authorize main, even if its checksum and advertised tip agree.
git init -q -b main "$T/unrelated"
echo unrelated > "$T/unrelated/a"; git -C "$T/unrelated" add -A; git -C "$T/unrelated" commit -qm unrelated
git -C "$T/unrelated" bundle create "$T/unrelated.bundle" main
reset_run
python3 - "$T" <<'PY'
import hashlib, json, pathlib, subprocess, sys
p = pathlib.Path(sys.argv[1]); b = (p / 'unrelated.bundle').read_bytes(); sha = hashlib.sha256(b).hexdigest()
m = json.loads((p / 'store/manifest.json').read_text()); m.update(sha256=sha, size=len(b), tip_sha=subprocess.check_output(['git', '-C', str(p / 'unrelated'), 'rev-parse', 'main'], text=True).strip())
(p / 'store' / (sha + '.bundle')).write_bytes(b); (p / 'store/manifest.json').write_text(json.dumps(m))
PY
run
(( RC != 0 )) && [[ ! -s $GITHUB_OUTPUT ]] && grep -q 'not on GitHub main' "$T/log" || fail "unrelated mirror accepted: $(cat "$T/log")"

# Execute the workflow's actual bootstrap run blocks and if expressions, with cache/checkout actions simulated.
python3 -I - "$ROOT" "$T" <<'PY' || fail 'workflow fallback integration'
import json, os, pathlib, re, shutil, subprocess, sys
root, t = map(pathlib.Path, sys.argv[1:])
s = (root / '.github/workflows/batch-pr.yml').read_text().split('  batch:\n', 1)[1].split('  setup_retry:\n', 1)[0]
steps = {}
for block in re.split(r'^      - ', s, flags=re.M)[1:]:
    match = re.search(r'^        id: (\S+)', block, re.M)
    if not match: continue
    id = match[1]
    condition = re.search(r'^        if: \$\{\{ (.*) \}\}', block, re.M)
    run = re.search(r'^        run: (.*)(?:\n|$)', block, re.M)
    script = ''
    if run:
        script = run[1]
        if script == '|':
            script = '\n'.join(line[10:] for line in block[run.end():].splitlines() if line.startswith('          ') or not line)
    steps[id] = (condition[1] if condition else 'True', script, block)
order = list(steps)
assert order.index('mirror') < order.index('mirror_cache') < order.index('mirror_cache_use') < order.index('co1')
assert "env.OMA_MIRROR_URL == ''" in steps['ws_cache'][0]
assert "steps.mirror_cache_use.outputs.stale != '1'" in steps['ws_room'][0]

def scenario(name, mirror=True, good=True, cache=True, stale=False, damaged=False, sparse_fail=False):
    for path in (t / 'mnt/oma/ws', t / 'workspace'):
        shutil.rmtree(path, ignore_errors=True)
    (t / 'workspace').mkdir()
    (t / 'calls').write_text('')
    manifest = json.loads((t / 'old-manifest').read_text())
    if not good: manifest['created_at'] = '2000-01-01T00:00:00Z'
    (t / 'store/manifest.json').write_text(json.dumps(manifest))
    values = {'env.OMA_MIRROR_URL': 'https://mirror.invalid' if mirror else ''}
    visited = []; logs = []
    env = dict(os.environ, OMA_MIRROR_URL=values['env.OMA_MIRROR_URL'], NOLOCAL='1', FAIL_FETCH='1' if stale else '0', FAIL_SPARSE='1' if sparse_fail else '0')
    for id in ('mirror_boot', 'mirror', 'mirror_cache', 'mirror_cache_use', 'co1'):
        cond, script, block = steps[id]
        expr = re.sub(r'(?:env|steps)\.[a-zA-Z0-9_.-]+', lambda m: repr(values.get(m[0], '')), cond).replace('&&', ' and ').replace('||', ' or ')
        if not eval(expr, {'__builtins__': {}}, {}): continue
        visited.append(id)
        if id == 'mirror_cache':
            if cache:
                (t / 'mnt/oma/ws').mkdir(parents=True, exist_ok=True)
                shutil.copytree(t / 'cache/.git', t / 'mnt/oma/ws/.git')
                if damaged: (t / 'mnt/oma/ws/.git/index').write_text('bad index')
                values['steps.mirror_cache.outputs.cache-matched-key'] = env['RESTORED']
            continue
        if id == 'co1': continue  # the real GitHub action must only be reached after both misses
        script = script.replace('/mnt/oma', str(t / 'mnt/oma'))
        output = t / 'integration-output'; output.write_text('')
        rc = subprocess.run(['bash', '-e', '-o', 'pipefail', '-c', script], env={**env, 'GITHUB_OUTPUT': str(output)}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        logs.append((id, rc.returncode, rc.stdout))
        if id == 'mirror_boot': assert rc.returncode == 0, rc.stdout
        for line in output.read_text().splitlines():
            key, value = line.split('=', 1); values[f'steps.{id}.outputs.{key}'] = value
    want = ['mirror_boot', 'mirror'] if mirror and good and not stale else (
        ['co1'] if not mirror else ['mirror_boot', 'mirror', 'mirror_cache'] + (['mirror_cache_use'] if cache else ['co1']))
    if damaged or sparse_fail: want += ['co1']
    assert visited == want, (name, visited, want, logs)
    if sparse_fail:
        assert values['steps.mirror_cache_use.outputs.ws_ok'] == '1', logs
    if stale:
        assert values['steps.mirror_cache_use.outputs.stale'] == '1'
    print('workflow:', name, '->', ', '.join(visited))
scenario('mirror success')
scenario('mirror stale, cache hit', good=False)
scenario('mirror stale, cache miss, GitHub', good=False, cache=False)
scenario('cache fetch unavailable, keep stale', good=False, stale=True)
scenario('damaged cache, GitHub', good=False, damaged=True)
scenario('bootstrap unavailable, preserve usable WS', good=False, sparse_fail=True)
scenario('unset rollback', mirror=False)
# Embedded code is exactly the locally tested tools, so no stale/mutable downloaded bootstrap is involved.
for name in ('ws_mirror_fetch.sh', 'ws_cache_fetch.sh'):
    assert (t / 'runtime/oma-bootstrap' / name).read_bytes() == (root / 'tools' / name).read_bytes()
PY
python3 "$ROOT/tools/mirror_workflow.py" --check || fail 'generated bootstrap stale'
node --experimental-strip-types --no-warnings --test "$ROOT/tests/mirror-store.test.mjs" || fail 'store adapters'
if (( FAILS )); then echo "test_mirror: $FAILS failure(s)"; exit 1; fi
echo 'test_mirror: all passed'
