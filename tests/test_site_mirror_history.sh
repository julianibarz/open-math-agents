#!/usr/bin/env bash
# Offline: real repositories/bundles and real file:// curl downloads; HTTPS/GitHub mapped to local fixtures only.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d) || exit 1
trap 'rm -rf "$T"' EXIT
export FX=$T REAL_GIT=$(command -v git) REAL_CURL=$(command -v curl)
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
mkdir -p "$T/bin" "$T/store/base" "$T/store/inc" "$T/runtime/tools" "$T/runtime/.github" "$T/temp"
cp "$ROOT"/tools/{site_mirror_history.sh,site_mirror_setup.sh,ws_mirror_fetch.sh,mirror_read.sh,mirror_manifest.py,mirror_disk.py} "$T/runtime/tools/"
export LIB_ROOT=$ROOT RUNNER_TEMP=$T/temp REPO=o/r OMA_MIRROR_URL=https://mirror.invalid/prefix
export URL=https://github.com/o/r SITE_MAIN_RETRY_SECONDS=0
export OMA_MIRROR_STAGE_ROOT=$T/mnt/oma
python3 -I "$ROOT/tests/test_mirror_disk.py"

# Freeze the pre-change startup bytes, then compare actual Git/date/sleep action traces with the switch OFF.
python3 -I - "$ROOT" "$T" <<'PY'
import hashlib, pathlib, re, sys
root, t = map(pathlib.Path, sys.argv[1:])
s = (root/'tools/site_batch.sh').read_text()
a = s.index('else\n  # BEGIN site mirror history'); b = s.index('\n# --- the first addition', a)
current = s[a:b]
old = re.sub(r'  # BEGIN site mirror history.*?  # END site mirror history\n', '', current, flags=re.S)
old = old.replace(' "${fetch_t[@]}" origin', ' origin')
assert hashlib.sha256(old.encode()).hexdigest() == 'eb8963210df0d0edd50cd863d391e455b97bf367ea25d23b0029db074d83956a', 'OFF startup changed'
for name, body in [('old', old), ('current', current)]:
    body = body.removeprefix('else\n').removesuffix('fi\n')
    header = '''set -uo pipefail
source "$LIB_ROOT/tools/batch_lib.sh"
ROOT=$FX/runtime; SPLIT=""; MAIN_REF=refs/batch/main; fetch_t=(); G=(git -C "$WS"); BC=$FX/bc
die() { echo "$*" >&2; exit 1; }
'''
    (t/(name+'.sh')).write_text(header+body)
y = (root/'.github/workflows/batch-pr.yml').read_text()
assert 'OMA_MIRROR_URL: ${{ vars.OMA_MIRROR_URL' in y.split('  batch:\n')[1].split('  setup_retry:')[0]
for job in ('site_claim', 'site_land'):
    block = y.split('  '+job+':\n')[1].split('\n  site_', 1)[0]
    assert '[[ -f .github/site-mirror-history && -n $OMA_MIRROR_URL ]]' in block
    assert 'bash tools/site_mirror_setup.sh '+job.removeprefix('site_')+'; }; then' in block
    assert block.index('bash tools/site_mirror_setup.sh') < block.index('git clone -q --single-branch')
    assert 'OMA_MIRROR_URL: ${{ vars.OMA_MIRROR_URL' in block
assert 'mirror_read.sh' in (root/'tools/mirror_workflow.py').read_text()
PY

g() { "$REAL_GIT" -c init.defaultBranch=main -c gc.auto=0 -c maintenance.auto=false "$@"; }
g init -q -b main "$T/seed"
mkdir -p "$T/seed/tools" "$T/seed/data" "$T/seed/.github"
echo base > "$T/seed/tools/file"; echo base > "$T/seed/data/file"; echo base > "$T/seed/.github/file"
touch "$T/seed/.github/site-mirror-history"
python3 -I - "$T/seed" <<'PY'
import pathlib, random, sys
p=pathlib.Path(sys.argv[1])/'archives'; p.mkdir()
(p/'large.bin').write_bytes(random.Random(17).randbytes(100000))
PY
g -C "$T/seed" add .; g -C "$T/seed" commit -qm base
export BASE=$(g -C "$T/seed" rev-parse HEAD)
g -C "$T/seed" bundle create "$T/base.bundle" refs/heads/main
commit() { echo "$1" > "$T/seed/tools/file"; g -C "$T/seed" commit -qam "$1"; }
commit first; export FIRST=$(g -C "$T/seed" rev-parse HEAD)
g -C "$T/seed" bundle create "$T/first.bundle" "$BASE..refs/heads/main"
commit mirror; export MIRROR=$(g -C "$T/seed" rev-parse HEAD)
g -C "$T/seed" bundle create "$T/second.bundle" "$FIRST..refs/heads/main"
g -C "$T/seed" bundle create "$T/cumulative.bundle" "$BASE..refs/heads/main"
commit delta; export MAIN=$(g -C "$T/seed" rev-parse HEAD)
g clone -q --bare "$T/seed" "$T/origin.git"
g --git-dir="$T/origin.git" config uploadpack.allowFilter true
g -C "$T/seed" checkout -qb fork "$BASE"; commit fork
export FORK=$(g -C "$T/seed" rev-parse HEAD)
g -C "$T/seed" update-ref refs/heads/main "$FORK"
g -C "$T/seed" bundle create "$T/fork.bundle" "$BASE..refs/heads/main"
g -C "$T/seed" update-ref refs/heads/main "$MAIN"

cat > "$T/manifest.py" <<'PY'
import datetime, hashlib, json, os, pathlib, shutil, sys
t=pathlib.Path(os.environ['FX']); mode=sys.argv[1]
def entry(file, start, end):
    f=t/file; sha=hashlib.sha256(f.read_bytes()).hexdigest()
    url=f'inc/{start[:12]}-{end[:12]}.bundle' if start else f'base/{sha}.bundle'
    shutil.copyfile(f,t/'store'/url)
    return dict(url=url,sha256=sha,size=f.stat().st_size,**({'from':start,'to':end} if start else {'tip':end}))
b, f, m = [os.environ[k] for k in ('BASE','FIRST','MIRROR')]
chain=[entry('first.bundle',b,f),entry('second.bundle',f,m)]
if mode=='cumulative': chain=[entry('cumulative.bundle',b,m)]
if mode=='fork': chain=[entry('fork.bundle',b,os.environ['FORK'])]
now=datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
obj=dict(base=entry('base.bundle',None,b),chain=chain,fetched_at=now,created_at=now,failures=0)
if mode=='stale': obj['fetched_at']='2000-01-01T00:00:00Z'
if mode=='future': obj['created_at']='2099-01-01T00:00:00Z'
if mode=='forged': obj['chain'][0]['sha256']='0'*64
if mode=='size': obj['chain'][0]['size']+=1
if mode=='oversized': obj['chain'][0]['size']=536870913
if mode=='broken': obj['chain'][1]['from']=b
if mode=='url': obj['chain'][0]['url']='https://elsewhere.invalid/evil.bundle'
if mode=='tip':
    # Valid metadata/checksum, but the bundle itself advertises FIRST, not MIRROR.
    obj['chain']=[entry('first.bundle',b,m)]
if mode=='404': (t/'store'/obj['chain'][0]['url']).unlink()
(t/'store/manifest.json').write_text(json.dumps(obj))
PY

cat > "$T/bin/curl" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
[[ $1 == -q && $* == *"--proto =https"* && $* != *--location* && $* != *' -L '* ]] || exit 99
url=${@: -1}; [[ $url == https://mirror.invalid/prefix/* ]] || exit 99
path=${url#https://mirror.invalid/prefix/}
echo "GET $path" >> "$FX/gets"
[[ ${HANG_CURL:-0} != 1 ]] || sleep 30
args=()
while (( $# > 1 )); do
  case $1 in
    --proto) args+=(--proto '=file'); shift 2 ;;
    --write-out) shift 2 ;;
    --output)
      if [[ ${EXPECT_CLAIM_MNT:-0} == 1 ]]; then
        stage_root=$(cd "$OMA_MIRROR_STAGE_ROOT" && pwd -P)
        [[ $2 == "$stage_root/"* ]] || { echo 'claim scratch left mnt' >&2; exit 99; }
      fi
      args+=("$1" "$2"); shift 2 ;;
    *) args+=("$1"); shift ;;
  esac
done
[[ -f $FX/store/$path ]] || { printf 404; exit 22; }
"$REAL_CURL" "${args[@]}" "file://$FX/store/$path" || exit
printf 200
SH
cat > "$T/bin/gh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
echo "$*" >> "$FX/gh"
[[ ${FAIL_REST:-0} != 1 && $1 == api && $2 == repos/o/r/compare/*...refs/heads/main?per_page=1 ]] || exit 1
[[ ${HANG_GH:-0} != 1 ]] || sleep 30
tip=${2#repos/o/r/compare/}; tip=${tip%%...*}
if "$REAL_GIT" -C "$FX/seed" merge-base --is-ancestor "$tip" "$MAIN"; then
  printf 'ahead\t%s\t%s\n' "$tip" "$tip"
else
  printf 'diverged\t%s\t%s\n' "$tip" "$BASE"
fi
SH
cat > "$T/bin/git" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
args=("$@")
if [[ " $* " == *' fetch '* && $* == *site-mirror-claim.* ]]; then
  [[ -z $("$REAL_GIT" -C "$WS" for-each-ref refs/oma-site-mirror) ]] || exit 96
fi
# Once a seed has imported a bundle, it must be gone before the next transfer/copy.
if [[ " $* " == *' fetch '* || " $* " == *' clone '* ]]; then
  for bundle in "$OMA_MIRROR_STAGE_ROOT"/site-mirror.*/oma-mirror.*/*.bundle; do
    [[ -f $bundle ]] || continue
    [[ " $* " == *" $bundle "* ]] || { echo 'retained bootstrap bundle' >&2; exit 97; }
  done
fi
if [[ " $* " == *' fetch '* && " $* " == *' origin '* ]]; then
  printf '%s\n' "$*" >> "$FX/actions"
  [[ ${FAIL_GIT:-0} != 1 ]] || { echo 'fixture fetch failed' >&2; exit 1; }
  if [[ ${MEASURE:-0} == 1 ]]; then
    export GIT_TRACE_PACKFILE="$FX/git-wire.pack"
    "$REAL_GIT" -C "$WS" cat-file -e "$MIRROR^{commit}" || exit 98
    ! "$REAL_GIT" -C "$WS" cat-file -e "$MAIN^{commit}" 2>/dev/null || exit 98
    "$REAL_GIT" -C "$WS" count-objects -v | sed -n 's/^in-pack: //p' > "$FX/before-objects"
  fi
fi
"$REAL_GIT" -c gc.auto=0 -c maintenance.auto=false -c fetch.unpackLimit=1 -c "url.file://$FX/origin.git.insteadOf=https://github.com/o/r" "${args[@]}"
if [[ ${MEASURE:-0} == 1 && " $* " == *' fetch '* && " $* " == *' origin '* ]]; then
  "$REAL_GIT" -C "$WS" count-objects -v | sed -n 's/^in-pack: //p' > "$FX/after-objects"
fi
SH
cat > "$T/bin/sleep" <<'SH'
#!/usr/bin/env bash
if [[ $1 == 30 ]]; then exec /bin/sleep 30; fi
echo "sleep $*" >> "$FX/actions"
SH
chmod +x "$T/bin/"*
export PATH="$T/bin:$PATH"
manifest() { python3 "$T/manifest.py" "$1"; }
reset_ws() {
  rm -rf "$T/ws"; g clone -q --no-checkout "$T/base.bundle" "$T/ws"
  export WS=$T/ws
  g -C "$WS" remote set-url origin https://github.com/o/r
  : > "$T/gets"; : > "$T/gh"; : > "$T/actions"
}
refresh() { bash "$T/runtime/tools/site_mirror_history.sh" > "$T/tip" 2> "$T/log"; }
startup() { bash "$T/current.sh" > "$T/stdout" 2> "$T/log"; }
eq() { [[ $1 == "$2" ]] || { echo "FAIL: $3 ($1 != $2)" >&2; exit 1; }; }
calls() { eq "$(wc -l < "$T/gets" | tr -d ' ')" "$1" 'R2 GET count'; eq "$(wc -l < "$T/gh" | tr -d ' ')" "$2" 'REST count'; }
refs() { g -C "$WS" show-ref | sort; }

manifest good; reset_ws
bash "$T/old.sh" > "$T/old.stdout" 2> "$T/old.stderr"; cp "$T/actions" "$T/old.actions"
reset_ws; startup
cmp "$T/old.stdout" "$T/stdout"; cmp "$T/old.stderr" "$T/log"; cmp "$T/old.actions" "$T/actions"; calls 0 0
touch "$T/runtime/.github/site-mirror-history"
reset_ws; OMA_MIRROR_URL= startup
cmp "$T/old.actions" "$T/actions"; cmp "$T/old.stderr" "$T/log"; calls 0 0
echo 'OFF: original startup bytes and action/output traces identical (switch absent or URL unset)'

reset_ws; MEASURE=1 startup; calls 3 1
eq "$(g -C "$WS" rev-parse refs/batch/main)" "$MAIN" 'normal main fetch'
delta=$(python3 -I - "$T/git-wire.pack" <<'PY'
import pathlib, struct, sys
p=pathlib.Path(sys.argv[1]).read_bytes()
assert p[:4]==b'PACK', 'missing actual Git transport pack'
print(struct.unpack('>I', p[8:12])[0])
PY
)
eq "$delta" 4 'Git delta objects: one commit, root/tools trees, blob'
grep -q -- "--negotiation-tip=$MIRROR" "$T/actions"
echo "legacy chain: 3 R2 GETs, 1 REST compare, 1 Git fetch, $delta delta objects (history present before fetch)"
: > "$T/gets"; : > "$T/gh"; refresh; calls 1 0; eq "$(cat "$T/tip")" "$MIRROR" warm
echo 'warm claim: 1 R2 GET, 0 REST compares'
: > "$T/gets"; : > "$T/gh"
GIT_TRACE_PACKFILE="$T/warm.pack" startup; calls 1 0
[[ ! -s $T/warm.pack ]]  # also offer newer local main; do not transfer the same delta again

manifest cumulative; reset_ws; refs > "$T/refs.before"; refresh; calls 2 1
eq "$(cat "$T/tip")" "$MIRROR" cumulative; refs > "$T/refs.after"; cmp "$T/refs.before" "$T/refs.after"
[[ -z $(g -C "$WS" for-each-ref refs/oma-site-mirror) ]]
echo 'cumulative: 2 R2 GETs, 1 REST compare; main, HEAD and origin/main unchanged'

# Admission includes retained objects, downloaded bundles and thin-pack expansion. It
# runs before every import; rejection of a later chain link discards the earlier link too.
manifest good
for setting in SITE_MIRROR_RESERVE_BYTES=999999999999999 SITE_MIRROR_DISK_BYTES=1 SITE_MIRROR_MAX_PACKS=1; do
  reset_ws; env "$setting" bash "$T/runtime/tools/site_mirror_history.sh" > "$T/tip" 2> "$T/log"
  calls 1 0; grep -q result=skip "$T/log"
  eq "$(g -C "$WS" count-objects -v | sed -n 's/^packs: //p')" 1 'admission retained no packs'
done
reset_ws; SITE_MIRROR_RESERVE_BYTES=999999999999999 startup; calls 1 0
eq "$(g -C "$WS" rev-parse refs/batch/main)" "$MAIN" 'reserve refusal uses normal main fetch'
! grep -q -- --negotiation-tip "$T/actions"
reset_ws; SITE_MIRROR_MAX_PACKS=2 refresh; calls 2 0; grep -q result=skip "$T/log"
eq "$(g -C "$WS" count-objects -v | sed -n 's/^packs: //p')" 1 'later import rejection rolls back earlier packs'
! g -C "$WS" cat-file -e "$FIRST^{commit}" 2>/dev/null
[[ -z $(g -C "$WS" for-each-ref refs/oma-site-mirror) ]]
reset_ws; FAIL_REST=1 refresh; calls 3 1; grep -q result=skip "$T/log"
eq "$(g -C "$WS" count-objects -v | sed -n 's/^packs: //p')" 1 'REST rejection retains no packs'
! g -C "$WS" cat-file -e "$MIRROR^{commit}" 2>/dev/null
[[ -z $(find "$T" -maxdepth 1 -name 'site-mirror-claim.*') ]]
echo 'disk admission: reserve/aggregate/count; later-link and REST rejection leave no live packs'

manifest cumulative

reset_ws; g -C "$WS" fetch -q "$T/first.bundle" refs/heads/main:refs/batch/main
refresh; calls 2 1; eq "$(cat "$T/tip")" "$MIRROR" 'cumulative over a newer local main'
# A blobless WS must not hydrate from GitHub while verifying mirror history.
g clone -q --no-checkout "$T/base.bundle" "$T/base-repo"
g -C "$T/base-repo" config uploadpack.allowFilter true
rm -rf "$T/ws"
g clone -q --filter=blob:none --no-checkout "file://$T/base-repo" "$T/ws"
g -C "$WS" remote set-url origin https://github.com/o/r
: > "$T/gets"; : > "$T/gh"; : > "$T/actions"
refresh; calls 2 1; eq "$(cat "$T/tip")" "$MIRROR" 'blobless mirror import'; [[ ! -s $T/actions ]]

manifest good; reset_ws
g -C "$WS" fetch -q "$T/first.bundle" refs/heads/main:refs/batch/main
refresh; calls 2 1; eq "$(cat "$T/tip")" "$MIRROR" 'skip local chain links'
reset_ws; FAIL_GIT=1 startup && { echo 'FAIL: mirror-only main allowed startup' >&2; exit 1; }
eq "$(grep -c ' origin ' "$T/actions")" 3 'existing three tries'
! g -C "$WS" rev-parse --verify refs/batch/main >/dev/null 2>&1
eq "$(g -C "$WS" rev-parse origin/main)" "$BASE" 'no mirror-only landing base'

for bad in stale future forged size oversized broken url tip 404 fork; do
  manifest "$bad"; reset_ws; startup
  eq "$(g -C "$WS" rev-parse refs/batch/main)" "$MAIN" "$bad fallback fetch"
  ! grep -q -- --negotiation-tip "$T/actions"
  eq "$(wc -l < "$T/log" | tr -d ' ')" 1 "$bad one log line"
  grep -q 'result=skip' "$T/log"
  [[ -z $(g -C "$WS" for-each-ref refs/oma-site-mirror) ]]
done
manifest good; reset_ws; OMA_MIRROR_MAX_LINKS=1 startup; calls 1 0; grep -q result=skip "$T/log"
reset_ws; FAIL_REST=1 startup; calls 3 1; grep -q result=skip "$T/log"
reset_ws; rm -f "$T/store/manifest.json"; startup; calls 1 0; grep -q result=skip "$T/log"
manifest good
# A new base that this checkout lacks never causes a claim-time full base download.
reset_ws; rm -rf "$T/ws"; g init -q -b main "$T/ws"; g -C "$WS" remote add origin https://github.com/o/r
refresh; calls 1 0; grep -q result=skip "$T/log"
reset_ws; refresh
manifest size; : > "$T/gets"; : > "$T/gh"; refresh; calls 1 0; grep -q result=skip "$T/log"
# Retired keys retain their metadata, even after an intervening manifest with a different cumulative key.
manifest cumulative; refresh; manifest size; : > "$T/gets"; refresh; grep -q result=skip "$T/log"
echo 'invalid/stale/future/forged/404/oversized/discontinuous/non-ancestor/write-once cases: normal path'

manifest good; reset_ws
SITE_DEADLINE=$(( $(date +%s) - 1 )) refresh; calls 0 0; grep -q result=skip "$T/log"
start=$SECONDS; HANG_CURL=1 SITE_DEADLINE=$(( $(date +%s) + 4 )) refresh
(( SECONDS - start <= 4 )); calls 1 0; grep -q result=skip "$T/log"
reset_ws; start=$SECONDS; HANG_GH=1 SITE_MIRROR_SECONDS=2 refresh
(( SECONDS - start <= 4 )); grep -q result=skip "$T/log"
[[ -z $(g -C "$WS" for-each-ref refs/oma-site-mirror) ]]
eq "$(g -C "$WS" count-objects -v | sed -n 's/^packs: //p')" 1 'deadline retains no staged packs'
[[ -z $(find "$T" -maxdepth 1 -name 'site-mirror-claim.*') ]]
echo 'expired deadline: no GET; hung transport/REST: stopped within deadline/budget'

# Split setup uses the existing bootstrap, including its mandatory GitHub delta and ancestry guard.
manifest good; rm -rf "$T/setup-ws"; export WS=$T/setup-ws
SITE_MIRROR_RESERVE_BYTES=999999999999999 bash "$T/runtime/tools/site_mirror_setup.sh" claim > "$T/setup.log" 2>&1 && exit 1
[[ ! -e $WS ]]; grep -q result=skip "$T/setup.log"
[[ -d $OMA_MIRROR_STAGE_ROOT && -z $(ls -A "$OMA_MIRROR_STAGE_ROOT") ]]
bash "$T/runtime/tools/site_mirror_setup.sh" claim > "$T/setup.log" 2>&1
[[ -L $WS && $(readlink "$WS") == "$OMA_MIRROR_STAGE_ROOT/"* ]]
[[ -z $(find "$RUNNER_TEMP" -name 'site-mirror*') ]]
eq "$(g -C "$WS" rev-parse origin/main)" "$MAIN" 'setup verified main'
eq "$(g -C "$WS" config remote.origin.promisor)" true 'setup preserves partial-clone config'
old_blob=$(g -C "$T/seed" rev-parse "$BASE:archives/large.bin")
GIT_NO_LAZY_FETCH=1 g -C "$WS" cat-file -e "$old_blob"
(
  g -C "$T/seed" checkout -q main
  python3 -I - "$T/seed/archives/large.bin" <<'PY'
import sys
with open(sys.argv[1], 'r+b') as f: f.seek(100); f.write(b'newbytes')
PY
  g -C "$T/seed" commit -qam thin-incremental
  export MIRROR=$(g -C "$T/seed" rev-parse HEAD) MAIN=$(g -C "$T/seed" rev-parse HEAD)
  g -C "$T/seed" push -q "$T/origin.git" main
  g -C "$T/seed" bundle create "$T/cumulative.bundle" "$BASE..refs/heads/main"
  manifest cumulative; : > "$T/gets"; : > "$T/gh"; : > "$T/actions"
  EXPECT_CLAIM_MNT=1 SITE_MIRROR_MAX_PACK_BYTES=65536 refresh; calls 2 0; grep -q result=skip "$T/log"
  ! g -C "$WS" cat-file -e "$MIRROR^{commit}" 2>/dev/null
  : > "$T/gets"; : > "$T/gh"
  EXPECT_CLAIM_MNT=1 refresh; calls 2 1; eq "$(cat "$T/tip")" "$MIRROR" 'thin blob delta uses retained mirror objects'
  [[ ! -s $T/actions ]]
  # Existing blobless cache fallbacks have no such blob. They must skip without a lazy GitHub read.
  export WS=$T/thin-partial
  g clone -q --filter=blob:none --no-checkout "file://$T/base-repo" "$WS"
  g -C "$WS" remote set-url origin https://github.com/o/r
  : > "$T/gets"; : > "$T/gh"; : > "$T/actions"
  refresh; calls 2 0; grep -q result=skip "$T/log"; [[ ! -s $T/actions ]]
)
echo 'thin blob delta: retained verified base imports without GitHub hydration; missing base blobs skip'
# Land has no claim refresh: even an inherited lane flag must not retain the old blob.
manifest good
WS="$T/land-ws" OMA_MIRROR_SITE_LANE=1 bash "$T/runtime/tools/site_mirror_setup.sh" land > "$T/land.log" 2>&1
[[ -L $T/land-ws && $(readlink "$T/land-ws") == "$OMA_MIRROR_STAGE_ROOT/"* ]]
GIT_NO_LAZY_FETCH=1 g -C "$T/land-ws" rev-list --objects --all --missing=print > "$T/land-objects"
grep -qx "?$old_blob" "$T/land-objects"
eq "$(g -C "$T/land-ws" config remote.origin.promisor)" true 'land remains partial'
[[ -z $(find "$OMA_MIRROR_STAGE_ROOT" -name '*.bundle' -o -name checkout -o -name 'oma-mirror.*') ]]
# Exercise the actual consumer output used by the hosted workflow's cache guards.
mkdir -p "$T/full-checkout"
WS="$T/full-ws" GITHUB_WORKSPACE="$T/full-checkout" GITHUB_OUTPUT="$T/full-output" OMA_MIRROR_SITE_LANE=1 \
  bash "$T/runtime/tools/ws_mirror_fetch.sh" mirror > "$T/full.log" 2>&1
grep -qx full_objects=1 "$T/full-output"; grep -qx ok=1 "$T/full-output"
mkdir -p "$T/partial-checkout"
WS="$T/partial-ws" GITHUB_WORKSPACE="$T/partial-checkout" GITHUB_OUTPUT="$T/partial-output" OMA_MIRROR_SITE_LANE= \
  bash "$T/runtime/tools/ws_mirror_fetch.sh" mirror > "$T/partial.log" 2>&1
! grep -q full_objects "$T/partial-output"; grep -qx ok=1 "$T/partial-output"
echo 'split setup: stage and retained WS on mnt; claim full objects, land blobless; bundles removed promptly'
rm -rf "$T/setup-ws"; manifest stale
if bash "$T/runtime/tools/site_mirror_setup.sh" claim > "$T/setup.log" 2>&1; then exit 1; fi
[[ ! -e $WS ]]; grep -q result=skip "$T/setup.log"
rm "$T/runtime/.github/site-mirror-history"; : > "$T/gets"
if bash "$T/runtime/tools/site_mirror_setup.sh" claim > "$T/setup.log" 2>&1; then exit 1; fi
[[ ! -s $T/gets && ! -s $T/setup.log && ! -e $WS ]]

# Repeated advancing cumulatives stop adding mirror packs at the configured cap;
# all previously accepted objects remain readable and the normal fetch still works.
touch "$T/runtime/.github/site-mirror-history"
(
  reset_ws
  g -C "$T/seed" checkout -q main
  for n in 1 2 3 4 5 6; do
    commit "retention-$n"
    export MIRROR=$(g -C "$T/seed" rev-parse HEAD) MAIN=$(g -C "$T/seed" rev-parse HEAD)
    g -C "$T/seed" push -q "$T/origin.git" main
    g -C "$T/seed" bundle create "$T/cumulative.bundle" "$BASE..refs/heads/main"
    manifest cumulative; : > "$T/gets"; : > "$T/gh"
    SITE_MIRROR_MAX_PACKS=3 refresh
    packs=$(g -C "$WS" count-objects -v | sed -n 's/^packs: //p')
    if (( n <= 2 )); then
      calls 2 1; eq "$packs" "$(( n + 1 ))" 'accepted pack count'
      eq "$(cat "$T/tip")" "$MIRROR" 'accepted cumulative'; accepted=$MIRROR
    else
      calls 1 0; eq "$packs" 3 'bounded retained pack count'; grep -q result=skip "$T/log"
    fi
    g -C "$WS" cat-file -e "$accepted^{commit}"
  done
  SITE_MIRROR_MAX_PACKS=3 startup
  eq "$(g -C "$WS" rev-parse refs/batch/main)" "$MAIN" 'pack-cap normal fetch fallback'
  g -C "$WS" fsck --full --no-dangling > /dev/null
)
echo 'retention: advancing cumulatives capped; prior objects intact; normal fetch still succeeds'
python3 "$ROOT/tools/mirror_workflow.py" --check
echo 'test_site_mirror_history: all passed'
