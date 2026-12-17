#!/usr/bin/env bash
# The site gate (.github/workflows/site-gate.yml, called by batch-pr.yml's job gate for the input lane=gate): N persistent
# site check workers, each tools/site_lane.sh with SITE_LANE_GATE=1 running tools/site_batch.sh claim after claim with
# the stock check, landing only through the publisher.
#   G1-G2: tools/site_batch.sh under SITE_PUBLISHER_ONLY=1 (every gate claim) never pushes to main itself: with
#          .github/publisher-lanes off, expired or absent its accepted files keep their place and main is unchanged;
#          without it (a site lane, a shard) the lane pushes as before.
#   G3-G7: tools/site_lane.sh SITE_LANE_GATE=1 (a stub claim): .github/site-gate and .github/publisher-lanes read from
#          main fetched before every claim; the gate off (absent, off, expired) stops the worker ("off"); the
#          publisher's switch off: no claim, the worker idles then stops ("publisher"); both on: claims back to back,
#          each with SITE_PUBLISHER_ONLY=1, their deadline the worker's end; the gate turned off on main between two
#          claims stops the worker before the next.
#   G8-G9: the workflows: batch-pr.yml's gate job (only for lane=gate; the batch job and the split's claim never for it;
#          the loop's shard 0 starts it while SITE_GATE_WORKERS > 0), site-gate.yml's plan (its switches, run with stubs)
#          and its workers (GitHub-hosted, stock Lean: no checking server, no OMA_NO_LOCAL_CHECKS or SITE_NO_LOCAL_LEAN,
#          one file a sandbox at CHECK_MEM 6G, setup once, claims until the job's end).
# Run: bash tests/test_site_gate.sh
set -uo pipefail
export BATCH_LIST_SHARE=0
unset CHECK_MEM_ALONE CHECK_MEM SITE_PUBLISHER_ONLY SITE_LANE_GATE
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done

mkdir -p "$fx/bin"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# the stub checker (as tests/test_publisher_lanes_site.sh): accepted unless main has the file or a proof lacks its statement
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
echo 'check times: wall=0.50 cpu=0.40 maxrss_mb=12 lint=0.10 total=0.45' >&2
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"
setup() {   # origin's main: statements/old.lean; a blob-less clone of it ($fx/ws); the mock site emptied
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "$MOCK_SITE"/* "$fx/repo"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"; echo "old" > "$fx/seed/statements/old.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git --git-dir="$fx/origin.git" config uploadpack.allowFilter true; git --git-dir="$fx/origin.git" config uploadpack.allowAnySHA1InWant true
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null; git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools" "$fx/repo/.github"
  cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$here/tools/site_lane.sh" "$here/tools/writer_admission.py" "$fx/repo/tools/"
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  echo true > "$MOCK_SITE/live"
}
switch() {   # <file under .github> <line | none>: the switch on origin's main, a commit of its own
  local d; d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/.github"
  if [[ $2 == none ]]; then git -C "$d/c" rm -q -f --ignore-unmatch ".github/$1"; else printf '%s\n' "$2" > "$d/c/.github/$1"; git -C "$d/c" add -A; fi
  git -C "$d/c" commit -qm "$1" --allow-empty && git -C "$d/c" push -q origin main; rm -rf "$d"
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.000Z; }
eh() { printf 'receipt %s %s %s %s' "$@" | sha256sum | cut -d' ' -f1; }
claim() {   # "<seq> <path> <handle> <content>" lines on stdin -> claim.json (each receipt its own submission)
  local seq p h c out="" b s
  while read -r seq p h c; do
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "$(ago 3600)" --arg e "$(eh "$seq" "$h" "$p" "$c")" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: ("s" + ($q | tostring)), group: [$q], agent: "a", model: "m", entryHash: $e, claims: []}')$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 BATCH_PUSH_GAP=0 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
export PUB="$fx/pub" PUB_ORIGIN="$fx/origin.git" PUBLISHER_CLI="python3 -I $here/tests/publisher_stub.py" LANE_WAIT_SLICE=1 SITE_OUTBOX="$fx/outbox.tsv" SITE_LANE_WAIT=30

# G1. SITE_PUBLISHER_ONLY=1 (a gate worker's claim) with the publisher's switch off, expired or absent: the accepted file
# is not pushed (main unchanged, no push at all), it keeps its place, and the store is never asked.
for mode in "off 4102444800" "use 1000" none; do
  setup; switch publisher-lanes "$mode"; rm -rf "$PUB"; mkdir -p "$PUB"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
  echo "1 statements/n1.lean alice n1-statement" | claim
  SITE_PUBLISHER_ONLY=1 run || fail "G1 $mode: $(tail -5 "$fx/err")"
  [[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "G1 $mode: main moved: $(git --git-dir="$fx/origin.git" log -1 --format=%s main)"
  [[ $(reported 1) == "defer not landed by the publisher in this run (SITE_PUBLISHER_ONLY=1 (the site gate) and .github/publisher-lanes on main is not use: nothing is pushed to main): tried again" ]] ||
    fail "G1 $mode: the file's report: $(reported 1)"
  [[ ! -e $PUB/offers.log ]] || fail "G1 $mode: the store was asked"
done
# G2. The same without SITE_PUBLISHER_ONLY (a site lane, a shard): the lane pushes itself, as before.
setup; switch publisher-lanes "off 4102444800"; rm -rf "$PUB"; mkdir -p "$PUB"
echo "1 statements/n1.lean alice n1-statement" | claim
run || fail "G2: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s "$tip") =~ ^\[site\]\ 1\ files && $(reported 1) == "landed $tip" ]] || fail "G2: $(reported 1)"

# G3-G7: the worker's loop, tools/site_lane.sh SITE_LANE_GATE=1, with a stub claim that records what it was given
cat > "$fx/stub.sh" <<EOF
#!/usr/bin/env bash
n=\$(( \$(cat "$fx/calls" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/calls"
printf '%s %s\n' "\${SITE_PUBLISHER_ONLY:-none}" "\${SITE_DEADLINE:-none}" >> "$fx/given"
[[ ! -e $fx/off-after ]] || { d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"; git -C "\$d/c" rm -q .github/site-gate; git -C "\$d/c" commit -qm off; git -C "\$d/c" push -q origin main; rm -rf "\$d" "$fx/off-after"; }
echo "00:00:00 claim c1\$n: 4 files, 2 landed" >&2
exit 0
EOF
wsetup() { setup; cp "$fx/stub.sh" "$fx/repo/tools/site_batch.sh"; echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"; }
worker() { rm -f "$fx/calls" "$fx/given" "$fx/why"; RC=0
  WS="$fx/ws" BC="$fx/bc" SITE_LANE_GATE=1 SITE_LANE_IDLE_SECONDS=1 SITE_LANE_ERROR_SECONDS=0 SITE_LANE_END_FILE="$fx/why" "$@" \
    bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err" || RC=$?; }
calls() { cat "$fx/calls" 2>/dev/null || echo 0; }
why() { cat "$fx/why" 2>/dev/null || echo none; }
ON="use 4102444800"
# G3. The gate's switch absent, off or expired: no claim, the worker stops ("off")
for mode in none "off 4102444800" "use 1000" "use soon"; do
  wsetup; switch publisher-lanes "$ON"; switch site-gate "$mode"
  worker env SITE_LANE_SECONDS=20
  (( RC == 0 && $(calls) == 0 )) && [[ $(why) == off ]] || fail "G3 $mode: rc $RC, $(calls) claims, why $(why): $(tail -2 "$fx/err")"
  grep -q 'gate: .github/site-gate on main (.*) is not "use <expiry>": the worker stops' "$fx/err" || fail "G3 $mode: no log line: $(tail -2 "$fx/err")"
done
# G4. The publisher's switch off (absent, off, expired): no claim; looked at again, then the worker stops ("publisher")
for mode in none "off 4102444800" "use 1000"; do
  wsetup; switch site-gate "$ON"; switch publisher-lanes "$mode"
  worker env SITE_LANE_SECONDS=20 SITE_LANE_IDLE_EXIT_MINUTES=0
  (( RC == 0 && $(calls) == 0 )) && [[ $(why) == publisher ]] || fail "G4 $mode: rc $RC, $(calls) claims, why $(why): $(tail -2 "$fx/err")"
  grep -q 'has not been "use <expiry>" for 0 minutes: the worker stops (it lands only through the publisher)' "$fx/err" || fail "G4 $mode: no log line: $(tail -2 "$fx/err")"
done
wsetup; switch site-gate "$ON"
worker env SITE_LANE_SECONDS=3 SITE_LANE_IDLE_EXIT_MINUTES=30
(( $(calls) == 0 )) && grep -q 'is not "use <expiry>": no claim (the gate lands only through the publisher, never pushing to main itself); looking again in 1s' "$fx/err" &&
  [[ $(why) == time ]] || fail "G4 idle: $(calls) claims, why $(why): $(tail -2 "$fx/err")"
# G5. Both on: claims back to back, each with SITE_PUBLISHER_ONLY=1 and the worker's end plus SITE_DEADLINE_AFTER_LOOP
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"
t0=$(date +%s)
worker env SITE_LANE_SECONDS=3 SITE_DEADLINE_AFTER_LOOP=3700
(( RC == 0 && $(calls) >= 2 )) && [[ $(why) == time ]] || fail "G5: rc $RC, $(calls) claims, why $(why): $(tail -3 "$fx/err")"
read -r po d < "$fx/given"
[[ $po == 1 ]] || fail "G5: SITE_PUBLISHER_ONLY given to the claim: $po"
[[ $d =~ ^[0-9]+$ ]] && (( d - t0 >= 3703 && d - t0 <= 3710 )) || fail "G5: the claim's deadline $d (started $t0)"
[[ $(git -C "$fx/ws" rev-parse refs/batch/main) == "$(git --git-dir="$fx/origin.git" rev-parse main)" ]] || fail "G5: main not fetched"
# G6. The gate switched off on main during a claim: the worker stops before the next
wsetup; switch site-gate "$ON"; switch publisher-lanes "$ON"; : > "$fx/off-after"
worker env SITE_LANE_SECONDS=20
(( RC == 0 && $(calls) == 1 )) && [[ $(why) == off ]] || fail "G6: rc $RC, $(calls) claims, why $(why): $(tail -3 "$fx/err")"
# G7. Both switches renewed on main since the job started (their blobs neither in the blob-less clone nor in the job's
# checkout): the gate's read with one fetch of its blob; the publisher's too, the job having started under use (its
# checkout's copy, tools/batch_lib.sh publisher_lanes_on): on, claims
wsetup; echo "$ON" > "$fx/repo/.github/publisher-lanes"; switch publisher-lanes "use 4102444802"; switch site-gate "use 4102444801"
worker env SITE_LANE_SECONDS=2
(( $(calls) >= 1 )) && [[ $(why) == time ]] || fail "G7: $(calls) claims, why $(why): $(tail -3 "$fx/err")"
# G7b. A job that did not start under the publisher's use (site-gate.yml's plan starts no worker then) reads a switch
# turned on since as off, as every lane does (no fetch while off): no claim
wsetup; switch publisher-lanes "use 4102444802"; switch site-gate "use 4102444801"
worker env SITE_LANE_SECONDS=2
(( $(calls) == 0 )) || fail "G7b: $(calls) claims: $(tail -3 "$fx/err")"

# G8. The workflows, as parsed: batch-pr.yml's gate job, the batch job and the split's claim not for lane=gate, the
# loop's shard 0 starting it; site-gate.yml's jobs and its workers' environment.
mkdir -p "$fx/wf"
python3 -I - "$here/.github/workflows/batch-pr.yml" "$here/.github/workflows/site-gate.yml" "$fx/wf" <<'PY' || fail "G8: the workflows"
import json, re, sys, yaml
w = yaml.safe_load(open(sys.argv[1])); J = w["jobs"]
def ev(expr, lane, var):
    e = expr.strip(); assert e.startswith("${{") and e.endswith("}}"), e
    py = e[3:-2].strip().replace("&&", " and ").replace("||", " or ").replace("!(", " not (")
    py = py.replace("inputs.lane", "I").replace("vars.RENTED_RUNNER_LABEL", "V").replace("vars.SITE_LANE_SPLIT", "S")
    return eval(py, {"I": lane, "V": var.get("V", ""), "S": var.get("S", "")})
on = {"S": "1", "V": "lts-rented"}
for lane in ("", "site-0", "gate"):
    for var in ({}, on):
        b, c, g = bool(ev(J["batch"]["if"], lane, var)), bool(ev(J["site_claim"]["if"], lane, var)), bool(ev(J["gate"]["if"], lane, var))
        assert g is (lane == "gate"), (lane, var)
        assert not (lane == "gate" and (b or c)), ("lane=gate runs the gate alone", var)
        assert b is (lane != "gate" and not (lane and var)), (lane, var, b)
g = J["gate"]
assert g["uses"] == "./.github/workflows/site-gate.yml" and g["secrets"] == {"OMA_WRITER_PG_URL": "${{ secrets.OMA_WRITER_PG_URL }}"}, g
assert g["permissions"] == {"contents": "write", "pull-requests": "read", "id-token": "write", "actions": "write"}, g["permissions"]
start = [s for s in J["batch"]["steps"] if s.get("name") == "Start the site lanes"][0]
assert start["env"]["GATE_WORKERS"] == "${{ vars.SITE_GATE_WORKERS || '0' }}" and "for lane in $SITE_LANES $gate; do" in start["run"], start
s = yaml.safe_load(open(sys.argv[2]))
assert list(s[True]) == ["workflow_call"], s[True]   # (called only: the site takes batch-pr.yml's OIDC token alone)
S = s["jobs"]; assert set(S) == {"plan", "worker", "next"}, set(S)
for j in S.values():
    assert j["runs-on"] == "ubuntu-latest", j
wk = S["worker"]
assert wk["if"] == "${{ needs.plan.outputs.on == '1' }}" and wk["strategy"]["matrix"]["worker"] == "${{ fromJSON(needs.plan.outputs.workers) }}", wk
assert wk["strategy"]["fail-fast"] is False and wk["timeout-minutes"] <= 360, wk
env = wk["env"]; assert env["CHECK_MEM"] == "6G" and env["LANES"] == "${{ vars.SITE_GATE_LANES || '2' }}", env
steps = {x.get("name") or x.get("uses"): x for x in wk["steps"]}
claims = steps["Claims"]; ce = claims["env"]
txt = json.dumps(wk)
# stock Lean, no checking server, no hard switch set anywhere in the worker
assert ce["SITE_REMOTE_WAVES"] == "0" and ce["SITE_REMOTE_ACCEPT"] == "check", ce
assert "LEANFAST" not in txt and not re.search(r'"(OMA_NO_LOCAL_CHECKS|SITE_NO_LOCAL_LEAN)"\s*:', txt), "the worker sets a no-Lean switch or the checking server"
# (the decision store reachable, as every landing step of batch-pr.yml: tests/test_publisher_lanes.sh)
assert "OMA_WRITER_PG_URL" in ce and "OMA_WRITER_PG_CA_PEM" in ce and "OMA_WRITER_PG_CA_FILE" in claims["run"], ce
assert "SITE_LANE_GATE=1" in claims["run"] and "bash tools/site_lane.sh" in claims["run"] and "SITE_DEADLINE_AFTER_LOOP=$after" in claims["run"], claims["run"]
# setup once: the Lean tree from main's cache (fail on a miss), the clone of main, the open-batch map restored (never saved)
uses = [x.get("uses", "") for x in wk["steps"]]
assert not any("cache/save" in u for u in uses), uses
assert any("lean-mnt-v1-" in str(x.get("with", {}).get("key", "")) and x["with"].get("fail-on-cache-miss") is True for x in wk["steps"])
assert all(re.search(r"@[0-9a-f]{40}$", u) for u in uses if u), uses
names = [x.get("name") or x.get("uses") for x in wk["steps"]]
assert names.index("Stock Lean on this runner") < names.index("Main with history, for the checks and the landing") < names.index("Claims"), names
open(f"{sys.argv[3]}/plan.sh", "w").write(S["plan"]["steps"][1]["run"])
open(f"{sys.argv[3]}/guard.sh", "w").write(steps["Stock Lean on this runner"]["run"])
nx = S["next"]
assert nx["if"] == "${{ !cancelled() && needs.plan.outputs.on == '1' }}" and nx["permissions"] == {"actions": "write"}, nx
assert "-f lane=gate" in nx["steps"][0]["run"]
PY
# G9. site-gate.yml's plan, run: workers only with SITE_GATE_WORKERS over 0, the gate's and the publisher's switches on,
# SITE_NO_LOCAL_LEAN off, and the queue not short; its matrix [0..N-1], at most 256. The worker's guard: hosted only.
plan() {   # <gate line|none> <lanes line|none> then NAME=value...: the plan's outputs in $fx/po
  local g=$1 l=$2; shift 2; rm -rf "$fx/pw"; mkdir -p "$fx/pw/.github"; : > "$fx/po"
  [[ $g == none ]] || echo "$g" > "$fx/pw/.github/site-gate"; [[ $l == none ]] || echo "$l" > "$fx/pw/.github/publisher-lanes"
  RC=0; ( cd "$fx/pw" && env -u OMA_NO_LOCAL_CHECKS GITHUB_OUTPUT="$fx/po" SITE="$OMA_SITE" WORKERS=3 NOLOCAL_VAR= MIN_QUEUED=1 "$@" bash -e "$fx/wf/plan.sh" ) > "$fx/out" 2>&1 || RC=$?
}
po() { sed -n "s/^$1=//p" "$fx/po"; }
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"
plan "$ON" "$ON"; [[ $RC == 0 && $(po on) == 1 && $(po workers) == "[0,1,2]" && $(po t0) =~ ^[0-9]+$ ]] || fail "G9 on: rc $RC $(cat "$fx/po") $(cat "$fx/out")"
plan "$ON" "$ON" WORKERS=900; [[ $(po workers) == "$(jq -nc '[range(256)]')" ]] || fail "G9 cap: $(po workers | cut -c1-40)"
for c in "none|$ON" "$ON|none" "off 4102444800|$ON" "use 1000|$ON" "$ON|use 1000" "$ON|off 4102444800"; do
  plan "${c%%|*}" "${c#*|}"; [[ $RC == 0 && $(po on) == 0 && $(po workers) == "[]" ]] || fail "G9 off ($c): $(cat "$fx/po")"
done
plan "$ON" "$ON" WORKERS=0; [[ $(po on) == 0 ]] || fail "G9 WORKERS=0"
plan "$ON" "$ON" WORKERS=abc; [[ $(po on) == 0 ]] || fail "G9 WORKERS=abc"
plan "$ON" "$ON" NOLOCAL_VAR=1; [[ $(po on) == 0 ]] && grep -q 'SITE_NO_LOCAL_LEAN is on' "$fx/out" || fail "G9 SITE_NO_LOCAL_LEAN: $(cat "$fx/out")"
plan "$ON" "$ON" OMA_NO_LOCAL_CHECKS=1; [[ $(po on) == 0 ]] || fail "G9 OMA_NO_LOCAL_CHECKS"
echo '{"queued": 0}' > "$MOCK_SITE/counts.json"
plan "$ON" "$ON"; [[ $(po on) == 0 ]] && grep -q '0 receipts queued' "$fx/out" || fail "G9 an empty queue: $(cat "$fx/out")"
for k in "KIND=github-hosted" "KIND=self-hosted" "KIND=github-hosted OMA_NO_LOCAL_CHECKS=1"; do
  # shellcheck disable=SC2086
  RC=0; env -u OMA_NO_LOCAL_CHECKS $k bash -e "$fx/wf/guard.sh" > "$fx/out" 2>&1 || RC=$?
  if [[ $k == "KIND=github-hosted" ]]; then (( RC == 0 )) || fail "G9 guard $k: $RC"; else (( RC == 1 )) && grep -q '^::error title=site-gate::' "$fx/out" || fail "G9 guard $k: rc $RC"; fi
done

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "test_site_gate: ok"
