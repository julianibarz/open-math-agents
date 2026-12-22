#!/usr/bin/env bash
# (21-22 Dec: GitHub's 429s killed all six shards before work.) The workflow's own bash blocks, with gh, compression
# and sleep stubbed: compressed cache accounting, no eviction without room, checkout spacing and one setup restart.
# No network, PyYAML or multi-GB fixture needed; a tiny real tar/zstd measurement is checked too when zstd is installed.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
Y=$ROOT/.github/workflows/batch-pr.yml
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
block() { # job, step name (no YAML package needed)
  awk -v job="$1" -v name="$2" '
    /^  [a-z_]+:$/ { in_job = ($0 == "  " job ":") }
    /^      - / { if (on) exit; on = in_job && ($0 == "      - name: " name) }
    on { print }
  ' "$Y"
}
script() {
  block "$1" "$2" | awk '/^        run: \|$/ { on = 1; next } on && /^          / { print substr($0, 11); next } on { exit }' |
    sed 's/\${{ github.repository }}/o\/r/g; s/\${{ github.run_id }}/9/g' > "$T/$3.sh"
  [[ -s $T/$3.sh ]] || fail "missing script: $2"
  bash -n "$T/$3.sh" || fail "bash syntax: $2"
}
script batch "Stagger the checkout" checkout
script site_claim "Stagger the checkout" split_checkout
script batch "Room for main's cached clone" room
script batch "Drop older saves of main's clone" drop
script batch "Start the loop after failed setup" retry
block batch "Start the loop after failed setup" > "$T/retry.block"

# The retry condition itself, including all the ways this must NOT become a six-shard or repeated-failure storm.
python3 -I - "$T/retry.block" <<'PY' || fail "retry condition"
import re, sys
text = open(sys.argv[1]).read()
expr = re.search(r"^        if: \$\{\{ (.*) \}\}$", text, re.M).group(1)
base = {"cancelled()": False, "failure()": True, "steps.work.outcome": "skipped",
        "format('{0}', matrix.shard)": "0", "inputs.lane": "", "inputs.pr": "",
        "inputs.dry_run": False, "inputs.credit_only": False, "inputs.site_release": "",
        "inputs.after_failure": "", "github.run_attempt": 1}
def eligible(**change):
    e = expr
    for k, v in {**base, **change}.items():
        e = e.replace(k, repr(v))
    e = re.sub(r"!(?!=)", " not ", e.replace("&&", " and ").replace("||", " or "))
    return bool(eval(e.strip(), {"__builtins__": {}}, {}))
assert eligible()
for k, values in {
    "cancelled()": [True], "failure()": [False], "steps.work.outcome": ["success", "failure", "cancelled"],
    "format('{0}', matrix.shard)": ["1", "2", "3", "4", "5", "site-0"],
    "inputs.lane": ["site-0", "gate"], "inputs.pr": ["123"], "inputs.dry_run": [True],
    "inputs.credit_only": [True], "inputs.site_release": ["123"], "inputs.after_failure": ["1"],
    "github.run_attempt": [2, 3],
}.items():
    for v in values:
        assert not eligible(**{k: v}), (k, v)
assert "timeout-minutes: 18" in text and "shell: bash" in text
PY
# Both initial checkout waits precede checkout; the dispatch is still first and gate has no added wait.
awk '/^  batch:$/ { on = 1 } /^  gate:$/ { on = 0 } on && /name: Start the site lanes/ { start = NR }
     on && /name: Stagger the checkout/ { stagger = NR } on && /uses: actions\/checkout/ { exit !(start < stagger && stagger < NR) }' "$Y" || fail "batch checkout order"
awk '/^  site_claim:$/ { on = 1 } on && /name: Stagger the checkout/ { stagger = NR }
     on && /uses: actions\/checkout/ { exit !(stagger && stagger < NR) }' "$Y" || fail "split checkout order"
block batch "Stagger the checkout" | grep -qF '!inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release' || fail "maintainer runs delayed"
block batch "Start the next loop" | grep -qF "steps.work.outcome != 'skipped'" || fail "normal successors can also recover skipped work"
[[ $(grep -c 'name: Start the loop after failed setup' "$Y") == 1 ]] || fail "multiple setup recovery steps"
block batch "Drop older saves of main's clone" | grep -qF "steps.ws_cache_save.outcome == 'success'" || fail "old clones dropped before save"
[[ $(grep -c 'fail-on-cache-miss: true' "$Y") -ge 1 ]] || fail "Lean cache miss guard removed"

mkdir -p "$T/bin" "$T/compress" "$T/ws/.git/objects/pack" "$T/nocheckout"
export FX=$T REAL_WC=$(command -v wc)
cat > "$T/bin/sleep" <<'SH'
#!/usr/bin/env bash
echo "sleep $*" >> "$FX/calls"
SH
cat > "$T/bin/gh" <<'SH'
#!/usr/bin/env bash
set -eo pipefail
echo "gh $*" >> "$FX/calls"
if [[ $1 == workflow && $2 == run ]]; then
  echo "$*" >> "$FX/dispatched"
  [[ ${DISPATCH_FAIL:-0} != 1 ]]; exit
fi
[[ $1 == api ]] || exit 1
if [[ $* == *'/actions/workflows/'* ]]; then
  [[ $* == *'--paginate'* && ${LIST_FAIL:-0} != 1 ]] || exit 1
  status=${3#*status=}; status=${status%%&*}
  # (separate JSON pages, just as --paginate feeds gh's --jq; the filter must work on every page)
  jq --arg status "$status" '[.[] | select(.status == $status)] | . as $runs |
    range(0; length + 1; 100) as $i | {workflow_runs: $runs[$i:$i+100]}' "$FX/runs" | jq -r "${!#}"
elif [[ $* == *'-X DELETE'* ]]; then
  id=${!#}; id=${id##*/}; echo "$id" >> "$FX/deleted"
  [[ ${DELETE_FAIL:-0} != 1 ]] || exit 1
  awk -v id="$id" '$1 != id' "$FX/caches" > "$FX/caches.new"; mv "$FX/caches.new" "$FX/caches"
elif [[ $* == *'-X GET'* ]]; then
  awk '$4 == "refs/heads/main" && $5 ~ /^oma-ws-v1-/ { print $1, $5 }' "$FX/caches"
else
  [[ ${LIST_FAIL:-0} != 1 ]] || exit 1
  if [[ -s $FX/deleted && -e $FX/caches.after ]]; then cat "$FX/caches.after"; else cat "$FX/caches"; fi
fi
SH
cat > "$T/compress/tar" <<'SH'
#!/usr/bin/env bash
echo 'archive bytes'
[[ ${TAR_FAIL:-0} != 1 ]]
SH
cat > "$T/compress/zstd" <<'SH'
#!/usr/bin/env bash
cat
[[ ${ZSTD_FAIL:-0} != 1 ]]
SH
cat > "$T/compress/wc" <<'SH'
#!/usr/bin/env bash
if [[ $1 == -c ]]; then cat > /dev/null; echo "${CACHE_SIZE:-2100000000}"; else exec "$REAL_WC" "$@"; fi
SH
chmod +x "$T/bin/"* "$T/compress/"*
run_step() { local step=$1; shift; : > "$T/calls"; : > "$T/output"; : > "$T/deleted"; : > "$T/dispatched"; RC=0
  (cd "$T/nocheckout" && env PATH="$T/bin:$PATH" WS="$T/ws" KEY=oma-ws-v1-20261222 MAX_GB=7 GITHUB_OUTPUT="$T/output" \
    "$@" bash -e -o pipefail "$T/$step.sh") > "$T/log" 2>&1 || RC=$?
}
room() { run_step room PATH="$T/bin:$T/compress:$PATH" "$@"; }
saved() { (( RC == 0 )) && grep -qx 'save=1' "$T/output"; }
row() { printf '%s %s 2026-12-18T00:00:00Z refs/heads/main %s\n' "$@"; }
for i in 0 1 2 3 4 5; do
  run_step checkout SHARD="$i"
  want="sleep $(( i * 25 ))"; (( i != 0 )) || want=""
  (( RC == 0 )) && [[ $(cat "$T/calls") == "$want" ]] || fail "checkout shard $i"
  for step in checkout split_checkout; do
    run_step "$step" SHARD="site-$i"
    (( RC == 0 )) && [[ $(cat "$T/calls") == "sleep $(( (6 + i) * 25 ))" ]] || fail "$step lane $i"
  done
done
run_step checkout SHARD=gate
[[ ! -s $T/calls ]] || fail "gate delayed"

# The Dec 22 regression: 3.57 GB already used and a 2.1 GB compressed clone fit 7 GB; older saves stay until upload.
{ row 1 2100000000 oma-ws-v1-20261219; row 2 1470000000 lean-mnt-v1-pinned; } > "$T/caches"
room; saved && [[ ! -s $T/deleted ]] || fail "compressed clone should fit: $(cat "$T/log")"
grep -q '2101048576 compressed bytes' "$T/log" || fail "compressed bytes and header allowance not counted"
row 3 2100000000 oma-ws-v1-20261222 >> "$T/caches"
room; ! saved && [[ ! -s $T/deleted ]] || fail "today already saved: no save or eviction"
for error in TAR_FAIL=1 ZSTD_FAIL=1 LIST_FAIL=1 CACHE_SIZE=0; do
  room "$error"; ! saved && [[ ! -s $T/deleted ]] || fail "unknown size or usage: $error"
done
# Even reclaiming every CodeQL entry cannot fit: no deletions at all, including a clone older than two days.
{ row 1 2100000000 oma-ws-v1-20261219; row 2 4000000000 lean-mnt-v1-pinned; row 3 1000000000 codeql-x; } > "$T/caches"
room; ! saved && [[ ! -s $T/deleted ]] || fail "impossible save evicted caches"
# CodeQL makes enough room: it alone goes, even though the old clone was listed first; retain the hard-miss Lean cache.
{ row 1 2100000000 oma-ws-v1-20261219; row 2 2000000000 lean-mnt-v1-pinned; row 3 1000000000 CodeQL-x; } > "$T/caches"
cp "$T/caches" "$T/original"
room; saved && [[ $(cat "$T/deleted") == 3 ]] || fail "CodeQL did not make room first: $(cat "$T/log")"
cp "$T/original" "$T/caches"
room DELETE_FAIL=1; ! saved && [[ $(cat "$T/deleted") == 3 ]] || fail "failed eviction allowed save or deleted clone"
cp "$T/original" "$T/caches"; row 8 6000000000 lean-mnt-v1-new > "$T/caches.after"
room; ! saved && [[ $(cat "$T/deleted") == 3 ]] || fail "usage not rechecked after eviction"
rm "$T/caches.after"
# No replacement visible (including a failed upload): no clone deletion. Once visible, only old clones are dropped.
cp "$T/original" "$T/caches"; run_step drop
[[ ! -s $T/deleted ]] || fail "old clone dropped without a visible replacement"
row 4 2100000000 oma-ws-v1-20261222 >> "$T/caches"; run_step drop
[[ $(cat "$T/deleted") == 1 ]] || fail "replacement cleanup deleted Lean, CodeQL or today's clone"
if command -v zstd > /dev/null; then
  : > "$T/caches"; printf 'ref: refs/heads/main\n' > "$T/ws/.git/HEAD"
  run_step room; saved || fail "real tar/zstd measurement: $(cat "$T/log")"
fi

# Checkout-independent recovery: the current run and site/gate lanes do not block it; every other active loop does.
cat > "$T/runs" <<'JSON'
[{"id":9,"status":"in_progress","display_title":"batch-pr"},
 {"id":10,"status":"queued","display_title":"batch-pr site lane site-0"},
 {"id":11,"status":"in_progress","display_title":"batch-pr site lane gate"},
 {"id":12,"status":"completed","display_title":"batch-pr"}]
JSON
cp "$T/runs" "$T/base.runs"
run_step retry
(( RC == 0 )) && [[ $(cat "$T/dispatched") == 'workflow run batch-pr.yml -R o/r --ref main -f after_failure=1' ]] || fail "one marked retry: $(cat "$T/log")"
[[ $(head -1 "$T/calls") == 'sleep 600' && $(grep -c -- '--paginate' "$T/calls") == 5 ]] || fail "delay before active-run checks"
for status in queued pending in_progress waiting requested; do
  jq --arg status "$status" '. + [{id:77,status:$status,display_title:"batch-pr",created_at:"2020-01-01T00:00:00Z"}]' "$T/base.runs" > "$T/runs"
  run_step retry; [[ ! -s $T/dispatched ]] || fail "$status loop did not block recovery"
done
# A loop on page two, behind 100 site runs, must also block recovery; a failed API read is never an empty list.
jq -n '[range(100;200) | {id:.,status:"queued",display_title:"batch-pr site lane site-0"}] + [{id:200,status:"queued",display_title:"batch-pr"}]' > "$T/runs"
run_step retry; [[ ! -s $T/dispatched ]] || fail "page two loop missed"
cp "$T/base.runs" "$T/runs"
run_step retry LIST_FAIL=1; [[ ! -s $T/dispatched ]] || fail "unreadable runs dispatched"
run_step retry DISPATCH_FAIL=1
[[ $(wc -l < "$T/dispatched") == 1 ]] || fail "ambiguous dispatch retried"

(( FAILS == 0 )) && echo "batch setup: all checks passed" || { echo "batch setup: $FAILS FAILED"; exit 1; }
