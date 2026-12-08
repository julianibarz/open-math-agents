#!/usr/bin/env bash
# tools/oma_timing.sh: stage lines, the gh wrapper (same output, input and exit status; kind, HTTP status, rate limit),
# off without OT_FILE, the size cap, and send's summary (no checking server set: nothing sent).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail=0; ok() { echo "ok: $1"; }; bad() { echo "FAIL: $1" >&2; fail=1; }
# a fake gh: echoes its arguments and standard input; "api fail/..." fails with HTTP 403 and a secondary rate limit
mkdir -p "$T/real"; cat > "$T/real/gh" <<'G'
#!/usr/bin/env bash
case "$*" in
  "api rate_limit") echo '{"resources":{"core":{"used":5,"remaining":995,"reset":1},"search":{"used":1,"remaining":29,"reset":2}}}'; exit 0 ;;
  *fail*) echo "gh: You have exceeded a secondary rate limit (HTTP 403)" >&2; exit 1 ;;
esac
echo "args: $*"; [[ ${1:-} == stdin ]] && cat; exit 0
G
chmod +x "$T/real/gh"
export RUNNER_TEMP="$T/rt" GITHUB_ENV="$T/env" GITHUB_PATH="$T/path" GITHUB_RUN_ID=77 GITHUB_RUN_ATTEMPT=1 GITHUB_EVENT_NAME=workflow_dispatch OT_QUEUED_AT=1765200000
mkdir -p "$RUNNER_TEMP"; : > "$GITHUB_ENV"; : > "$GITHUB_PATH"
PATH="$T/real:$PATH" bash "$ROOT/tools/oma_timing.sh" install shard-3 2> /dev/null
F=$(sed -n 's/^OT_FILE=//p' "$GITHUB_ENV"); W=$(cat "$GITHUB_PATH")
[[ -n $F && -f $F && -x $W/gh ]] && ok "install: file and wrapper" || bad "install: $F $W"
jq -e 'select(.k == "job") | .job == "shard-3" and .run == 77 and .queued == 1765200000000 and .start > 0' "$F" > /dev/null && ok "job line" || bad "job line: $(cat "$F")"
jq -e 'select(.k == "rate" and .at == "begin") | .v[] | select(.r == "core") | .left == 995' "$F" > /dev/null && ok "rate at begin" || bad "rate"
export OT_FILE=$F PATH="$W:$T/real:$PATH"
out=$(gh api repos/a/b/pulls/123/files?per_page=100 --jq .x); rc=$?
[[ $out == "args: api repos/a/b/pulls/123/files?per_page=100 --jq .x" && $rc == 0 ]] && ok "wrapper: same output" || bad "wrapper output: $out ($rc)"
out=$(printf 'hello\n' | gh stdin x); [[ $out == $'args: stdin x\nhello' ]] && ok "wrapper: standard input" || bad "stdin: $out"
err=$(gh api -X POST repos/a/b/fail 2>&1 > /dev/null); rc=$?
[[ $rc == 1 && $err == *"secondary rate limit"* ]] && ok "wrapper: exit status and standard error" || bad "fail: $rc $err"
gh run list -R a/b -w batch-pr.yml > /dev/null
jq -se 'map(select(.k == "gh")) | map(.c) == ["api repos/X/X/pulls/N/files", "stdin x", "api repos/X/X/fail", "run list"]' "$F" > /dev/null && ok "kinds" || bad "kinds: $(jq -c 'select(.k == "gh") | .c' "$F")"
jq -se 'map(select(.k == "gh" and .c == "api repos/X/X/fail")) | .[0] | .rc == 1 and .http == 403 and .lim == 2' "$F" > /dev/null && ok "failure: http and limit" || bad "failure line"
source "$ROOT/tools/oma_timing.sh"
ot_begin claim; ot_end claim n=12 exit=0 why='a b"c' s=x b=1; ot_event listed n=7974
jq -se 'map(select(.k == "stage" and .s == "claim")) | .[0] | .n == 12 and .exit == 0 and .why == "a_b_c" and .e >= .b and .b > 1' "$F" > /dev/null && ok "stage line" || bad "stage: $(grep claim "$F")"
bash "$ROOT/tools/oma_timing.sh" mark setup begin; sleep 0.05; bash "$ROOT/tools/oma_timing.sh" mark setup end ok=1
jq -se 'map(select(.k == "stage" and .s == "setup")) | .[0] | .e - .b >= 40' "$F" > /dev/null && ok "mark across processes" || bad "mark"
s=$(OT_FILE="" bash -c 'source "$1/tools/oma_timing.sh"; ot_begin x; ot_end x; echo done' _ "$ROOT"); [[ $s == done ]] && ok "off without OT_FILE" || bad "off"
# ot_wrap: output, status and globals unchanged; ot_desc_<stage> adds words from the arguments
work() { echo "out $1"; G1=set; return "$2"; }
ot_desc_work() { printf 'arg=%s' "$1"; }
ot_wrap work work work   # (twice: wrapped once)
o=$(work a 0); work b 3 > /dev/null; rc=$?
[[ $o == "out a" && $rc == 3 && $G1 == set ]] && ok "wrap: output, status, globals" || bad "wrap: $o $rc ${G1:-}"
jq -se 'map(select(.k == "stage" and .s == "work")) | map([.arg, .exit]) == [["a", 0], ["b", 3]]' "$F" > /dev/null && ok "wrap: lines" || bad "wrap lines: $(grep '"work"' "$F")"
n0=$(wc -l < "$F"); OT_MAX_BYTES=10 gh api x > /dev/null; OT_MAX_BYTES=10 ot_event late
[[ $(wc -l < "$F") == $((n0 + 1)) ]] && tail -n 1 "$F" | grep -q '"s":"late"' && ok "cap: stage kept, gh dropped" || bad "cap"
unset LEANFAST_URL; sum=$(bash "$ROOT/tools/oma_timing.sh" send 2>&1)
[[ $sum == *"timing: "*"claim 1x"*"gh: 5 calls"*"1 failed, 1 rate-limited"* && $sum == *"not sent"* ]] && ok "send: summary" || bad "send: $sum"
jq -e '.job.job == "shard-3" and (.gh_slow | length) == 1 and (.rate | length) == 2 and (.stages | length) >= 4' "$F.send.json" > /dev/null && ok "send: body" || bad "body: $(cat "$F.send.json")"
exit $fail
