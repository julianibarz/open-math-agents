#!/usr/bin/env bash
# tools/oma_timing.sh: stage lines, the gh wrapper (same output, input and exit status; kind, HTTP status, rate limit),
# off without OT_FILE, ot_call, a TERM, the size caps, and send's summary (no checking server set: nothing sent).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail=0; ok() { echo "ok: $1"; }; bad() { echo "FAIL: $1" >&2; fail=1; }
# a fake gh: echoes its arguments and standard input; "api fail/..." fails with HTTP 403 and a secondary rate limit
mkdir -p "$T/real"; cat > "$T/real/gh" <<'G'
#!/usr/bin/env bash
case "$*" in
  "api rate_limit") echo '{"resources":{"core":{"used":5,"remaining":995,"reset":1},"search":{"used":1,"remaining":29,"reset":2}}}'; exit 0 ;;
  sleep*) exec sleep 31.7 ;;
  errslow) echo "early line" >&2; sleep 1; exit 0 ;;
  slowfail) echo "gh: You have exceeded a secondary rate limit (HTTP 403)" >&2; exec sleep 31.7 ;;
  *fail*) echo "gh: You have exceeded a secondary rate limit (HTTP 403)" >&2; exit 1 ;;
esac
echo "args: $*"; [[ ${1:-} == stdin ]] && cat; exit 0
G
chmod +x "$T/real/gh"
export RUNNER_TEMP="$T/rt" GITHUB_ENV="$T/env" GITHUB_PATH="$T/path" GITHUB_RUN_ID=77 GITHUB_RUN_ATTEMPT=1 GITHUB_EVENT_NAME=workflow_dispatch OT_QUEUED_AT=1765200000 GH_TOKEN=dummy OT_RATE=1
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
gh run list -R a/b -w batch-pr.yml > /dev/null; gh api repos/a/b/commits/0123456789abcdef0123456789abcdef01234567/status > /dev/null; gh api > /dev/null
jq -se 'map(select(.k == "gh")) | map(.c) == ["api repos/X/X/pulls/N/files", "stdin x", "api repos/X/X/fail", "run list", "api repos/X/X/commits/N/status", "api"]' "$F" > /dev/null && ok "kinds" || bad "kinds: $(jq -c 'select(.k == "gh") | .c' "$F")"
jq -se 'map(select(.k == "gh" and .c == "api repos/X/X/fail")) | .[0] | .rc == 1 and .http == 403 and .lim == 2' "$F" > /dev/null && ok "failure: http and limit" || bad "failure line"
source "$ROOT/tools/oma_timing.sh"
ot_begin claim; ot_end claim n=12 exit=0 why='a b"c' s=x b=1; ot_event listed n=7974
jq -se 'map(select(.k == "stage" and .s == "claim")) | .[0] | .n == 12 and .exit == 0 and .why == "a_b_c" and .e >= .b and .b > 1' "$F" > /dev/null && ok "stage line" || bad "stage: $(grep claim "$F")"
bash "$ROOT/tools/oma_timing.sh" mark setup begin; sleep 0.05; bash "$ROOT/tools/oma_timing.sh" mark setup end ok=1
jq -se 'map(select(.k == "stage" and .s == "setup")) | .[0] | .e - .b >= 40' "$F" > /dev/null && ok "mark across processes" || bad "mark"
s=$(OT_FILE="" bash -c 'source "$1/tools/oma_timing.sh"; ot_begin x; ot_end x; echo done' _ "$ROOT"); [[ $s == done ]] && ok "off without OT_FILE" || bad "off"
# standard error as it comes, before the call ends; no file left behind
(gh errslow 2> "$T/early" > /dev/null &) ; sleep 0.6; grep -q "early line" "$T/early" && ok "wrapper: standard error streamed" || bad "stderr not streamed: $(cat "$T/early")"
sleep 1.5; ! ls "${F%/*}"/gh-err.* > /dev/null 2>&1 && ok "wrapper: no file left" || bad "left: $(ls "${F%/*}")"
# a caller's standard error that is a regular file (site_batch.sh 2> "$BC.site.log"): appended to, never truncated
{ echo before >&2; gh fail/z > /dev/null; echo after >&2; } 2> "$T/log"
[[ $(head -n 1 "$T/log") == before && $(tail -n 1 "$T/log") == after && $(grep -c "secondary rate limit" "$T/log") == 1 ]] && tr -d '\000' < "$T/log" | cmp -s - "$T/log" &&
  ok "wrapper: a caller's log file kept whole" || bad "log: $(od -c "$T/log" | head -5)"
# no polling: 20 calls well under a second each on top of the fake gh
t0=$(date +%s%3N); for _ in $(seq 1 20); do gh api x > /dev/null; done; t1=$(date +%s%3N)
(( t1 - t0 < 2000 )) && ok "wrapper: 20 calls in $((t1 - t0)) ms" || bad "wrapper slow: 20 calls in $((t1 - t0)) ms"
# the tail's file cannot be written (a directory without write access; not as root): stderr still passed through whole,
# nothing else written to it, the call still recorded
if (( $(id -u) != 0 )); then
  mkdir -p "$T/ro"; cp "$F" "$T/ro/f"; chmod 555 "$T/ro"
  { echo before >&2; OT_FILE="$T/ro/f" gh fail/w > /dev/null; echo after >&2; } 2> "$T/log2"
  [[ $(cat "$T/log2") == $'before\ngh: You have exceeded a secondary rate limit (HTTP 403)\nafter' ]] && ok "wrapper: tail unwritable, stderr whole" || bad "ro: $(cat "$T/log2")"
  jq -se 'map(select(.k == "gh" and .c == "fail/w")) | length == 1' "$T/ro/f" > /dev/null && ok "wrapper: tail unwritable, call recorded" || bad "ro line: $(grep fail/w "$T/ro/f")"
  chmod 755 "$T/ro"
fi
# timeout signals the whole process group: the call's HTTP status and rate limit are still recorded
timeout -s TERM 1 gh slowfail > /dev/null 2>&1; sleep 0.3
jq -se 'map(select(.k == "gh" and .c == "slowfail")) | .[0] | .rc == 143 and .http == 403 and .lim == 2' "$F" > /dev/null && ok "wrapper: timeout, status and limit kept" || bad "timeout line: $(grep slowfail "$F")"
pkill -f "sleep 31.7" 2> /dev/null || true
# ot_call: output, status and globals unchanged (the function runs in this shell); ot_desc_<stage> adds k=v words
work() { echo "out $1"; G1=set; return "$2"; }
ot_desc_work() { printf 'arg=%s' "$1"; }
o=$(ot_call work work a 0); ot_call work work b 3 > /dev/null; rc=$?
[[ $o == "out a" && $rc == 3 && $G1 == set ]] && ok "ot_call: output, status, globals" || bad "ot_call: $o $rc ${G1:-}"
jq -se 'map(select(.k == "stage" and .s == "work")) | map([.arg, .exit]) == [["a", 0], ["b", 3]]' "$F" > /dev/null && ok "ot_call: lines" || bad "ot_call lines: $(grep '"work"' "$F")"
ot_desc_bad() { return 1; }; ot_call bad work c 0 > /dev/null && ok "ot_call: a failing description" || bad "ot_call desc"
o=$(OT_FILE="" ot_call work work d 4); rc=$?; [[ $o == "out d" && $rc == 4 ]] && ok "ot_call: off" || bad "ot_call off: $o $rc"
# a TERM from timeout reaches the real gh (no orphan), and the call is still recorded
t0=$(date +%s); timeout -s TERM 1 gh sleep > /dev/null 2>&1; rc=$?; t1=$(date +%s)
sleep 0.3; [[ $rc == 124 ]] && (( t1 - t0 < 5 )) && ! pgrep -f "sleep 31.7" > /dev/null && ok "wrapper: TERM passed on" || bad "TERM: $rc $((t1 - t0)) s"
jq -se 'map(select(.k == "gh" and .c == "sleep")) | length == 1' "$F" > /dev/null && ok "wrapper: TERM, call recorded" || bad "TERM line"
# (as from a foreground caller: SIGINT not ignored)
env --default-signal=INT gh sleep > /dev/null 2>&1 & wp=$!; sleep 0.5; kill -INT "$wp"; t0=$(date +%s); wait "$wp"; rc=$?; sleep 0.3
[[ $rc == 130 ]] && (( $(date +%s) - t0 < 5 )) && ! pgrep -f "sleep 31.7" > /dev/null && ok "wrapper: INT passed on" || { bad "INT: $rc"; pkill -f "sleep 31.7"; }
# caps: past the soft cap a stage line is kept and an ordinary gh call dropped; past the hard cap nothing is written
n0=$(wc -l < "$F"); OT_MAX_BYTES=10 gh api x > /dev/null; OT_MAX_BYTES=10 ot_event late
[[ $(wc -l < "$F") == $((n0 + 1)) ]] && tail -n 1 "$F" | grep -q '"s":"late"' && ok "cap: stage kept, gh dropped" || bad "cap"
rm -f "$F.cut"; n0=$(wc -l < "$F"); OT_HARD_BYTES=10 ot_event later; OT_HARD_BYTES=10 gh api fail/y > /dev/null 2>&1
[[ $(wc -l < "$F") == "$n0" && -f $F.cut ]] && ok "hard cap: nothing written, marked cut" || bad "hard cap"
unset LEANFAST_URL; sum=$(bash "$ROOT/tools/oma_timing.sh" send 2>&1)
[[ $sum == *"timing: "*"claim 1x"*"(cut at the size cap)"*"gh: 32 calls"*"5 failed, 3 rate-limited"* && $sum == *"not sent"* ]] && ok "send: summary" || bad "send: $sum"
jq -e '.truncated == 1 and .job.job == "shard-3" and (.gh_slow | length) == 5 and (.rate | length) == 2 and (.stages | length) >= 4' "$F.send.json" > /dev/null && ok "send: body" || bad "body: $(cat "$F.send.json")"
# over 4,000 stage lines: every name keeps its latest lines in proportion (at least 50), the count dropped reported
G="$T/many.jsonl"; : > "$G"
{ for i in $(seq 1 6000); do d=100; (( i <= 2000 )) && d=2000; echo "{\"k\":\"stage\",\"s\":\"check_file\",\"b\":$((1796000000000 + i)),\"e\":$((1796000000000 + i + d))}"; done
  echo '{"k":"stage","s":"main_clone","b":1796000000000,"e":1796000300000}'; } > "$G"
OT_FILE=$G OT_RATE=0 bash "$ROOT/tools/oma_timing.sh" send > /dev/null 2>&1
jq -e '(.stage_stats | map(select(.s == "check_file"))[0] | .n == 6000 and (.h | add) == 6000 and .ms == 4400000 and .max == 2000 and .h[7] == 2000 and .h[3] == 4000) and (.stages | map(select(.s == "main_clone")) | length) == 1 and (.stages | length) <= 4051 and .dropped > 1900 and .truncated == 2' "$G.send.json" > /dev/null &&
  ok "send: stages sampled, a rare stage kept" || bad "sampling: $(jq -c '{n: (.stages | length), dropped, truncated}' "$G.send.json")"
exit $fail
