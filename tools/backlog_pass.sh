#!/usr/bin/env bash
# One pass over the pull requests that waited under the old human-review rule (label needs-human-review): merge those
# whose latest check of their exact head commit was accepted, after re-running the linter from main; remove the label
# where that check rejected the commit. Covers every labelled pull request (all pages), LANES at a time, each lane in its
# own checkout of main. Needs: GH_TOKEN REPO [OMA_SITE] [LANES]; the current directory holds base/ (main).
set -uo pipefail
# The merger (backlog.yml, tools/merger_loop.sh v2) is the only caller now; an older merger still running from before
# tools/merger.v2 existed must not report twice, so it does nothing here.
if [ -e base/tools/merger.v2 ] && [ -z "${MERGER_V2:-}" ]; then exit 0; fi
if [ -e base/tools/merger.v3 ] && [ -z "${MERGER_V3:-}" ]; then exit 0; fi   # the v3 merger has taken over
# PB3: under .github/merger-publisher use the sole publisher (tools/writer_publish.py) is the only writer to main. This
# pass merges through the API, so it does nothing then; the labelled pull requests wait for the switch to go off.
if [[ -r base/tools/merger_spacing.sh ]] && ( source base/tools/merger_spacing.sh && merger_publisher_use ); then
  echo "backlog pass skipped: the sole publisher owns main (.github/merger-publisher use)"; exit 0
fi
LANES=${LANES:-3}
# flagged statements (content/open_review.json "flagged" on main, no proof on main yet): their proofs are left open
source "$(dirname "${BASH_SOURCE[0]}")/flagged_hold.sh" || exit 1
gh api --paginate "repos/$REPO/issues?state=open&labels=needs-human-review&per_page=100&sort=created&direction=asc" \
  --jq '.[] | select(.pull_request) | .number' > all.txt || true
# shared API budget: stop before it runs low (the verdicts of new proofs come first)
MINB=${BACKLOG_MIN_BUDGET:-0}
# Proofs whose statement was already checked (content/open_review.json: confirmed first, then the others) go first:
# a confirmed proof of an open problem counts on the site only once it is merged.
python3 -I - all.txt base/content/open_review.json <<'PY2' || true
import json, sys
nums = [l.strip() for l in open(sys.argv[1]) if l.strip()]
try:
    rv = json.load(open(sys.argv[2]))
except Exception:
    rv = {}
first = [str(v.get("pr")) for sec in ("confirmed", "known", "flagged") for v in rv.get(sec, {}).values() if v.get("pr")]
order = list(dict.fromkeys([n for n in first if n in set(nums)] + nums))
open(sys.argv[1], "w").write("".join(n + "\n" for n in order))
PY2
echo "$(wc -l < all.txt) pull requests in this batch"
# C1e round 3: the merger stops a pass gracefully (tools/merger_loop.sh backlog_pass_stop): it creates
# BACKLOG_STOP_FILE, and the pass ends after the pull request it is on (checked before each one, and again before a
# merge starts); only a pass still running after BACKLOG_STOP_WAIT (120 s) is killed.
stop_requested() { [[ -n ${BACKLOG_STOP_FILE:-} && -e $BACKLOG_STOP_FILE ]]; }
# C1e round 3: the credit of a merge is owed from before the API merge until credit.sh has answered. The merger's own
# retry inbox (CREDIT_RETRY_FILE: credit.sh's trap writes the same bare "<number>" line on a failed credit;
# tools/credit_retries.py retries it every 10 minutes) holds it meanwhile, so a kill between the merge and credit.sh
# (a restart's stop, the shutdown, `timeout 3000`) can no longer lose it.
# Round 4: "done <number>" (credit_attempts.log next to the inbox, as the retry worker writes it) is written ONLY once
# credit.sh exited 0 for a merge this pass made. That journal is never cleared during a job and one "done" drops every
# record of that number, earlier or later (credit_retries.py pending), so round 3's "done" on the unmerged paths (a
# refused merge, a 75, a pause, a merged:false read) blocked the retry of a later merge of the same pull request, and
# also settled a merge that had landed while the API answered an error. Every unmerged or uncertain path now leaves the
# record: it is harmless, since credit.sh's default mode (the retry's) sends nothing for a pull request not merged by
# its own merge commit. Its cost is bounded per pass: credit_owed.txt next to the inbox ("owed <number> <epoch>") tells
# the retry worker to read such a pull request once (at most OWED_READS per pass, in rotation) and to retry it through
# credit.sh only once GitHub says merged (credit_retries.py check_owed); "merged <number>" marks a merge this pass made,
# retried as any other record. Round 5: nothing ever expires, so a late merge is still credited.
CREDIT_OWED_FILE=${CREDIT_RETRY_FILE:+${CREDIT_RETRY_FILE%/*}/credit_owed.txt}
credit_owed() {  # $1 PR: record the credit before the merge (fails: do not merge)
  [[ -n ${CREDIT_RETRY_FILE:-} && $CREDIT_RETRY_FILE != /dev/null ]] || return 0
  printf '%s\n' "$1" >> "$CREDIT_RETRY_FILE" &&
    printf 'owed %s %s\n' "$1" "$(date -u +%s)" >> "$CREDIT_OWED_FILE"
}
credit_merged() {  # $1 PR: this pass merged it (retried without a read first; best effort, the record is in the inbox)
  [[ -n ${CREDIT_RETRY_FILE:-} && $CREDIT_RETRY_FILE != /dev/null ]] || return 0
  printf 'merged %s\n' "$1" >> "$CREDIT_OWED_FILE" || :
}
credit_settled() {  # $1 PR: credit.sh exited 0 for the merge of $1 (and only then)
  [[ -n ${CREDIT_RETRY_FILE:-} && $CREDIT_RETRY_FILE != /dev/null ]] || return 0
  printf 'done %s\n' "$1" >> "${CREDIT_RETRY_FILE%/*}/credit_attempts.log"
}
lane() {  # $1 = lane number; works in lane_$1/ with its own base/ checkout and prs.txt
  cd "lane_$1" || return
  N=0
  while read -r PR; do
    if stop_requested; then echo "stop requested: ending this pass (lane $1) before #$PR"; break; fi
    if [ "$MINB" -gt 0 ] && [ $((N % 10)) = 0 ]; then
      R0=$(gh api rate_limit --jq .resources.core.remaining 2>/dev/null || echo 9999)
      [ "$R0" -lt "$MINB" ] && { echo "budget low ($R0 left): stopping this pass"; break; }
    fi
  N=$((N+1))
  gh api "repos/$REPO/pulls/$PR" > pr.json || continue
  # merged or closed meanwhile (by a verdict or another lane): nothing to do
  [ "$(jq -r .state pr.json)" = open ] || continue
  [ "$(jq -r .base.ref pr.json)" = main ] || continue   # only pull requests into main are merged
  jq -e '.labels | map(.name) | index("needs-human-review")' pr.json >/dev/null || continue
  # an infrastructure proposal ("[infra] ..." title) is never merged automatically, whatever it touches
  jq -e '(.title // "") | test("^\\s*\\[(infra|batch)\\]"; "i") | not' pr.json >/dev/null || { echo "#$PR: infrastructure proposal or batch, left for a person or the batch job"; continue; }
  # on hold (tools/merger_hold.txt on main, as in merger_loop.sh): never merged by this lane either
  if [ -s base/tools/merger_hold.txt ] && grep -qx "$PR" <(sed 's/#.*//; s/[^0-9]//g' base/tools/merger_hold.txt); then echo "#$PR: on hold (tools/merger_hold.txt), left open"; continue; fi
  SHA=$(jq -r .head.sha pr.json)
  gh api "repos/$REPO/pulls/$PR/files" > files.json || continue
  if [ "$(jq 'length' files.json)" != 1 ] || [ "$(jq -r '.[0].status' files.json)" != added ]; then echo "#$PR: not a single new file, left for a person"; continue; fi
  FPATH=$(jq -r '.[0].filename' files.json)
  echo "$FPATH" | grep -qE '^(proofs|reductions|statements)/[A-Za-z0-9_.'"'"'-]+\.lean$' || { echo "#$PR: unexpected path"; continue; }
  if [[ $FPATH == proofs/* ]] && HELD=$(flagged_hold "$(basename "$FPATH" .lean)" base); then echo "#$PR: $HELD, left open"; continue; fi
  # the latest completed check of this exact commit
  RUN=$(gh api "repos/$REPO/actions/runs?head_sha=$SHA&event=pull_request&status=completed&per_page=20" \
        --jq '[.workflow_runs[] | select(.name=="check-proof")] | sort_by(.created_at) | last | .id // empty')
  [ -n "$RUN" ] || { echo "#$PR: no completed check for $SHA"; continue; }
  rm -rf art; gh run download "$RUN" --repo "$REPO" -n verdict -D art >/dev/null 2>&1 || { echo "#$PR: no verdict artifact"; continue; }
  V=$(jq -r .verdict art/verdict.json)
  if [ "$V" = rejected ]; then
    # the latest check of this commit refused it (the author was told so in the check's comment): not waiting for anyone
    gh pr edit "$PR" --repo "$REPO" --remove-label needs-human-review >/dev/null 2>&1; echo "#$PR: latest check rejected, label removed"; continue
  fi
  [ "$V" = accepted ] || { echo "#$PR: check verdict is $V"; continue; }
  if gh api -H 'Accept: application/vnd.github.raw+json' "repos/$REPO/contents/$FPATH?ref=main" > incumbent.lean 2> incumbent.err; then
    if [[ "$FPATH" == proofs/* ]]; then
      # A proof filed as an addition can qualify as a replacement after another proof lands.
      # Leave eligible or unreadable proofs open for the normal shortest-proof review.
      gh api -H 'Accept: application/vnd.github.raw+json' "repos/$REPO/contents/$FPATH?ref=$SHA" > submitted.lean || continue
      [[ -s incumbent.lean && -s submitted.lean ]] || continue
      LENGTHS=$(python3 -I base/tools/prooflen.py incumbent.lean submitted.lean) || continue
      case "$LENGTHS" in
        "not_shorter "*) ;;
        "shorter "*) echo "#$PR: shorter proof ($LENGTHS), left open for review"; continue ;;
        *) continue ;;
      esac
    fi
    # The artifact and comparison belong to the head read above. A revision gets its own review.
    CURRENT=$(gh api "repos/$REPO/pulls/$PR" --jq 'select(.state == "open" and .base.ref == "main" and any(.labels[]; .name == "needs-human-review")) | .head.sha') || continue
    [ "$CURRENT" = "$SHA" ] || continue
    gh pr comment "$PR" --repo "$REPO" --body "Closing: \`$FPATH\` is already on main (another proof of the same target was merged first). Thank you; take the next problem." >/dev/null
    gh pr close "$PR" --repo "$REPO" >/dev/null; gh pr edit "$PR" --repo "$REPO" --remove-label needs-human-review >/dev/null 2>&1
    continue
  elif ! grep -q "HTTP 404" incumbent.err; then
    echo "#$PR: could not read the path on main; left for a later pass"; continue
  fi
  # the linter from main, on the exact file of the checked commit
  mkdir -p "base/$(dirname "$FPATH")"
  gh api "repos/$REPO/contents/$FPATH?ref=$SHA" --jq .content | base64 -d > "base/$FPATH" || continue
  if ! (cd base && python3 -I tools/lint.py "$FPATH" data/catalog.json > "${RELINT:-/tmp/relint.json}"); then
    echo "#$PR: trusted lint refused: $(jq -c .errors "${RELINT:-/tmp/relint.json}")"; rm -f "base/$FPATH"; continue
  fi
  rm -f "base/$FPATH"
  KIND=$(python3 -I -c 'import json,os;d=json.load(open(os.environ.get("RELINT","/tmp/relint.json")));print(d["type"] if d["type"] in ("reduction","statement") else d["kind"])')
  if [ "$KIND" = open ]; then
    MSG="**Merged.** The Lean checker had accepted this proof; it waited for a review under an old rule, now replaced. It is credited to you now. On the site it shows as *proof accepted, statement being verified* until the formal statement is checked against the original problem; then it counts as an open problem solved."
  elif [ "$KIND" = statement ]; then
    MSG="**Merged.** The statement compiled; it waited for a review under an old rule, now replaced. The problem is provable by everyone now and the formalization is credited to you. Its faithfulness to the source is checked separately."
  else
    MSG="**Merged.** The Lean checker had accepted this; it waited for a review under an old rule, now replaced. Credited to you now."
  fi
  if stop_requested; then echo "stop requested: ending this pass (lane $1) before merging #$PR"; break; fi
  [ "$(jq -r .draft pr.json)" = true ] && gh pr ready "$PR" --repo "$REPO" >/dev/null 2>&1
  credit_owed "$PR" || { echo "#$PR: could not record the credit as owed; not merged in this pass"; continue; }
  MERGED=0
  for TRY in 1 2 3 4 5; do
    # A paused sweep preserves its labels and can begin again on the next pass.
    if [[ ${OMA_WRITER_SPACING:-} == 1 && -e $GITHUB_WORKSPACE/writer-has-claims ]]; then return; fi
    RC=0
    OUT="$(writer_api_merge pr merge "$PR" --repo "$REPO" --squash --match-head-commit "$SHA" 2>&1)" || RC=$?
    if [[ $RC == 0 ]]; then MERGED=1; break; fi
    # 75: refused before any request. Not proof that nothing merged: an earlier try may have landed while it answered
    # an error (502), and the shared clock then refuses the next one. The record stays either way.
    if [[ $RC == 75 ]]; then return; fi
    echo "#$PR merge attempt $TRY: ${OUT:0:160}"
    echo "$OUT" | grep -qiE "base branch was modified|try the merge again|is not mergeable|timeout|502|503" || break
    sleep $((3 * TRY))
  done
  if [ "$MERGED" = 1 ]; then
    credit_merged "$PR"
    gh pr comment "$PR" --repo "$REPO" --body "$MSG" >/dev/null
    gh pr edit "$PR" --repo "$REPO" --remove-label needs-human-review >/dev/null 2>&1
    # exit 0: credited, or refused for good (as the retry worker settles a record); otherwise credit.sh's own trap has
    # added the number again, and the record stays owed
    if CREDIT_FILES=files.json bash base/tools/credit.sh "$PR" >/dev/null 2>&1; then credit_settled "$PR"
    else echo "#$PR: credit will be retried by the merger"; fi
    echo "#$PR: merged ($KIND)"
  else
    # (no "merged" read here: one REST read right after a merge can still say merged:false) The record stays.
    echo "#$PR: not merged in this pass (or GitHub has not said so yet); its credit record stays on the retry list"
  fi
  done < prs.txt
  echo "done: $N looked at (lane $1)"
}
prepare_backlog_lane() {
  local dir=$1 size
  rm -rf -- "$dir" && mkdir -p -- "$dir" || return 1
  if [[ "$LANES" == 1 && ${BACKLOG_REUSE_BASE:-0} == 1 ]]; then
    # The merger supplies a private snapshot for this pass. Lint writes into it.
    [[ -r base/tools/lint.py ]] && ln -s -- ../base "$dir/base" || return 1
    size=$(du -sm base 2>/dev/null | awk 'NR == 1 {print $1}') || size=unknown
    echo "backlog batch: reusing private checkout (${size:-unknown} MiB on disk)"
  else
    cp -a "$(readlink -f base)" "$dir/base"
  fi
}

source base/tools/merger_spacing.sh || exit 1
PIDS=()
trap 'kill "${PIDS[@]}" 2>/dev/null' TERM INT
for L in $(seq 0 $((LANES - 1))); do
  if ! prepare_backlog_lane "lane_$L" ||
     ! awk -v n="$LANES" -v l="$L" 'NR % n == l' all.txt > "lane_$L/prs.txt"; then
    echo "backlog batch: failed to prepare lane $L checkout or PR list" >&2
    kill "${PIDS[@]}" 2>/dev/null || true
    wait
    exit 1
  fi
  RELINT="$PWD/lane_$L/relint.json" lane "$L" &
  PIDS+=($!)
done
wait
