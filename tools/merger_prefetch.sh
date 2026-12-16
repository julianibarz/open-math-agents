#!/usr/bin/env bash
# Wave head prefetch (16 Dec). Sourced by tools/merger_loop.sh (the dispatcher) and tools/verdict_one.sh (a review).
#
# 16 Dec 06:00-06:20Z: each review fetched its own refs/pull/<n>/head and main from GitHub (verdict_one.sh head_files);
# 98 of 133 such fetches timed out (~32 s each) under gitmon throttling, and 55 of those 98 reviews ended with no
# decision. One connection per review, ~48 slots: the merger throttles itself.
#
# Here the dispatcher fetches the heads of the next queued pull requests together: every MERGER_PREFETCH_EVERY (60) s,
# at most one pass in the background, up to MERGER_PREFETCH_ROWS (48) queued rows not yet held, in chunks of
# MERGER_PREFETCH_CHUNK (16). Per chunk: one ls-remote of the chunk's refs (a ref that is gone or moved is dropped,
# so one bad ref never fails the chunk), then one fetch into a NEW bare stage repository (depth 2, no blobs, main
# included: head, parent and main as trees), then one fetch of the blobs each head adds or changes. Every stage is
# written once and never changed after its rows are published in $ROOT/heads/index.tsv ("pr head stage epoch"), so
# readers need no lock; stages older than MERGER_PREFETCH_KEEP (2700) s are deleted (a review lasts at most 1200 s).
#
# A review whose pull request and exact head are in the index, younger than MERGER_PREFETCH_AGE (300) s, describes
# the head from the stage (batch_heads.py files, as head_files does) and copies into its slot only the objects the
# head adds over its parent (commit, changed trees, blobs; unpack-objects, no refs, no alternates), so git_merge.sh
# finds the head commit and the file locally. Anything missing or not matching: today's path (its own fetch).
#
# Trusted switch on main: .github/merger-wave-prefetch = "use" (anything else, or no file: off, at once, no restart).
# Off by default; turn on for a measured hour.

prefetch_on() {
  local mode=""
  read -r mode 2>/dev/null < "${1:-$ROOT}/base/.github/merger-wave-prefetch" || return 1
  [[ $mode == use && ${MERGER_PREFETCH:-1} == 1 ]]
}

PREFETCH_PID=${PREFETCH_PID:-}
PREFETCH_NEXT=${PREFETCH_NEXT:-0}
prefetch_maybe_start() {  # $1 now; the dispatcher calls it every pass
  local now=$1
  prefetch_on || return 0
  if [[ -n $PREFETCH_PID ]] && kill -0 "$PREFETCH_PID" 2>/dev/null; then return 0; fi
  [[ -z $PREFETCH_PID ]] || wait "$PREFETCH_PID" 2>/dev/null || :
  PREFETCH_PID=""
  (( now >= PREFETCH_NEXT )) || return 0
  PREFETCH_NEXT=$(( now + ${MERGER_PREFETCH_EVERY:-60} ))
  ( prefetch_pass "$now" >> "$ROOT/merger_out.txt" 2>&1 ) &
  PREFETCH_PID=$!
}

# "pr head" rows to prefetch: ordinary queued rows whose title ends "#<pr>", not given yet, not already indexed
prefetch_wanted() {  # $1 how many
  local id sha att url upd conc title mode pr
  local -A have=() seen=()
  if [[ -s $ROOT/heads/index.tsv ]]; then
    while read -r pr sha _; do have[$pr.$sha]=1; done < "$ROOT/heads/index.tsv"
  fi
  local n=0
  while IFS=$'\t' read -r id sha att url upd conc title mode; do
    [[ $sha =~ ^[0-9a-f]{40}$ && $title =~ \#([1-9][0-9]*)$ ]] || continue
    pr=${BASH_REMATCH[1]}
    [[ -z ${have[$pr.$sha]:-} && -z ${seen[$pr.$sha]:-} && ! -e $ROOT/done/pr.$pr.$sha ]] || continue
    seen[$pr.$sha]=1
    printf '%s %s\n' "$pr" "$sha"
    (( ++n < $1 )) || break
  done < <(head -n 2000 "$ROOT/queue.tsv" 2>/dev/null)
}

prefetch_chunk() {  # $1 chunk number; stdin "pr head" rows. Prints one log line.
  local k=$1 cfg stage t0 pr head ref adv n=0 m=0 b=0 rc=0 oid
  local -a pairs=() refs=() wants=() blobs=() keep=()
  while read -r pr head; do pairs+=("$pr $head"); refs+=("refs/pull/$pr/head"); done
  (( ${#pairs[@]} )) || return 0
  n=${#pairs[@]}
  cfg=$(git -C "$ROOT/base" rev-parse --path-format=absolute --git-path config) || return 1
  t0=$(date +%s)
  timeout -k 2 20 git -C "$ROOT/base" ls-remote --refs origin "${refs[@]}" > "$ROOT/heads/ls.$k" 2> "$ROOT/heads/ls.$k.err" || rc=$?
  if (( rc )); then
    declare -F note_failfast >/dev/null && OMA_FAILFAST_FILE="$ROOT/gh-failfast.tsv" note_failfast "$ROOT/heads/ls.$k.err"
    echo "$(date -u +%H:%M:%S) prefetch: chunk $k: ls-remote of $n heads failed (exit $rc, $(( $(date +%s) - t0 )) s)"
    rm -f "$ROOT/heads/ls.$k" "$ROOT/heads/ls.$k.err"; return 1
  fi
  for pair in "${pairs[@]}"; do
    pr=${pair%% *}; head=${pair#* }
    grep -Fqx -- "$head"$'\t'"refs/pull/$pr/head" "$ROOT/heads/ls.$k" || continue
    keep+=("$pair"); wants+=("+refs/pull/$pr/head:refs/h/$pr")
  done
  rm -f "$ROOT/heads/ls.$k" "$ROOT/heads/ls.$k.err"
  m=${#keep[@]}
  (( m )) || { echo "$(date -u +%H:%M:%S) prefetch: chunk $k: 0 of $n heads still advertised"; return 0; }
  stage="$ROOT/heads/s.$t0.$k"
  rm -rf -- "$stage"
  git init -q --bare "$stage" &&
    git --git-dir="$stage" config include.path "$cfg" &&
    git --git-dir="$stage" config gc.auto 0 && git --git-dir="$stage" config maintenance.auto false &&
    git --git-dir="$stage" config remote.origin.promisor true &&
    git --git-dir="$stage" config remote.origin.partialclonefilter blob:none || { rm -rf -- "$stage"; return 1; }
  rc=0
  timeout -k 5 "${MERGER_PREFETCH_FETCH_TIMEOUT:-120}" git --git-dir="$stage" fetch -q --no-tags --no-write-fetch-head \
    --depth 2 --filter=blob:none origin "+refs/heads/main:refs/m" "${wants[@]}" 2> "$stage/fetch.err" || rc=$?
  if (( rc )); then
    declare -F note_failfast >/dev/null && OMA_FAILFAST_FILE="$ROOT/gh-failfast.tsv" note_failfast "$stage/fetch.err"
    echo "$(date -u +%H:%M:%S) prefetch: chunk $k: fetch of $m heads failed (exit $rc, $(( $(date +%s) - t0 )) s)"
    rm -rf -- "$stage"; return 1
  fi
  # the blobs each head adds or changes over its single parent (anything else stays on today's path)
  local -a ready=()
  for pair in "${keep[@]}"; do
    pr=${pair%% *}; head=${pair#* }
    [[ $(git --no-lazy-fetch --git-dir="$stage" rev-parse --verify -q "refs/h/$pr") == "$head" ]] || continue
    [[ $(git --no-lazy-fetch --git-dir="$stage" rev-list --parents -n 1 "$head" 2>/dev/null | wc -w) == 2 ]] || continue
    local these=()
    while read -r _ _ _ oid st _; do
      [[ $st == A || $st == M ]] && [[ $oid =~ ^[0-9a-f]{40}$ ]] && these+=("$oid")
    done < <(git --no-lazy-fetch --git-dir="$stage" diff-tree -r --no-renames "$head^" "$head" 2>/dev/null | sed 's/^://' | tr '\t' ' ')
    (( ${#these[@]} >= 1 && ${#these[@]} <= 4 )) || continue
    blobs+=("${these[@]}"); ready+=("$pair")
  done
  if (( ${#blobs[@]} )); then
    rc=0
    # the way git's own lazy fetch asks for missing blobs (a bare blob id as a refspec fails the connectivity check)
    printf '%s\n' "${blobs[@]}" | timeout -k 5 60 git -c fetch.negotiationAlgorithm=noop --git-dir="$stage" fetch -q origin \
      --no-tags --no-write-fetch-head --recurse-submodules=no --filter=blob:none --stdin 2> "$stage/fetch.err" || rc=$?
    if (( rc )); then
      declare -F note_failfast >/dev/null && OMA_FAILFAST_FILE="$ROOT/gh-failfast.tsv" note_failfast "$stage/fetch.err"
      echo "$(date -u +%H:%M:%S) prefetch: chunk $k: blob fetch failed (exit $rc, $(( $(date +%s) - t0 )) s): $(tail -c 300 "$stage/fetch.err" | tr '\n' ' ')"
      rm -rf -- "$stage"; return 1
    fi
  fi
  local now; now=$(date +%s)
  for pair in "${ready[@]}"; do
    pr=${pair%% *}; head=${pair#* }
    # publish only heads whose added/changed blobs are all here
    git --no-lazy-fetch --git-dir="$stage" diff-tree -r --no-renames "$head^" "$head" 2>/dev/null | sed 's/^://' | tr '\t' ' ' |
      while read -r _ _ _ oid st _; do [[ $st == A || $st == M ]] || continue; git --no-lazy-fetch --git-dir="$stage" cat-file -e "$oid" || exit 1; done ||
      continue
    printf '%s %s %s %s\n' "$pr" "$head" "$stage" "$now" >> "$ROOT/heads/index.tsv"
    b=$(( b + 1 ))
  done
  echo "$(date -u +%H:%M:%S) prefetch: chunk $k: $n asked, $m advertised, $b ready in $(( now - t0 )) s"
}

prefetch_pass() {  # $1 now
  local now=$1 k=0 keep=${MERGER_PREFETCH_KEEP:-2700} chunk=${MERGER_PREFETCH_CHUNK:-16} d
  mkdir -p "$ROOT/heads" || return 1
  # delete old stages and their index rows first (no review reads a stage older than MERGER_PREFETCH_AGE)
  for d in "$ROOT"/heads/s.*; do
    [[ -d $d && ${d##*/s.} =~ ^([1-9][0-9]{9})\.[0-9]+$ ]] || continue
    (( now - BASH_REMATCH[1] > keep )) && rm -rf -- "$d"
  done
  if [[ -s $ROOT/heads/index.tsv ]]; then
    awk -v t=$(( now - keep )) '$4 >= t' "$ROOT/heads/index.tsv" > "$ROOT/heads/index.tmp" &&
      mv -f "$ROOT/heads/index.tmp" "$ROOT/heads/index.tsv"
  fi
  prefetch_on || return 0
  local -a rows=()
  mapfile -t rows < <(prefetch_wanted "${MERGER_PREFETCH_ROWS:-48}")
  local i
  for (( i = 0; i < ${#rows[@]}; i += chunk )); do
    k=$(( k + 1 ))
    printf '%s\n' "${rows[@]:i:chunk}" | prefetch_chunk "$k" || :
    prefetch_on || break
  done
}

# Review side (verdict_one.sh head_files). Returns 0 with files.json and mergebase.txt written and the head's new
# objects in the slot; 1 for today's path. Needs PR, HEAD_SHA, HEAD_GRAPH helpers (main_graph) from verdict_one.sh.
prefetched_head() {
  local root=${GITHUB_WORKSPACE:-} pr stage at row main parent
  [[ $root == /* ]] && prefetch_on "$root" && [[ -s $root/heads/index.tsv ]] || return 1
  row=$(awk -v p="$PR" -v h="$HEAD_SHA" '$1 == p && $2 == h { r = $0 } END { if (r) print r }' "$root/heads/index.tsv") || return 1
  read -r pr _ stage at <<< "$row"
  [[ $pr == "$PR" && -d $stage && $at =~ ^[1-9][0-9]{9}$ ]] || return 1
  (( $(date +%s) - at <= ${MERGER_PREFETCH_AGE:-300} )) || return 1
  main=$(git --no-lazy-fetch --git-dir="$stage" rev-parse --verify -q refs/m) &&
    parent=$(git --no-lazy-fetch --git-dir="$stage" rev-parse --verify -q "$HEAD_SHA^") || return 1
  main_graph "$main" || return 1
  GIT_NO_LAZY_FETCH=1 python3 -I base/tools/batch_heads.py files "$stage" "$HEAD_GRAPH" "$main" "$PR" "$HEAD_SHA" \
    > head-files.json || return 1
  # only what the head adds over its parent: the commit, its changed trees and blobs (all fetched into the stage)
  git --no-lazy-fetch --git-dir="$stage" rev-list --objects --no-object-names "$HEAD_SHA" "^$parent" > prefetch.objs &&
    git --no-lazy-fetch --git-dir="$stage" pack-objects -q --stdout < prefetch.objs > prefetch.pack &&
    git -C base unpack-objects -q < prefetch.pack &&
    git --no-lazy-fetch -C base cat-file -e "$HEAD_SHA^{commit}" || { rm -f prefetch.objs prefetch.pack; return 1; }
  rm -f prefetch.objs prefetch.pack
  mv head-files.json files.json && echo "$main" > mergebase.txt
}
