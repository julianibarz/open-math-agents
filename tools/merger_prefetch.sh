#!/usr/bin/env bash
# Wave head prefetch (16 Dec). Sourced by tools/merger_loop.sh (the dispatcher) and tools/verdict_one.sh (a review).
#
# 16 Dec 06:00-06:20Z: each review fetched its own refs/pull/<n>/head and main from GitHub (verdict_one.sh head_files);
# 98 of 133 such fetches timed out (~32 s each) under gitmon throttling, and 55 of those 98 reviews ended with no
# decision. One connection per review, ~48 slots: the merger throttles itself.
#
# Here the dispatcher fetches the heads of the next queued pull requests together: every MERGER_PREFETCH_EVERY (60) s,
# at most one pass (a lock, so a reloaded dispatcher cannot run a second), in the background, outside GitHub back-off
# pauses and only with MERGER_PREFETCH_MIN_FREE_MB (4096) free, over the first MERGER_PREFETCH_ROWS (48) eligible
# queued rows (rows whose stage is still fresh count towards the 48 and are not fetched again), in chunks of
# MERGER_PREFETCH_CHUNK (16). Per chunk:
#   1. one filtered ls-refs (tools/verify_writer_head.py --group: the server filters; a plain ls-remote downloads every
#      pull ref, 51 s for 16 refs on 16 Dec): a ref that is gone or moved is dropped, never fails the chunk;
#   2. one fetch of main and the heads (depth 2) into a NEW bare stage repository that borrows the runner's base
#      objects for that fetch (GIT_ALTERNATE_OBJECT_DIRECTORIES, under a shared base.lock so the base gc cannot run
#      meanwhile; the stage records the base's HEAD as a ref and its shallow file), so GitHub sends only what the base
#      lacks and the stage plus the base hold complete commits.
# Any GitHub failure ends the pass; the rows of a failed chunk, and rows whose head moved or is not one added or
# changed regular .lean file, wait MERGER_PREFETCH_RETRY (600) s. A stage is written once and never changed after its
# rows are published in $ROOT/heads/index.tsv ("pr head stage epoch"), so readers need no lock; a stage with no
# usable head is removed at once, others after MERGER_PREFETCH_KEEP (2700) s (switch on or off).
#
# A review whose pull request and exact head have a stage younger than MERGER_PREFETCH_AGE (300) s describes the head
# from the stage (batch_heads.py files, as head_files does) and then copies into its slot, from the stage and the
# runner's base (shared base.lock, as local_lint_main), every object of the head and of the stage's main commit that
# the slot lacks, marks both commits shallow and points refs/oma/review/{head,main} at them: exactly what head_files'
# own depth-limited fetch leaves (complete depth-1 commits; slot_clean restores refs, shallow file and objects after).
# An object found in neither (the base gc pruned it): today's path. git_merge.sh then finds the head locally and lint
# can reuse that main.
#
# Trusted switch on main: .github/merger-wave-prefetch = "use" (anything else, or no file: off, at once, no restart).

# 16 Dec: a read GitHub refused with gitmon fail-fast is noted for the dispatcher at once (tools/merger_backoff.sh
# github_failfast_update pauses new admissions). The read's stderr goes to its own file, not the worker log, so the
# end-of-worker log scan does not note it again.
note_failfast() {  # $1 the read's stderr file
  [[ -n ${OMA_FAILFAST_FILE:-} && -s $1 ]] && grep -qE 'gitmon refuses to schedule us|fail-fast:network' "$1" 2>/dev/null || return 0
  date -u +%s >> "$OMA_FAILFAST_FILE" 2>/dev/null || :
}

prefetch_on() {
  local mode=""
  read -r mode 2>/dev/null < "${1:-$ROOT}/base/.github/merger-wave-prefetch" || return 1
  [[ $mode == use && ${MERGER_PREFETCH:-1} == 1 ]]
}

PREFETCH_PID=${PREFETCH_PID:-}
PREFETCH_NEXT=${PREFETCH_NEXT:-0}
prefetch_maybe_start() {  # $1 now; the dispatcher calls it every pass
  local now=$1
  if [[ -n $PREFETCH_PID ]] && kill -0 "$PREFETCH_PID" 2>/dev/null; then return 0; fi
  [[ -z $PREFETCH_PID ]] || wait "$PREFETCH_PID" 2>/dev/null || :
  PREFETCH_PID=""
  (( now >= PREFETCH_NEXT )) || return 0
  if ! prefetch_on; then
    # off: still delete old stages, every 10 minutes
    [[ -d $ROOT/heads ]] || return 0
    PREFETCH_NEXT=$(( now + 600 ))
    ( prefetch_clean "$now" ) &
    PREFETCH_PID=$!
    return 0
  fi
  PREFETCH_NEXT=$(( now + ${MERGER_PREFETCH_EVERY:-60} ))
  # no new GitHub reads while the back-off holds admissions (tools/merger_backoff.sh)
  (( now >= ${GH_BACKOFF_UNTIL:-0} && now >= ${GH_FF_UNTIL:-0} )) || return 0
  ( prefetch_pass "$now" >> "$ROOT/merger_out.txt" 2>&1 ) &
  PREFETCH_PID=$!
}

prefetch_stop() {  # restart and job end: a pass (and its git and python children) must not outlive its dispatcher
  [[ -n $PREFETCH_PID ]] || return 0
  if declare -F restart_kill >/dev/null; then restart_kill --term-roots "$PREFETCH_PID"
  else pkill -TERM -P "$PREFETCH_PID" 2>/dev/null; kill -TERM "$PREFETCH_PID" 2>/dev/null; fi
  wait "$PREFETCH_PID" 2>/dev/null; PREFETCH_PID=""
}

prefetch_clean() {  # $1 now
  local now=$1 keep=${MERGER_PREFETCH_KEEP:-2700} d
  [[ -d $ROOT/heads ]] || return 0
  for d in "$ROOT"/heads/s.*; do
    [[ -d $d && ${d##*/s.} =~ ^([1-9][0-9]{9})\.[0-9]+\.[0-9]+$ ]] || continue
    (( now - BASH_REMATCH[1] > keep )) && rm -rf -- "$d"
  done
  if [[ -s $ROOT/heads/index.tsv ]]; then
    awk -v t=$(( now - keep )) '$4 >= t' "$ROOT/heads/index.tsv" > "$ROOT/heads/index.tmp" &&
      mv -f "$ROOT/heads/index.tmp" "$ROOT/heads/index.tsv"
  fi
  if [[ -s $ROOT/heads/failed.tsv ]]; then
    awk -v t=$(( now - ${MERGER_PREFETCH_RETRY:-600} )) '$3 >= t' "$ROOT/heads/failed.tsv" > "$ROOT/heads/failed.tmp" &&
      mv -f "$ROOT/heads/failed.tmp" "$ROOT/heads/failed.tsv"
  fi
  return 0
}

# "pr head" rows to prefetch: the first $1 ordinary queued rows whose title ends "#<pr>" and that are not given yet;
# a row whose stage will still be fresh at the next pass counts towards $1 but is not printed; rows that failed
# recently are skipped
prefetch_wanted() {  # $1 how many, $2 now
  local id sha att url upd conc title mode pr at stage
  local -A fresh=() failed=() seen=()
  if [[ -s $ROOT/heads/index.tsv ]]; then
    while read -r pr sha stage at; do
      [[ $at =~ ^[0-9]+$ ]] && (( $2 - at < ${MERGER_PREFETCH_AGE:-300} - ${MERGER_PREFETCH_EVERY:-60} )) && fresh[$pr.$sha]=1
    done < "$ROOT/heads/index.tsv"
  fi
  if [[ -s $ROOT/heads/failed.tsv ]]; then
    while read -r pr sha at; do failed[$pr.$sha]=1; done < "$ROOT/heads/failed.tsv"
  fi
  local n=0
  while IFS=$'\t' read -r id sha att url upd conc title mode; do
    [[ $sha =~ ^[0-9a-f]{40}$ && $title =~ \#([1-9][0-9]*)$ ]] || continue
    pr=${BASH_REMATCH[1]}
    [[ -z ${seen[$pr.$sha]:-} && -z ${failed[$pr.$sha]:-} && ! -e $ROOT/done/pr.$pr.$sha ]] || continue
    seen[$pr.$sha]=1
    [[ -n ${fresh[$pr.$sha]:-} ]] || printf '%s %s\n' "$pr" "$sha"
    (( ++n < $1 )) || break
  done < <(head -n 400 "$ROOT/queue.tsv" 2>/dev/null)
}

# exact refs, filtered by the server: "<sha>\t<ref>" lines (tests replace it)
prefetch_ls_refs() {
  ( cd "$ROOT" && timeout -k 2 20 python3 -I base/tools/verify_writer_head.py --group refs/heads/main "$@" )
}

prefetch_chunk() {  # $1 chunk number; stdin "pr head" rows. Prints one log line; 1 when GitHub failed.
  local k=$1 cfg stage t0 pr head oid st path mode1 mode2 n=0 m=0 b=0 rc=0 pair row base_head bobj
  local -a pairs=() refs=() wants=() keep=() rows=() skip=()
  while read -r pr head; do pairs+=("$pr $head"); refs+=("refs/pull/$pr/head"); done
  (( ${#pairs[@]} )) || return 0
  n=${#pairs[@]}
  cfg=$(git -C "$ROOT/base" rev-parse --path-format=absolute --git-path config) &&
    bobj=$(git -C "$ROOT/base" rev-parse --path-format=absolute --git-path objects) || return 1
  t0=$(date +%s)
  # verify_writer_head.py prints nothing on a failure (no refusal text to note): the chunk's rows wait instead
  prefetch_ls_refs "${refs[@]}" > "$ROOT/heads/ls.$k" 2> "$ROOT/heads/ls.$k.err" 9>&- || rc=$?
  if (( rc )); then
    OMA_FAILFAST_FILE="$ROOT/gh-failfast.tsv" note_failfast "$ROOT/heads/ls.$k.err"
    echo "$(date -u +%H:%M:%S) prefetch: chunk $k: ref read of $n heads failed (exit $rc, $(( $(date +%s) - t0 )) s)"
    prefetch_wait_rows "${pairs[@]}"
    rm -f "$ROOT/heads/ls.$k" "$ROOT/heads/ls.$k.err"; return 1
  fi
  for pair in "${pairs[@]}"; do
    pr=${pair%% *}; head=${pair#* }
    if grep -Fqx -- "$head"$'\t'"refs/pull/$pr/head" "$ROOT/heads/ls.$k"; then
      keep+=("$pair"); wants+=("+refs/pull/$pr/head:refs/h/$pr")
    else
      skip+=("$pair")   # gone or moved: this queued head is not the live one
    fi
  done
  rm -f "$ROOT/heads/ls.$k" "$ROOT/heads/ls.$k.err"
  m=${#keep[@]}
  (( m )) || { prefetch_wait_rows "${skip[@]}"; echo "$(date -u +%H:%M:%S) prefetch: chunk $k: 0 of $n heads still advertised"; return 0; }
  stage="$ROOT/heads/s.$t0.$k.$BASHPID"   # a new name per pass: published stages are never rewritten
  rm -rf -- "$stage"
  git init -q --bare "$stage" &&
    git --git-dir="$stage" config include.path "$cfg" &&
    git --git-dir="$stage" config gc.auto 0 && git --git-dir="$stage" config maintenance.auto false || { rm -rf -- "$stage"; return 1; }
  rc=0
  (
    exec 7>> "$ROOT/base.lock" && flock -s -w 5 7 || exit 99   # no base gc (--prune=now) while the stage borrows it
    base_head=$(git -C "$ROOT/base" rev-parse --verify HEAD) || exit 99
    sh=$(git -C "$ROOT/base" rev-parse --path-format=absolute --git-path shallow) || exit 99
    if [[ -s $sh ]]; then cp -- "$sh" "$stage/shallow" || exit 99; fi
    export GIT_ALTERNATE_OBJECT_DIRECTORIES=$bobj
    git --git-dir="$stage" update-ref refs/base "$base_head" || exit 99
    timeout -k 5 "${MERGER_PREFETCH_FETCH_TIMEOUT:-120}" git --git-dir="$stage" fetch -q --no-tags --no-write-fetch-head \
      --no-recurse-submodules --depth 2 origin "+refs/heads/main:refs/m" "${wants[@]}" 2> "$stage/fetch.err"
  ) 9>&- || rc=$?
  if (( rc == 99 )); then
    echo "$(date -u +%H:%M:%S) prefetch: chunk $k: runner base busy or unreadable, skipped"; rm -rf -- "$stage"; return 0
  elif (( rc )); then
    prefetch_fetch_failed "fetch of $m heads"; return 1
  fi
  # one added or changed regular .lean file over a single parent, else today's path for that head
  local -a ready=()
  for pair in "${keep[@]}"; do
    pr=${pair%% *}; head=${pair#* }
    if [[ $(prefetch_git "$stage" rev-parse --verify -q "refs/h/$pr") == "$head" &&
          $(prefetch_git "$stage" rev-list --parents -n 1 "$head" 2>/dev/null | wc -w) == 2 ]] &&
       mapfile -t rows < <(prefetch_git "$stage" diff-tree -r --no-renames "$head^" "$head" 2>/dev/null) &&
       (( ${#rows[@]} == 1 )); then
      row=${rows[0]#:}
      read -r mode1 mode2 _ oid st <<< "${row%%$'\t'*}"; path=${row#*$'\t'}
      if [[ ( $st == A || $st == M ) && $mode2 == 100644 && $oid =~ ^[0-9a-f]{40}$ &&
            $path =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+\.lean$ ]]; then
        ready+=("$pair"); continue
      fi
    fi
    skip+=("$pair")
  done
  prefetch_wait_rows "${skip[@]}"
  local now; now=$(date +%s)
  for pair in "${ready[@]}"; do
    printf '%s %s %s\n' "$pair" "$stage" "$now" >> "$ROOT/heads/index.tsv"; b=$(( b + 1 ))
  done
  (( b )) || rm -rf -- "$stage"
  echo "$(date -u +%H:%M:%S) prefetch: chunk $k: $n asked, $m advertised, $b ready in $(( now - t0 )) s"
}

prefetch_git() {  # $1 stage, then git args: the stage read with the runner's base objects borrowed
  local stage=$1; shift
  GIT_ALTERNATE_OBJECT_DIRECTORIES=$(git -C "${ROOT:-$GITHUB_WORKSPACE}/base" rev-parse --path-format=absolute --git-path objects) \
    git --no-lazy-fetch --git-dir="$stage" "$@"
}

prefetch_wait_rows() {  # "pr head" rows that wait MERGER_PREFETCH_RETRY before another try
  (( $# )) || return 0
  local p now; now=$(date +%s)
  for p in "$@"; do printf '%s %s\n' "$p" "$now"; done >> "$ROOT/heads/failed.tsv"
}

prefetch_fetch_failed() {  # $1 what; uses prefetch_chunk's k, rc, t0, stage, keep: its rows wait MERGER_PREFETCH_RETRY
  OMA_FAILFAST_FILE="$ROOT/gh-failfast.tsv" note_failfast "$stage/fetch.err"
  echo "$(date -u +%H:%M:%S) prefetch: chunk $k: $1 failed (exit $rc, $(( $(date +%s) - t0 )) s): $(tail -c 200 "$stage/fetch.err" 2>/dev/null | tr '\n' ' ')"
  prefetch_wait_rows "${keep[@]}"
  rm -rf -- "$stage"
}

prefetch_pass() {  # $1 now
  local now=$1 k=0 chunk=${MERGER_PREFETCH_CHUNK:-16} free i
  mkdir -p "$ROOT/heads" || return 1
  exec 9> "$ROOT/heads/.lock" && flock -n 9 || return 0   # one pass at a time, across dispatcher reloads
  prefetch_clean "$now"
  prefetch_on || return 0
  free=$(df -Pm "$ROOT" | awk 'NR == 2 {print $4}')
  [[ $free =~ ^[0-9]+$ ]] && (( free >= ${MERGER_PREFETCH_MIN_FREE_MB:-4096} )) ||
    { echo "$(date -u +%H:%M:%S) prefetch: skipped, ${free:-?} MB free"; return 0; }
  local -a rows=()
  mapfile -t rows < <(prefetch_wanted "${MERGER_PREFETCH_ROWS:-48}" "$now")
  for (( i = 0; i < ${#rows[@]}; i += chunk )); do
    k=$(( k + 1 ))
    printf '%s\n' "${rows[@]:i:chunk}" | prefetch_chunk "$k" || break   # GitHub failed: no more reads this pass
    prefetch_on || break
  done
}

# Review side (verdict_one.sh head_files). Returns 0 with files.json and mergebase.txt written and the head and the
# stage's main complete in the slot (refs/oma/review/head and main, as head_files' fetch leaves them); 1 for today's
# path. Needs PR, HEAD_SHA and main_graph from verdict_one.sh.
prefetched_head() {
  local root=${GITHUB_WORKSPACE:-} pr stage at row main bobj gd
  [[ $root == /* ]] && prefetch_on "$root" && [[ -s $root/heads/index.tsv ]] || return 1
  row=$(awk -v p="$PR" -v h="$HEAD_SHA" '$1 == p && $2 == h { r = $0 } END { if (r) print r }' "$root/heads/index.tsv") || return 1
  read -r pr _ stage at <<< "$row"
  [[ $pr == "$PR" && $stage == "$root"/heads/s.* && -d $stage && $at =~ ^[1-9][0-9]{9}$ ]] || return 1
  (( $(date +%s) - at <= ${MERGER_PREFETCH_AGE:-300} )) || return 1
  main=$(git --no-lazy-fetch --git-dir="$stage" rev-parse --verify -q refs/m) &&
    [[ $(git --no-lazy-fetch --git-dir="$stage" rev-parse --verify -q "refs/h/$PR") == "$HEAD_SHA" ]] || return 1
  main_graph "$main" || return 1
  bobj=$(git -C "$root/base" rev-parse --path-format=absolute --git-path objects) &&
    gd=$(git -C base rev-parse --absolute-git-dir) || return 1
  (
    exec 7>> "$root/base.lock" && flock -s -n 7 || exit 1   # the base gc cannot run while its objects are read
    export GIT_ALTERNATE_OBJECT_DIRECTORIES=$bobj
    GIT_NO_LAZY_FETCH=1 python3 -I base/tools/batch_heads.py files "$stage" "$HEAD_GRAPH" "$main" "$PR" "$HEAD_SHA" \
      > head-files.json || exit 1
    # every object of the two commits (commit, trees, blobs) that the slot lacks, from the stage or the base
    { printf '%s\n%s\n' "$HEAD_SHA" "$main"
      git --no-lazy-fetch --git-dir="$stage" ls-tree -r -t "$HEAD_SHA" | awk '$2 != "commit" { print $3 }'
      git --no-lazy-fetch --git-dir="$stage" ls-tree -r -t "$main" | awk '$2 != "commit" { print $3 }'
      git --no-lazy-fetch --git-dir="$stage" rev-parse "$HEAD_SHA^{tree}" "$main^{tree}"
    } | sort -u > prefetch.all || exit 1
    env -u GIT_ALTERNATE_OBJECT_DIRECTORIES git --no-lazy-fetch -C base cat-file --batch-check='%(objectname) %(objecttype)' \
      < prefetch.all | awk '$2 == "missing" { print $1 }' > prefetch.need || exit 1
    git --no-lazy-fetch --git-dir="$stage" pack-objects -q --stdout < prefetch.need > prefetch.pack || exit 1
  ) || { rm -f head-files.json prefetch.all prefetch.need prefetch.pack; return 1; }
  git -C base unpack-objects -q < prefetch.pack &&
    { grep -qx "$HEAD_SHA" "$gd/shallow" 2>/dev/null || echo "$HEAD_SHA" >> "$gd/shallow"; } &&
    { grep -qx "$main" "$gd/shallow" 2>/dev/null || echo "$main" >> "$gd/shallow"; } &&
    git -C base update-ref refs/oma/review/head "$HEAD_SHA" && git -C base update-ref refs/oma/review/main "$main" &&
    git --no-lazy-fetch -C base cat-file -e "$HEAD_SHA^{tree}" || { rm -f head-files.json prefetch.*; return 1; }
  rm -f prefetch.all prefetch.need prefetch.pack
  mv head-files.json files.json && echo "$main" > mergebase.txt
}
