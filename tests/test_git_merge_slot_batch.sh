#!/usr/bin/env bash
# fetch_slot_batch (17 Dec): heads copied from the workers' slot repositories with a limit of OMA_SLOT_BATCH_TIMEOUT
# under the leader's lock (default 60 s, clamped 5-180; the off-lock prefetch keeps 15 s) and, with
# OMA_SLOT_BATCH_FASTPACK (default 1), a sender that packs without a delta search for every batch size.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
eval "$(sed -n '/^slot_batch_limit() {/,/^}/p;/^fetch_slot_batch() (/,/^)/p' "$ROOT/tools/git_merge.sh")"
declare -F slot_batch_limit >/dev/null && declare -F fetch_slot_batch >/dev/null
# the limit
[[ $(unset OMA_SLOT_BATCH_TIMEOUT; slot_batch_limit) == 60 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=15 slot_batch_limit) == 15 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=2 slot_batch_limit) == 5 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=999 slot_batch_limit) == 180 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT=abc slot_batch_limit) == 60 ]]
[[ $(OMA_SLOT_BATCH_TIMEOUT='1;x' slot_batch_limit) == 60 ]]
# call sites: the leader uses slot_batch_limit, the off-lock prefetch 15 s
grep -q 'SLOT_BATCH_LIMIT=$(slot_batch_limit) fetch_slot_batch "${ready\[@\]}"' "$ROOT/tools/git_merge.sh"
grep -q 'SLOT_BATCH_LIMIT=15 fetch_slot_batch "${pins\[@\]}"' "$ROOT/tools/git_merge.sh"
grep -q 'timeout -k 2 "$limit" $G' "$ROOT/tools/git_merge.sh"
# real repositories: an upstream, a leader with main, three worker slots each holding one PR head
cd "$W"
git init -q -b main up && ( cd up && mkdir proofs && echo a > proofs/a.lean && git add -A && git commit -qm main )
git clone -q --bare up leader.git
for n in 1 2 3; do
  git clone -q up "slot$n"
  ( cd "slot$n" && echo "p$n" > "proofs/p$n.lean" && git add -A && git commit -qm "pr $n" )
done
MYREPO=$W/leader.git; G="git --git-dir=$MYREPO"
records=()
for n in 1 2 3; do records+=("$n"$'\t'"$(git -C "slot$n" rev-parse HEAD)"$'\t'"$W/slot$n/.git"); done
# the sender's config is inspected through a wrapper that records it
real_git=$(command -v git)
mkdir bin && cat > bin/git <<EOS
#!/usr/bin/env bash
for a in "\$@"; do
  if [[ \$a == file://* ]]; then cp "\${a#file://}/config" "$W/stage-config"; fi
done
exec "$real_git" "\$@"
EOS
chmod +x bin/git
PATH="$W/bin:$PATH" SLOT_BATCH_LIMIT=60 fetch_slot_batch "${records[@]}"
for r in "${records[@]}"; do IFS=$'\t' read -r _ h _ <<< "$r"; [[ $($G cat-file -t "$h") == commit ]]; done
grep -q 'window = 0' stage-config && grep -q 'compression = 1' stage-config
# FASTPACK=0 and 3 heads: the old sender (no pack section)
git clone -q --bare up leader2.git; MYREPO=$W/leader2.git; G="git --git-dir=$MYREPO"; rm -f stage-config
PATH="$W/bin:$PATH" OMA_SLOT_BATCH_FASTPACK=0 SLOT_BATCH_LIMIT=60 fetch_slot_batch "${records[@]}"
! grep -q '\[pack\]' stage-config
# an explicit pack policy in the leader wins
git clone -q --bare up leader3.git; MYREPO=$W/leader3.git; G="git --git-dir=$MYREPO"; rm -f stage-config
$G config pack.window 7
PATH="$W/bin:$PATH" SLOT_BATCH_LIMIT=60 fetch_slot_batch "${records[@]}"
! grep -q 'window = 0' stage-config
# a head no slot holds fails the batch (the caller falls back)
MYREPO=$W/leader.git; G="git --git-dir=$MYREPO"
bad=("9"$'\t'"0123456789012345678901234567890123456789"$'\t'"$W/slot1/.git")
! SLOT_BATCH_LIMIT=60 fetch_slot_batch "${bad[@]}" 2>/dev/null
echo "test_git_merge_slot_batch: ok"
