#!/usr/bin/env bash
# Intake batch (tools/merger_intake.sh, PB2): a review that checked its file as GitHub's blob at the head
# (OMA_INTAKE_BLOB, written into the slot) asks GitHub nothing about the head in tools/git_merge.sh under the paced
# writer (OMA_WRITER_SPACING=1): the group leader confirms every head live before the push and fetches the heads it
# lacks in one fetch. A head that moved after the intake read is never merged. Without the paced writer the review
# checks its head as today.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset OMA_MERGE_ALONE OMA_WRITER_SPACING GITHUB_WORKSPACE || :
fail() { echo "FAIL: $*" >&2; cat "$fixture/gm.log" >&2 2>/dev/null || :; exit 1; }

# every transport operation logged
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do case \$a in fetch|ls-remote|push) printf '%s\n' "\$*" >> "$fixture/transport"; break ;; esac; done
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"

git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
cp "$here/tools/merger_spacing.sh" "$fixture/seed/tools/"
printf '180\n' > "$fixture/seed/.github/merger-push-gap"
echo base > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
git -C "$fixture/seed" checkout -q -b pr11 main
echo "theorem t11 : True := trivial" > "$fixture/seed/proofs/p11.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm p11
git -C "$fixture/seed" checkout -q -b pr11b pr11
echo "theorem t11 : 1 = 1 := rfl" > "$fixture/seed/proofs/p11.lean"
git -C "$fixture/seed" commit -qam "p11 again"
git -C "$fixture/seed" checkout -q main
head=$(git -C "$fixture/seed" rev-parse pr11)
moved=$(git -C "$fixture/seed" rev-parse pr11b)

run() {  # $1 spacing (1 or empty), $2 the pull request's head on GitHub now. Prints git_merge.sh's exit code.
  rm -rf "$Q" "$fixture/work_1" "$fixture/transport"
  git --git-dir="$fixture/origin.git" update-ref -d refs/heads/main
  git -C "$fixture/seed" push -q -f "file://$fixture/origin.git" main "$2:refs/pull/11/head"
  mkdir -p "$fixture/work_1"
  git clone -q "file://$fixture/origin.git" "$fixture/work_1/base"
  : > "$fixture/work_1/merger_out.txt"; : > "$fixture/transport"
  # the review wrote the checked blob into its slot; the head commit is not here
  blob=$(git -C "$fixture/seed" show pr11:proofs/p11.lean | git -C "$fixture/work_1/base" hash-object -w --stdin)
  ! git -C "$fixture/work_1/base" cat-file -e "$head^{commit}" 2>/dev/null || fail "head already local"
  now=$(date +%s)
  echo "$((now - 400))" > "$fixture/clock"; echo "$((now - 400)) $((now - 390))" > "$fixture/clock.ordinary"
  local rc=0
  ( cd "$fixture/work_1" && env PATH="$fixture/bin:$PATH" GITHUB_WORKSPACE="$fixture/work_1" ${1:+OMA_WRITER_SPACING=1} \
      MERGER_EARLY_MIN_GROUP=1 OMA_WRITER_CLOCK="$fixture/clock" OMA_INTAKE_BLOB="$blob" REPO=o/r PR=11 HEAD_SHA=$head \
      FPATH=proofs/p11.lean MODE=new TITLE=p11 timeout 120 bash "$here/tools/git_merge.sh" > "$fixture/out" 2> "$fixture/gm.log" ) || rc=$?
  echo "$rc"
}

# 1. Paced writer, head unchanged: merged, and the review itself read nothing about its head.
rc=$(run 1 "$head")
[[ $rc == 0 ]] || fail "not merged (exit $rc)"
[[ $(git --git-dir="$fixture/origin.git" show main:proofs/p11.lean) == "theorem t11 : True := trivial" ]] || fail "wrong file merged"
[[ $(git --git-dir="$fixture/origin.git" rev-parse main^2) == "$head" ]] || fail "head is not the second parent"
! grep -q "ls-remote origin refs/pull/11/head" "$fixture/transport" || fail "the review read its head"
grep -q "ls-remote --refs origin refs/heads/main refs/pull/11/head" "$fixture/transport" || fail "the leader did not confirm the head"

# 2. The head moved after the intake read: the leader's live read refuses it; nothing lands.
rc=$(run 1 "$moved")
[[ $rc != 0 ]] || fail "a moved head merged"
! git --git-dir="$fixture/origin.git" cat-file -e main:proofs/p11.lean 2>/dev/null || fail "a moved head's file landed"

# 3. Without the paced writer: today's head check by the review.
rc=$(run "" "$head")
[[ $rc == 0 ]] || fail "not merged without the paced writer (exit $rc)"
grep -q "ls-remote origin refs/pull/11/head" "$fixture/transport" || fail "the review did not check its head"
rc=$(run "" "$moved")
[[ $rc != 0 ]] && grep -q "head moved" "$fixture/gm.log" || fail "a moved head was not refused by the review"

echo "test_git_merge_intake: ok"
