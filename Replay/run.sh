#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
inputs="$PWD/Replay"
pin=8822f7ddef30fadbd92e1c6ab4ed897af356af5e
mkdir -p .lake/replay
cd .lake/replay
if [[ ! -d upstream/.git ]]; then
  git init -q upstream
fi
if ! git -C upstream cat-file -e "$pin^{commit}" 2>/dev/null; then
  git -C upstream fetch --depth=1 https://github.com/plby/lean-proofs.git "$pin"
fi
git -C upstream checkout -q --detach "$pin"
test -z "$(git -C upstream status --porcelain)"
src="$PWD/upstream/src/latest"
test "$(cat "$src/lean-toolchain")" = leanprover/lean4:v4.33.0
cp "$src/lean-toolchain" "$inputs/lakefile.lean" "$inputs/lake-manifest.json" .
for lib in ErdosProblems Util; do
  cp -R "$src/$lib" .
done
mkdir -p Replay
cp -R "$inputs"/P* Replay/
lake exe cache get
# Apply only the upstream compatibility patches for the two used packages.
for patch in formalpantheon-v4.33.0 formalpantheon-v4.33.0-s2 boundedgaps-linter-v4.33.0 leancert-linter-v4.33.0; do
  pkg=BoundedGaps
  if [[ $patch == leancert-* ]]; then pkg=leancert; fi
  if ! git -C ".lake/packages/$pkg" apply --reverse --check "$src/patches/$patch.patch" 2>/dev/null; then
    git -C ".lake/packages/$pkg" apply "$src/patches/$patch.patch"
  fi
done
cmp lake-manifest.json "$inputs/lake-manifest.json"
failed=0
for target in P782.Audit782 P704.Audit P126.Complete P205.Complete; do
  echo "::group::$target"
  if lake build "+Replay.$target" && lake env lean "Replay/${target/./\/}.lean"; then
    result=passed
  else
    result=failed
    failed=1
  fi
  echo "::endgroup::"
  echo "* $target: $result" | tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}"
done
exit "$failed"
