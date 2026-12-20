#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lock=$(git hash-object lake-manifest.json)
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx|unsafe' JSP.lean JSP/*/*.lean Verification/*.lean; then
  echo 'Forbidden proof construct' >&2
  exit 1
fi
# Download only the Mathlib modules used by these proofs.
if [[ ${SKIP_CACHE:-0} != 1 ]]; then
  lake exe cache get $(awk '$1=="public" && $2=="import" && $3~/^Mathlib/ {print $3}
      $1=="import" && $2~/^Mathlib/ {print $2}' JSP/*/*.lean | sort -u)
fi
lake build
for audit in Verification/P*.lean; do
  lake env lean "$audit"
done
test "$lock" = "$(git hash-object lake-manifest.json)"
