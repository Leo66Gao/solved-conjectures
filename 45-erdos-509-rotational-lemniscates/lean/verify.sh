#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "${MATHLIB_ROOT:-$src}"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' "$src"/*.lean | sort -u)
fi
pin=0df444a360eaa60ab8c11dca51a86af692955474
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$pin" || { echo "Mathlib revision mismatch"; exit 1; }
lean --version
echo "Mathlib $pin"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for mod in Analysis Star Cover Comparison Lemniscate ExactCapacity Enclosure Transfer Slit Transplant Vertical Stretch Rearrangement Remainder Energy Construction Reduction Audit; do
  echo "Checking $mod"
  lean -DwarningAsError=true -R "$src" -o "$tmp/$mod.olean" "$src/$mod.lean" | tee "$tmp/$mod.txt"
  if grep -q 'sorryAx' "$tmp/$mod.txt"; then exit 1; fi
done
