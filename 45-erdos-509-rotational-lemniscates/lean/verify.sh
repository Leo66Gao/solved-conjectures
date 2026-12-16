#!/usr/bin/env bash
# Run from any directory. The standard path uses the pinned Lake project beside
# this script. MATHLIB_ROOT may specify a pre-populated copy of that project.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "${MATHLIB_ROOT:-$src}"
if [ "${SKIP_CACHE:-0}" != 1 ]; then
  lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' "$src"/*.lean | sort -u)
fi
# Exclude any project artifacts: only the pinned dependency libraries, the
# toolchain and a brand new temporary directory enter the search path.
unset LEAN_PATH
lean --version
python3 "$src/verify.py"
