#!/usr/bin/env bash
# Builds the cubical library with the stage1 `lean` (override with `LEAN=...`).
# Output (`.olean`s) goes to `cubical/build/lib`; put it on `LEAN_PATH` to use the library.
# Modules are discovered under `Cubical/` and built in import order; up-to-date modules are skipped.
# `build.sh Cubical/Foo/Bar` builds only that module and its dependencies.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
LEAN=${LEAN:-$ROOT/build/release/stage1/bin/lean}
OUT=${CUBICAL_OUT:-$ROOT/cubical/build/lib}
cd "$ROOT/cubical"
MODULES=$(python3 -I "$ROOT/cubical/scripts/order.py" "$LEAN" "$OUT" "$@")
for m in $MODULES; do
  mkdir -p "$(dirname "$OUT/$m")"
  echo "building $m"
  LEAN_PATH=$OUT "$LEAN" -R . -o "$OUT/$m.olean" "$m.lean"
done
