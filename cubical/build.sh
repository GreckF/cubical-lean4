#!/usr/bin/env bash
# Builds the cubical library with the stage1 `lean` (override with `LEAN=...`).
# Output (`.olean`s) goes to `cubical/build/lib`; put it on `LEAN_PATH` to use the library.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
LEAN=${LEAN:-$ROOT/build/release/stage1/bin/lean}
OUT=$ROOT/cubical/build/lib
cd "$ROOT/cubical"
# Modules in dependency order.
MODULES="Cubical/Prelude Cubical/Glue Cubical"
for m in $MODULES; do
  mkdir -p "$(dirname "$OUT/$m")"
  echo "building $m"
  LEAN_PATH=$OUT "$LEAN" -R . -o "$OUT/$m.olean" "$m.lean"
done
