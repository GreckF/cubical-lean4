#!/usr/bin/env bash
# Runs the cubical test suites with the stage1 `lean` (override with `LEAN=...`).
#   tests/cubical/run.sh            all suites
#   tests/cubical/run.sh kernel     only the kernel suite (tests/cubical/kernel)
#   tests/cubical/run.sh elab       only the elaborator and library suites (tests/cubical/{elab,lib})
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
LEAN=${LEAN:-$ROOT/build/release/stage1/bin/lean}
OUT=$(mktemp -d "${TMPDIR:-/tmp}/cubical-tests.XXXXXX")
trap 'rm -rf "$OUT"' EXIT
failed=0

# Kernel tests: ordinary Lean files that build cubical kernel environments through
# `Lean.Kernel.Environment.initCubical` (see tests/cubical/kernel/Harness.lean).
run_kernel() {
  local dir=$ROOT/tests/cubical/kernel
  local bin; bin=$(dirname "$LEAN")
  local lp=$OUT:$bin/../lib/lean
  # The tests call the kernel through `@[extern]` declarations, so they are compiled to native code.
  if ! (cd "$dir" && LEAN_PATH=$lp "$LEAN" -R . -o "$OUT/Harness.olean" -c "$OUT/Harness.c" Harness.lean); then
    echo "FAIL kernel/Harness.lean does not compile"; failed=1; return
  fi
  for t in "$dir"/*.lean; do
    local name; name=$(basename "$t")
    [ "$name" = Harness.lean ] && continue
    local base=${name%.lean}
    local log=$OUT/$base.log
    if ! (cd "$dir" && LEAN_PATH=$lp "$LEAN" -c "$OUT/$base.c" "$name" && \
          "$bin/leanc" -O1 -o "$OUT/$base" "$OUT/$base.c" "$OUT/Harness.c") >"$log" 2>&1; then
      echo "FAIL kernel/$name (compilation)"; sed 's/^/    /' "$log"; failed=1; continue
    fi
    "$OUT/$base" >"$log" 2>&1
    local rc=$?
    if [ $rc -ne 0 ] || grep -q '^FAIL' "$log" || ! grep -q '^ALL PASSED' "$log"; then
      echo "FAIL kernel/$name"; grep -v '^PASS' "$log" | sed 's/^/    /'; failed=1
    else
      echo "ok   kernel/$name ($(grep -c '^PASS' "$log") checks)"
    fi
  done
}

# Elaborator (tests/cubical/elab) and library (tests/cubical/lib) tests: cubical files (`prelude`,
# `import Cubical.Prelude`) run with the cubical library (built by cubical/build.sh) on LEAN_PATH. `foo.lean` passes if its output equals
# `foo.lean.expected.out` (if present), and otherwise if it reports no error.
run_elab() {
  local dir=$ROOT/tests/cubical/elab
  if ! LEAN=$LEAN "$ROOT/cubical/build.sh" >"$OUT/lib.log" 2>&1; then
    echo "FAIL cubical library does not build"; sed 's/^/    /' "$OUT/lib.log"; failed=1; return
  fi
  echo "ok   cubical library"
  for t in "$dir"/*.lean "$ROOT"/tests/cubical/lib/*.lean; do
    [ -f "$t" ] || continue
    local tdir; tdir=$(dirname "$t")
    local suite; suite=$(basename "$tdir")
    local name; name=$(basename "$t")
    local log=$OUT/$suite-${name%.lean}.log
    (cd "$tdir" && LEAN_PATH=$ROOT/cubical/build/lib "$LEAN" "$name") >"$log" 2>&1
    if [ -f "$t.expected.out" ]; then
      if diff -u "$t.expected.out" "$log" >"$OUT/diff" 2>&1; then
        echo "ok   $suite/$name"
      else
        echo "FAIL $suite/$name"; sed 's/^/    /' "$OUT/diff"; failed=1
      fi
    elif grep -q 'error' "$log"; then
      echo "FAIL $suite/$name"; sed 's/^/    /' "$log"; failed=1
    else
      echo "ok   $suite/$name"
    fi
  done
}

suites=${1:-all}
case $suites in
  all|kernel) run_kernel ;;
esac
case $suites in
  all|elab) run_elab ;;
esac

exit $failed
