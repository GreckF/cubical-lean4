#!/usr/bin/env bash
# Runs the cubical test suites with the stage1 `lean` (override with `LEAN=...`).
#   tests/cubical/run.sh            all suites
#   tests/cubical/run.sh kernel     only the kernel suite (tests/cubical/kernel)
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
  if ! (cd "$dir" && LEAN_PATH=$OUT "$LEAN" -R . -o "$OUT/Harness.olean" Harness.lean); then
    echo "FAIL kernel/Harness.lean does not compile"; failed=1; return
  fi
  for t in "$dir"/*.lean; do
    local name; name=$(basename "$t")
    [ "$name" = Harness.lean ] && continue
    local log=$OUT/${name%.lean}.log
    (cd "$dir" && LEAN_PATH=$OUT "$LEAN" "$name") >"$log" 2>&1
    local rc=$?
    if [ $rc -ne 0 ] || grep -q '^FAIL\|error:' "$log" || ! grep -q '^ALL PASSED' "$log"; then
      echo "FAIL kernel/$name"; grep -v '^PASS' "$log" | sed 's/^/    /'; failed=1
    else
      echo "ok   kernel/$name ($(grep -c '^PASS' "$log") checks)"
    fi
  done
}

suites=${1:-all}
case $suites in
  all|kernel) run_kernel ;;
esac

exit $failed
