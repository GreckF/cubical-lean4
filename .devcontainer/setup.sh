#!/usr/bin/env bash
# Sets up a Codespace / dev container for the cubical Lean: downloads the prebuilt `lean`
# (no multi-hour build), registers it with elan as toolchain `cubical`, and builds the
# cubical library. Rerunning it is harmless.
set -euo pipefail

TAG=${CUBICAL_TOOLCHAIN_TAG:-cubical-toolchain-v1}
ASSET=cubical-lean-linux-x86_64.tar.gz
URL=${CUBICAL_TOOLCHAIN_URL:-https://github.com/GreckF/lean4/releases/download/$TAG/$ASSET}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
DEST=${CUBICAL_TOOLCHAIN_DIR:-$HOME/.cubical-lean}

if command -v apt-get >/dev/null && ! ldconfig -p | grep -q 'libgmp.so.10\b' ; then
  sudo apt-get update -qq && sudo apt-get install -y -qq libgmp10 libuv1 python3
fi

echo "==> downloading the cubical lean toolchain ($TAG)"
tmp=$(mktemp -d)
if [ -n "${CUBICAL_TOOLCHAIN_TARBALL:-}" ]; then
  cp "$CUBICAL_TOOLCHAIN_TARBALL" "$tmp/$ASSET"
else
  curl -fsSL "$URL" -o "$tmp/$ASSET"
fi
mkdir -p "$DEST"
tar xzf "$tmp/$ASSET" -C "$tmp"
cp -a "$tmp/cubical-lean/." "$DEST/"
rm -r "$tmp"
"$DEST/bin/lean" --version

# The repository's own `lean-toolchain` points at `build/release/stage1` (the local build
# directory); make that path resolve to the downloaded toolchain too.
if [ ! -e "$ROOT/build/release/stage1" ]; then
  mkdir -p "$ROOT/build/release"
  ln -s "$DEST" "$ROOT/build/release/stage1"
fi

if ! command -v elan >/dev/null && [ ! -x "$HOME/.elan/bin/elan" ]; then
  echo "==> installing elan"
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none --no-modify-path
fi
ELAN=$(command -v elan || echo "$HOME/.elan/bin/elan")
"$ELAN" toolchain link cubical "$DEST"
"$ELAN" default cubical

echo "==> building the cubical library"
LEAN="$DEST/bin/lean" "$ROOT/cubical/build.sh"

echo "==> checking playground/Hello.lean"
LEAN_PATH="$ROOT/cubical/build/lib" "$DEST/bin/lean" "$ROOT/playground/Hello.lean"
echo "==> ready: open playground/Hello.lean"
