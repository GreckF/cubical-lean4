#!/usr/bin/env bash
# Sets up a Codespace / dev container for the cubical Lean: downloads the prebuilt `lean`
# (no multi-hour build), registers it with elan as toolchain `cubical`, and builds the
# cubical library. Rerunning it is harmless.
set -euo pipefail

TAG=${CUBICAL_TOOLCHAIN_TAG:-cubical-v1}
ASSET=cubical-lean-linux-x86_64.tar.gz
URL=${CUBICAL_TOOLCHAIN_URL:-https://github.com/GreckF/cubical-lean4/releases/download/$TAG/lean-cubical-linux.tar.gz}
# Fallback: the toolchain (without the bundled library), split in two, on the `toolchain` branch.
RAW=https://raw.githubusercontent.com/GreckF/cubical-lean4/toolchain
SHA256=574718e299c528563ea805a056be657c49923b80e9321b17ac94f31c43478578
ROOT=$(cd "$(dirname "$0")/.." && pwd)
DEST=${CUBICAL_TOOLCHAIN_DIR:-$HOME/.cubical-lean}

# Runtime libraries of the prebuilt `lean`. Ubuntu 24.04 renamed some packages (`*t64`).
missing=()
ldconfig -p | grep -q 'libgmp\.so\.10 ' || missing+=(libgmp10)
ldconfig -p | grep -q 'libuv\.so\.1 ' || missing+=(libuv1t64:libuv1)
ldconfig -p | grep -q 'libcrypto\.so\.3 ' || missing+=(libssl3t64:libssl3)
command -v python3 >/dev/null || missing+=(python3)
if [ ${#missing[@]} -gt 0 ] && command -v apt-get >/dev/null; then
  echo "==> installing runtime libraries"
  sudo apt-get update -qq
  for alts in "${missing[@]}"; do
    for pkg in ${alts//:/ }; do
      sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "$pkg" >/dev/null 2>&1 && break
    done
  done
fi

echo "==> downloading the cubical lean toolchain ($TAG)"
tmp=$(mktemp -d)
if [ -n "${CUBICAL_TOOLCHAIN_TARBALL:-}" ]; then
  cp "$CUBICAL_TOOLCHAIN_TARBALL" "$tmp/$ASSET"
elif curl -fsL "$URL" -o "$tmp/$ASSET"; then
  :
elif curl -fsSL "$RAW/$ASSET.part00" -o "$tmp/p0" && curl -fsSL "$RAW/$ASSET.part01" -o "$tmp/p1" \
    && cat "$tmp/p0" "$tmp/p1" > "$tmp/$ASSET" && rm "$tmp/p0" "$tmp/p1" \
    && echo "$SHA256  $tmp/$ASSET" | sha256sum -c --quiet; then
  echo "==> downloaded the toolchain from the toolchain branch"
else
  echo "!! could not download $URL" >&2
  echo "!! building the toolchain from source instead (this takes a few hours)" >&2
  sudo apt-get update -qq && sudo apt-get install -y -qq cmake clang libgmp-dev libuv1-dev python3
  (cd "$ROOT" && cmake --preset release && make -j"$(nproc)" -C build/release)
  mkdir -p "$tmp/cubical-lean/bin" "$tmp/cubical-lean/lib/lean"
  cp "$ROOT/build/release/stage1/bin/lean" "$tmp/cubical-lean/bin/"
  cp "$ROOT"/build/release/stage1/lib/lean/lib{leanshared*,Init_shared}.so "$tmp/cubical-lean/lib/lean/"
  tar czf "$tmp/$ASSET" -C "$tmp" cubical-lean
  rm -r "$tmp/cubical-lean"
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
