#!/usr/bin/env bash
# Usage: build.sh <patch> <prefix>
# Builds OCaml 5.4.0 (tag 5.4.0, 907eec0b) with <patch> applied into <prefix>.
set -euo pipefail
patch=$(realpath "$1"); prefix=$2
src=$(mktemp -d)
git clone -q --depth 1 -b 5.4.0 https://github.com/ocaml/ocaml.git "$src"
test "$(git -C "$src" rev-parse HEAD)" = 907eec0b75c5bcf0fe6da5f4b9f11c5c22995a16
git -C "$src" apply "$patch"
cd "$src"
./configure -q --prefix="$prefix" --disable-ocamldoc --disable-debugger --disable-ocamltest
make -j"$(nproc)" >/dev/null
make install >/dev/null
