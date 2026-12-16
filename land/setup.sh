#!/usr/bin/env bash
set -euo pipefail

ROOT="$PWD"
export RUSTUP_HOME="/opt/land-rust/rustup"
export CARGO_HOME="/opt/land-rust/cargo"
export PATH="/opt/land-rust/bin:$CARGO_HOME/bin:$HOME/.cargo/bin:$PATH"
mkdir -p /opt/land-rust/bin "$RUSTUP_HOME" "$CARGO_HOME"

if ! command -v rustup >/dev/null 2>&1; then
  curl -fsSL https://sh.rustup.rs | sh -s -- -y --no-modify-path --default-toolchain none --profile minimal
fi
if ! rustup toolchain list 2>/dev/null | grep -q '^1\.97'; then
  rustup toolchain install 1.97 --profile minimal --no-self-update
fi

(cd "$ROOT/spock" && cargo +1.97 fetch --locked)

# Pinned z3 5.3.3.0 (required by spock-cli check_suite & proof_certs)
if [ ! -x /opt/land-rust/bin/z3 ]; then
  TMPZ=$(mktemp -d)
  python3 -m pip download -q --no-deps -d "$TMPZ" z3-solver==5.3.3.0
  python3 -c '
import glob, sys, zipfile
tmp, out = sys.argv[1], sys.argv[2]
with zipfile.ZipFile(glob.glob(tmp + "/*.whl")[0]) as z:
    name = [n for n in z.namelist() if n.endswith("/bin/z3")][0]
    with z.open(name) as src, open(out, "wb") as dst:
        dst.write(src.read())
' "$TMPZ" /opt/land-rust/bin/z3
  chmod 0755 /opt/land-rust/bin/z3
  rm -rf "$TMPZ"
fi
chmod -R a+rX /opt/land-rust
