#!/usr/bin/env bash
# enable.sh FORMAL_DIR: turn on Lean's profiler (threshold 50 ms) in every package under FORMAL_DIR.
# Package-level moreLeanArgs, inserted after the `name` line, before any table.
set -euo pipefail
for f in "$1"/*/lakefile.toml; do
  ! grep -q moreLeanArgs "$f" || { echo "$f already sets moreLeanArgs" >&2; exit 1; }
  sed -i '0,/^name = /{/^name = /a moreLeanArgs = ["-Dprofiler=true", "-Dprofiler.threshold=50"]
}' "$f"
done
