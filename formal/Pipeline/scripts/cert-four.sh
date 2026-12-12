#!/usr/bin/env bash
# F0017. Run from any directory. All generator outputs go into an empty scratch tree.
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
export CARGO_TARGET_DIR="$root/spock/target"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
proofs=Pipeline/Proofs/Gen/Ewd998Four
source=specs/ewd998.spock
graph=Pipeline/Surface/GenG/Ewd998.lean

git rev-parse HEAD
sha256sum --strict -c formal/Pipeline/scripts/cert-four.sha256
cd spock
# CI renames this example to surface_ast_dump because it overwrites ast_dump first.
rustc +1.97 --version | grep -F 'rustc 1.97.1 '
cargo +1.97 --version
cargo +1.97 build --locked --release -p spock_types --example ast_dump
exporter=$PWD/target/release/examples/ast_dump
mkdir "$tmp/specs"
cp "$source" specs/async_termination_detection.spock "$tmp/specs/"

cd ../formal/Pipeline
lean --version | grep -F 'version 4.36.0,'
# Only the imports of the graph printer and the proof writer.
lake build Pipeline.Surface.Cli Pipeline.Surface.Tr.Reading Pipeline.Shallow.InitGen \
  Pipeline.Shallow.Write Pipeline.Surface.GenG.Ewd998 Pipeline.Surface.GenG.LockHs

# Invoke the same printer as Main.lean's leangraph branch on one entry.
cat > "$tmp/Graph.lean" <<'LEAN'
import Pipeline.Surface.Cli
def main (args : List String) : IO Unit := do
  IO.print (Pipeline.Surface.leanGraphModule "specs/ewd998.spock" "ewd998"
    (← IO.FS.readFile args.head!))
LEAN
print_graph() {
  (cd "$tmp" && "$exporter" "$source" > graph.json)
  python3 -c 'import json, sys
g = json.load(sys.stdin)
if g["entry"] != "specs/ewd998.spock" or "files" not in g:
    sys.exit("invalid source graph")' < "$tmp/graph.json"
  lake env lean --run "$tmp/Graph.lean" "$tmp/graph.json" > "$tmp/Ewd998.lean"
}
print_graph
cmp "$graph" "$tmp/Ewd998.lean"

# The writer uses its relative output directory to construct Lean imports.
lake env bash -c 'cd "$1" && lean --run "$2" ewd998 four "$3"' _ \
  "$tmp" "$PWD/scripts/proofcert_shallow.lean" "$proofs"
diff -ru "$proofs" "$tmp/$proofs"

# Negative controls. Require a genuine difference (cmp status 1), never an I/O error.
must_differ() {
  local status=0
  cmp -s "$1" "$2" || status=$?
  test "$status" -eq 1
  echo "Rejected $3"
}
sed 's/self.token.q <= 9/self.token.q <= 8/' "$root/spock/$source" > "$tmp/$source"
print_graph
must_differ "$graph" "$tmp/Ewd998.lean" 'altered source constraint'

sed 's/Expr.intLit 9)/Expr.intLit 8)/' "$proofs/Model.lean" > "$tmp/Model.lean"
must_differ "$tmp/$proofs/Model.lean" "$tmp/Model.lean" 'altered certificate constraint'
mv "$tmp/$proofs/Ref.lean" "$tmp/Ref.lean"
status=0
diff -qr "$proofs" "$tmp/$proofs" || status=$?
test "$status" -eq 1
echo 'Rejected missing Ref.lean'

lake build Pipeline.Proofs.CertFour
