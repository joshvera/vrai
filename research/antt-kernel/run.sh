#!/usr/bin/env bash
# AnTT vs Lean kernel on a flat Paxos checker. See README.md.
#   run.sh RATTLE WORK     RATTLE: a checkout of anthropics/rattle with antt built (target/release/antt, antt-core)
# Needs Lean 4.37.0 on PATH (lean, leanc). Writes WORK/results.txt.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); rattle=$(cd "$1" && pwd); mkdir -p "$2"; W=$(cd "$2" && pwd)
antt=$rattle/antt; tr=$antt/mathlib/tools/translate; tm="python3 -I $here/tm.py"
export PATH=$antt/target/release:$PATH LEAN_SYSROOT=$(lean --print-prefix) LEAN_STACK_SIZE_KB=2000000
ulimit -s unlimited || ulimit -s hard
res=$W/results.txt; : > "$res"
LADDER=${LADDER:-"q1 q2 q3 qBroken q3b q4"}

echo "== Lean: build the checker and the translator's dump program"
mkdir -p "$W/lean"; cp "$here"/lean/*.lean "$W/lean/"
(cd "$W/lean" && LEAN_PATH=$W/lean lean -o PaxosFlat.olean PaxosFlat.lean && LEAN_PATH=$W/lean lean -o Roots.olean Roots.lean)
(cd "$tr/lean" && lean -c "$W/Dump.c" Dump.lean && leanc -O2 -o "$W/dump" "$W/Dump.c" dump.c)
cargo build --release --quiet --manifest-path "$tr/Cargo.toml" --target-dir "$W/target"
rm -rf "$W/base"; cp -rL "$tr/base" "$W/base"; (cd "$W/base" && lean -o "$W/lean/TrOv.olean" TrOv.lean)

echo "== Lean kernel: decide +kernel on each rung"
for c in $LADDER; do
  printf 'import Roots\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\ntheorem t : PaxosFlat.%s = true := by decide +kernel\n' $c > "$W/lean/L_$c.lean"
  (cd "$W/lean" && LEAN_PATH=$W/lean $tm lean-$c ${TMO:-1800} lean --tstack=4000000 L_$c.lean > L_$c.out 2>> "$res") || true
done

echo "== translate"
export LEAN_PATH=$W/lean
"$W/dump" "$W/overrides.dump" -a TrOv
"$W/dump" "$W/lean.dump" -i Roots $(for c in q1 q2 q3 q3b q4 q5 qBroken; do printf -- '-r PaxosFlat.%s ' $c; done)
rm -rf "$W/out"; mkdir "$W/out"
TR_OV=$W/overrides.dump "$W/target/release/tr" run "$W/lean.dump" "$W/out" "$W/base" | tail -1
python3 -I "$antt/mathlib/tools/check.py" "$W" "$antt" --all | tail -2 | tee -a "$res"

echo "== AnTT main kernel: refl on each rung, and the generated-model pair"
B=$W/bench; rm -rf "$B"; cp -r "$W/tree" "$B"; mkdir -p "$B/src/Bench"; cp "$here"/antt/*.antt "$B/src/Bench/"
(cd "$B/src/Bench" && ls *.antt | sed 's/\.antt$//; s/^/pub mod /') > "$B/src/Bench.antt"; echo 'pub mod Bench' >> "$B/src/Lib.antt"
export ANTT_CACHE_DIR=$W/anttcache
(cd "$B" && antt check -j 4 src/Roots.antt > /dev/null)
for c in $LADDER ctrl gen genbad; do
  (cd "$B" && $tm antt-$c ${TMO:-1800} antt report --step-limit 10000000000000 --memory-limit ${MEM:-10GiB} src/Bench/$c.antt > $c.json 2>> "$res") || true
  python3 -c "
import json;d=json.load(open('$B/$c.json'));x=[x for x in d['declarations'] if x['name']=='t'][0]
print('  $c', d['verdict'], 'kernel_steps', x['steps']['kernel'], 'kernel_ms', x['counters']['kernel_micros']/1000, 'peak_MB', round(d['counters']['kernel_peak_bytes']/1e6))" >> "$res" 2>&1 || true
done

echo "== AnTT proved kernel: recheck each rung from an empty cache"
for c in $LADDER; do
  D=$W/pq-$c; rm -rf "$D"; mkdir -p "$D"; cp -r "$B/antt-project.json" "$B/src" "$D/"; echo "pub mod $c" > "$D/src/Bench.antt"
  ANTT_CACHE_DIR=$D/cache antt check -j 4 --step-limit 10000000000000 --memory-limit ${MEM:-10GiB} "$D/src" > /dev/null 2>&1 || true
  $tm proved-$c ${TMO:-1800} antt-core --kernel proved --stack-size 8GiB --step-limit 10000000000000 --allow-native-ext nat \
    --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps --show ml.Bench.$c.t "$D/cache" > "$W/proved-$c.out" 2>> "$res" || true
  (grep -E '^checked|^passed|^antt-core:' "$W/proved-$c.out" | tr '\n' ' '; echo) >> "$res"
done
cat "$res"
