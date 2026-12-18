#!/usr/bin/env bash
# Proof by reflection for every N: Lean kernel vs AnTT on the same certificate checks. See ../README.md.
#   run.sh RATTLE WORK      RATTLE: anthropics/rattle at 3237c1496bb7 with antt built; WORK: an empty scratch folder
# Needs Lean 4.37.0 (lean, leanc) on PATH, and the translator's dump program and `tr` built as
# vrai/research/antt-kernel/run.sh builds them (it leaves them in its WORK as dump and target/release/tr).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); rattle=$(cd "$1" && pwd); mkdir -p "$2"; W=$(cd "$2" && pwd)
antt=$rattle/antt; tr=$antt/mathlib/tools/translate; tm="python3 -I $here/tools/tm.py"
export PATH=$antt/target/release:$PATH LEAN_SYSROOT=$(lean --print-prefix) LEAN_STACK_SIZE_KB=2000000
ulimit -s unlimited || ulimit -s hard
res=$W/results.txt; : > "$res"
K=${K:-"4 8 12 16 24"}

echo "== Lean: the checker, its soundness, and decide +kernel / native_decide per instance"
mkdir -p "$W/lean"; cp "$here/lean/Cover.lean" "$W/lean/"; sed -i '/#print axioms/d' "$W/lean/Cover.lean"
(cd "$W/lean" && LEAN_PATH=. lean -o Cover.olean Cover.lean)
for k in $K; do
  python3 -I "$here/tools/gen.py" $k "$W/lean/K$k.lean" /dev/null
  sed -i "s/^def net/namespace K$k\ndef net/; \$a end K$k" "$W/lean/K$k.lean"
  sed "s/decide +kernel/native_decide/; s/namespace K$k/namespace N$k/; s/end K$k/end N$k/" "$W/lean/K$k.lean" > "$W/lean/N$k.lean"
  (cd "$W/lean" && TM_MAX_MB=12000 LEAN_PATH=. $tm lean-kernel-K$k 900 lean -o K$k.olean K$k.lean 2>> "$res" > /dev/null) || true
  (cd "$W/lean" && LEAN_PATH=. $tm lean-native-K$k 900 lean N$k.lean 2>> "$res" > /dev/null) || true
done

echo "== translate Cover.lean (soundness and checker; the instances that Lean could check)"
roots=""; imports="import Cover"
for k in $K; do [ -f "$W/lean/K$k.olean" ] && { roots+=" -r K$k.safe"; imports+=$'\n'"import K$k"; }; done
echo "$imports" > "$W/lean/Roots.lean"; (cd "$W/lean" && LEAN_PATH=. lean -o Roots.olean Roots.lean)
(cd "$tr/lean" && lean -c "$W/Dump.c" Dump.lean && leanc -O2 -o "$W/dump" "$W/Dump.c" dump.c)
cargo build --release --quiet --manifest-path "$tr/Cargo.toml" --target-dir "$W/target"
rm -rf "$W/base"; cp -rL "$tr/base" "$W/base"; (cd "$W/base" && LEAN_PATH=$W/lean lean -o "$W/lean/TrOv.olean" TrOv.lean)
export LEAN_PATH=$W/lean
"$W/dump" "$W/overrides.dump" -a TrOv
"$W/dump" "$W/lean.dump" -i Roots -r Cover.check_sound $roots
rm -rf "$W/out"; mkdir "$W/out"
TR_OV=$W/overrides.dump "$W/target/release/tr" run "$W/lean.dump" "$W/out" "$W/base" | tail -1 | tee -a "$res"
ANTT_CACHE_DIR=$W/anttcache python3 -I "$antt/mathlib/tools/check.py" "$W" "$antt" --all | tail -1 | tee -a "$res"

echo "== instances emitted as AnTT text over the translation (Lean never sees them)"
H=$W/host; rm -rf "$H"; cp -r "$W/tree" "$H"
for k in 8 16 24 32 48; do python3 -I "$here/tools/emit.py" $k H$k "$H/src/H$k.antt"; echo "pub mod H$k" >> "$H/src/Lib.antt"; done
python3 -I "$here/tools/emit.py" 16 H16bad "$H/src/H16bad.antt" broken; echo "pub mod H16bad" >> "$H/src/Lib.antt"
export ANTT_CACHE_DIR=$W/anttcache-host
(cd "$H" && antt check -j 4 src/Cover.antt > /dev/null 2>&1 || true)
for k in 8 16 16bad 24 32 48; do
  (cd "$H" && $tm antt-translated-H$k 900 antt report --step-limit 10000000000 src/H$k.antt > "$W/H$k.json" 2>> "$res") || true
  python3 -c "import json;d=json.load(open('$W/H$k.json'));x=[x for x in d['declarations'] if x['name']=='ok'][0]
print('  H$k', d['verdict'], 'kernel_ms', x['counters']['kernel_micros']/1000, 'peak_MB', round(d['counters']['kernel_peak_bytes']/1e6))" >> "$res"
done

echo "== the hand-written AnTT checker (no axioms), main kernel and proved kernel"
N=$W/native; rm -rf "$N"; cp -r "$here/antt" "$N"; sed -i "s|/tmp/ext/rattle|$rattle|g" "$N/antt-project.json"
printf 'pub mod Cover\n' > "$N/src/Lib.antt"; rm -f "$N"/src/K*.antt
for k in 8 16 24 32 48; do python3 -I "$here/tools/gen.py" $k /dev/null "$N/src/K$k.antt"; echo "pub mod K$k" >> "$N/src/Lib.antt"; done
python3 -I "$here/tools/gen.py" 16 /dev/null "$N/src/K16bad.antt" broken; echo "pub mod K16bad" >> "$N/src/Lib.antt"
export ANTT_CACHE_DIR=$W/native-cache
(cd "$N" && $tm antt-native-all 900 antt check -j 4 --step-limit 10000000000 src 2>> "$res" | tail -1 >> "$res") || true
for k in 16 16bad 24 32 48; do
  (cd "$N" && $tm antt-native-K$k 900 antt report --step-limit 10000000000 src/K$k.antt > "$W/K$k.json" 2>> "$res") || true
  python3 -c "import json;d=json.load(open('$W/K$k.json'));x=[x for x in d['declarations'] if x['name']=='ok'][0]
print('  K$k', d['verdict'], 'kernel_ms', x['counters']['kernel_micros']/1000, 'peak_MB', round(d['counters']['kernel_peak_bytes']/1e6))" >> "$res"
done
$tm proved-native 900 antt-core --kernel proved --stack-size 8GiB --step-limit 10000000000 --allow-native-ext nat \
  --show cover.K48.safe "$W/native-cache" 2>> "$res" | grep -E '^checked|^passed|rests on' >> "$res" || true
cat "$res"
