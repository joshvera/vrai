#!/usr/bin/env bash
# Spock/TLC differential (F0016): for each refinement with a port in spock/specs, Spock's
# certificate is translated to an explicit World (`spockworld`: Spock's graph, images by the
# Lean IR evaluator) and compared with the World TLC dumped (`tlc/differential.py`: an
# isomorphism, checked edge by edge). Spock's World must also get a certificate from
# tlc/emit.py that tlccert passes. The liveness-failing cache (helper weakened) is compared
# the same way and must get no certificate from either side; seeded changes to a Spock
# World must make the comparison fail. Run from the repository root after tlc/run.sh OUT.
#   tlc/differential.sh OUT
set -euo pipefail
out=$(realpath "$1"); d="$out/differential"; mkdir -p "$d"
spock=spock/target/release/spock
bin=formal/Cert/.lake/build/bin
failed=0
pairs=(
  "peterson two_procs peterson"
  "ewd840 ring_of_3 ewd840"
  "barriers six barriers"
  "write_through_cache live cache"
  "scheduling_allocator refinement allocator"
  "paxos three_acceptors paxos_voting"
  "voting three_ballots voting_consensus_b2"
)
rows=()
for p in "${pairs[@]}"; do
  read -r spec model tlc <<< "$p"
  b="${spec}__$model"
  (cd spock && ./target/release/spock check "specs/$spec.spock" --model "$model" --certificate "$d/$b.cert.json" | tail -1)
  "$bin/spockworld" "$d/$b.cert.json" "$d/$b.world.json"
  if line=$(python3 tlc/differential.py --bijection "$d/$b.bij.json" "$out/$tlc.world.json" "$d/$b.world.json"); then
    echo "$tlc: $line"
  else
    echo "$tlc: $line"; failed=1
  fi
  rows+=("| $spec.spock \`$model\` | $tlc | ${line%%;*} |")
  python3 tlc/emit.py "$d/$b.world.json" "$d/$b.tlc.json" > /dev/null
  "$bin/tlccert" --world "$d/$b.world.json" "$d/$b.tlc.json" | grep -q ": pass:" \
    || { echo "$b: Spock's World gets no certificate tlccert passes"; failed=1; }
  # Spock's own ranking (cert.rs), carried through the bijection, certifies TLC's World.
  python3 tlc/transport.py "$out/$tlc.json" "$d/$b.cert.json" "$d/$b.world.json" "$d/$b.bij.json" "$d/$b.transported.json"
  if "$bin/tlccert" --world "$out/$tlc.world.json" "$d/$b.transported.json" | grep -q ": pass:"; then
    echo "$tlc: Spock's ranking passes on TLC's World"
  else
    echo "$tlc: Spock's ranking fails on TLC's World"; failed=1
  fi
done
# The pairs with spec fairness carry a ranking: three of them, two with Spock's levels
# differing from emit.py's somewhere. Each with every rank set to 0 must fail.
python3 - "$d" "$out" <<'PY' || failed=1
import json, sys
d, out = sys.argv[1:3]
pairs = [("ewd840", "ewd840__ring_of_3"), ("cache", "write_through_cache__live"),
         ("allocator", "scheduling_allocator__refinement")]
ranked = differ = 0
for tlc, b in pairs:
    t = json.load(open(f"{d}/{b}.transported.json"))
    e = json.load(open(f"{out}/{tlc}.json"))
    fa = t["certificate"]["fairness"]
    ranked += bool(fa) and any(any(l) for f in fa for l in f["levels"])
    differ += any(f["levels"] != g["levels"] for f, g in zip(fa, e["certificate"]["fairness"]))
    # Where Spock's levels differ from emit.py's: (instance, node) pairs, nodes, and pairs
    # whose helper choices differ (not only the rank numbers).
    pairs_d = [(i, n) for i, (f, g) in enumerate(zip(fa, e["certificate"]["fairness"]))
               for n, (x, y) in enumerate(zip(f["levels"], g["levels"])) if x != y]
    helpers_d = sum(1 for i, n in pairs_d if [h for _, h in fa[i]["levels"][n]]
                    != [h for _, h in e["certificate"]["fairness"][i]["levels"][n]])
    print(f"{tlc}: Spock's levels differ from emit.py's at {len(pairs_d)} (instance, node) pairs, "
          f"{len({n for _, n in pairs_d})} nodes; helper choice differs at {helpers_d}")
    for f in fa:
        f["levels"] = [[[0, h] for _, h in l] for l in f["levels"]]
    json.dump(t, open(f"{d}/{b}.flat.json", "w"))
print(f"transported rankings: {ranked} of {len(pairs)} fair pairs ranked, {differ} differ from emit.py's")
sys.exit(0 if ranked == len(pairs) and differ >= 2 else 1)
PY
for p in "ewd840 ewd840__ring_of_3" "cache write_through_cache__live" "allocator scheduling_allocator__refinement"; do
  read -r tlc b <<< "$p"
  if "$bin/tlccert" --world "$out/$tlc.world.json" "$d/$b.flat.json" | grep -q ": pass:"; then
    echo "$tlc: a flattened transported ranking passed"; failed=1
  else
    echo "$tlc: a flattened transported ranking fails"
  fi
done
# The cache with its strong helper weakened: spock refuses it, so its World is the live
# certificate carried with the weakened program (as ci/certs.sh forges it).
neg=spock/specs/zz_live_weak.spock
cat spock/specs/write_through_cache.spock ci/live_weak.spock.tail > "$neg"
trap 'rm -f "$neg"' EXIT
if (cd spock && ./target/release/spock check specs/zz_live_weak.spock --model live_weak > /dev/null 2>&1); then
  echo "live_weak: spock's check passed"; failed=1
fi
(cd spock && ./target/release/spock check specs/zz_live_weak.spock --model live_weak --ir-json "$d/weak.ir.json")
python3 - "$d/write_through_cache__live.cert.json" "$d/weak.ir.json" "$d/weak.cert.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1])); d["program"] = json.load(open(sys.argv[2]))
json.dump(d, open(sys.argv[3], "w"))
PY
"$bin/spockworld" "$d/weak.cert.json" "$d/weak.world.json"
line=$(python3 tlc/differential.py "$out/cache_weak.world.json" "$d/weak.world.json") || failed=1
echo "cache_weak: $line"
rows+=("| write_through_cache.spock \`live_weak\` | cache_weak | ${line%%;*} |")
# No certificate from Spock's World either, for the reason TLC's gets none; the one emitted
# anyway fails tlccert.
expect=$(python3 -c "import json; print(json.load(open('tlc/examples/cache/cache_weak.json'))['expect'])")
if why=$(python3 tlc/emit.py "$d/weak.world.json" "$d/weak.tlc.json" 2>&1); then
  echo "cache_weak: Spock's World got a certificate"; failed=1
elif ! grep -qF "$expect" <<< "$why"; then
  echo "cache_weak: no certificate from Spock's World, but not because \"$expect\": $why"; failed=1
fi
python3 tlc/emit.py --force "$d/weak.world.json" "$d/weak.forced.json" > /dev/null
if "$bin/tlccert" --world "$d/weak.world.json" "$d/weak.forced.json" | grep -q ": pass:"; then
  echo "cache_weak: the forced certificate of Spock's World passed tlccert"; failed=1
fi
# Sensitivity: each seeded change to a Spock World must make it differ from TLC's.
python3 - "$d" <<'PY' || failed=1
import json, subprocess, sys
d = sys.argv[1]
out = d.rsplit("/", 1)[0]
def differs(tlc, w, what):
    p = f"{d}/seeded.world.json"
    json.dump(w, open(p, "w"))
    r = subprocess.run([sys.executable, "tlc/differential.py", f"{out}/{tlc}.world.json", p],
                       capture_output=True, text=True)
    print(f"seeded {tlc} {what}: {'caught' if r.returncode else 'MISSED'}")
    return r.returncode != 0
ok = True
for tlc, b in [("cache", "write_through_cache__live"), ("allocator", "scheduling_allocator__refinement"),
               ("peterson", "peterson__two_procs")]:
    base = json.load(open(f"{d}/{b}.world.json"))
    def seeded(f):
        w = json.loads(json.dumps(base)); f(w); return w
    s = next(i for i, r in enumerate(base["concrete"]["succ"]) if any(t != i for t, _ in r))
    t = next(t for t, _ in base["concrete"]["succ"][s] if t != s)
    cases = {
        "edge dropped": lambda w: w["concrete"]["succ"][s].__setitem__(
            slice(None), [e for e in w["concrete"]["succ"][s] if e[0] != t]),
        "image moved": lambda w: w["map"].__setitem__(0, (w["map"][0] + 1) % len(w["abstract"]["succ"])),
        "initial state added": lambda w: w["concrete"]["init"].append(
            next(i for i in range(len(w["concrete"]["succ"])) if i not in w["concrete"]["init"])),
        "abstract edge added": lambda w: w["abstract"]["succ"][0].append(
            [next(i for i in range(len(w["abstract"]["succ"]))
                  if i not in [x for x, _ in w["abstract"]["succ"][0]] and i != 0), 0]),
    }
    if base["helpers"]:
        cases["helper strength flipped"] = lambda w: w["helpers"][0].__setitem__("strong", not w["helpers"][0]["strong"])
        cases["helper label dropped"] = lambda w: w["helpers"][0].__setitem__("labels", [])
    for what, f in cases.items():
        ok &= differs(tlc, seeded(f), what)
sys.exit(0 if ok else 1)
PY
{
  echo "| Spock model | TLC example | verdict |"
  echo "|---|---|---|"
  printf '%s\n' "${rows[@]}"
} > "$out/differential.md"
cat "$out/differential.md"
[[ $failed == 0 ]]
