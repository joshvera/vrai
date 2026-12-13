#!/usr/bin/env bash
# The Lean discipline check (formal/Discipline) on every effect model: dump each model's IR with
# the in-repo spock, translate every action into the source calculus, decide WT and SCommitted,
# then check the IR mutants are refused. Each model also gets the hypotheses of the IR bridge
# (docs/ir-bridge.md: emittedB, and invariantGB and conDefinedB within the model's constraints,
# for `next`), reported pass / fail / too-big. The fixture formal/Discipline/examples/bounded.spock
# (a model with a constraint that excludes states) is checked with the corpus. Usage:
# ci/discipline.sh WORK (from the repo root, after `lake build` in formal/Discipline).
set -euo pipefail
work=$(realpath -m "${1:-discipline}")
root=$(pwd)
bin=$root/formal/Discipline/.lake/build/bin/discipline
mkdir -p "$work/ir"
mkdir -p spock/crates/spock_types/examples
cp tools/spock/ir_dump.rs spock/crates/spock_types/examples/ir_dump.rs
(cd spock && cargo build -q --release -p spock_types --example ir_dump)
models=(examples/effects/token_ring.spock examples/effects/keyed_log.spock
  bench/effects/token_ring.spock bench/effects/two_phase.spock bench/effects/chang_roberts.spock
  bench/effects/echo.spock bench/effects/huang.spock bench/effects/lamport_mutex.spock
  bench/effects/voucher_transaction.spock bench/effects/replicated_log.spock
  examples/effects/two_counters.spock examples/effects/init_order.spock)
(cd spock && ./target/release/examples/ir_dump "$work/ir" "${models[@]}" > "$work/census.jsonl")
# Keep the upstream benchmark plain. Exercise the same three models and read mutants
# with an explicit opt-in, preserving the IR filenames the bridge checks pin.
mkdir -p "$work/bench/traits"
dual=bench/traits/dual_pipeline_traits.spock
sed 's/^trait Pipeline {/effect Pipeline {/' "spock/$dual" > "$work/$dual"
(cd "$work" && "$root/spock/target/release/examples/ir_dump" "$work/ir" "$dual" >> "$work/census.jsonl")
# The fixtures: bounded.spock (a constraint), and, for traits lowering binds rather than the
# lift (F0014 rev 2.19), a generic per-key log and a ring over another module's trait.
(cd formal/Discipline/examples &&
  "$root/spock/target/release/examples/ir_dump" "$work/ir" bounded.spock generic_log.spock \
    imported_ring.spock >> "$work/census.jsonl")
if grep -q '"error"' "$work/census.jsonl"; then grep '"error"' "$work/census.jsonl"; exit 1; fi
status=0
"$bin" "$work"/ir/*.json > "$work/verdicts.jsonl" || status=$?
python3 - "$work/verdicts.jsonl" <<'PY'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
# Pinned scope: every model is inside the calculus (per-key carriers included) and checked.
OUTSIDE = set()
# The six `*_sym` models (symmetry with effects, spock/bench/effects/symmetry/README.md) are
# the same models with a symmetry, so they are checked as their originals are. two_counters has
# three carrier fields of one interface (F0014 rev 2.16); init_order is two_counters with its
# init out of field order. Leo's dual_8/20/50 read a handler before an operation
# (`is_ready(&self)`, F0014 rev 2.17, docs/discipline.md "Reads").
# Four fixtures for traits lowering binds (generic_log: mem, tail; imported_ring: bag, lossy).
EXPECTED_MODELS = 43
# The IR bridge's hypotheses for `next`, within the model's constraints (Discipline.BridgeCorpus).
# Pinned: a model listed here is known not to pass, and every other model must. Too big: the
# engine expands more states than the cap, so SafeC is not decided (huang: its state constraint
# keeps `next` from the integer overflow it has outside, and leaves more than the cap).
# Fails: `next` has a failing run at a state the engine expands, or a constraint fails.
BRIDGE_TOO_BIG = {
    "bench_effects_chang_roberts__seven.json", "bench_effects_huang__five.json",
    "bench_effects_lamport_mutex__three_procs.json",
    "bench_effects_token_ring__bag_big.json", "bench_effects_token_ring__fifo_big.json",
    "bench_effects_token_ring__lossy_big.json", "bench_effects_two_phase__eight_rms.json",
    "bench_effects_voucher_transaction__cancel.json",
    "bench_effects_voucher_transaction__issue.json",
    "bench_effects_voucher_transaction__redeem.json",
    "bench_effects_voucher_transaction__transfer.json",
    "bench_effects_two_phase__eight_sym.json",
    "bench_effects_voucher_transaction__cancel_sym.json",
    "bench_effects_voucher_transaction__issue_sym.json",
    "bench_effects_voucher_transaction__redeem_sym.json",
    "bench_effects_voucher_transaction__transfer_sym.json",
    "bench_traits_dual_pipeline_traits__dual_20.json",
    "bench_traits_dual_pipeline_traits__dual_50.json"}
BRIDGE_FAIL = set()


def bridge(d):
    b = d.get("bridge", {})
    v = b.get("verdict", "not run")
    if v == "pass":
        return f"pass ({b['states']} states)"
    if v == "too-big":
        return f"too big (> {b['cap']} states)"
    return f"{v}: {b.get('why', '')}"


print("| model | IR file | actions accepted | bridge (`next`) | refused |")
print("|---|---|---|---|---|")
for d in rows:
    f = d["file"].split("/")[-1]
    if "layout" in d:
        print(f"| {d['model']} | {f} | outside the calculus | not run | {d['layout']} |")
    else:
        bad = "; ".join(f"{n}: {v['why']}" for n, v in d["verdicts"].items() if not v["ok"])
        props = ", ".join(d.get("properties_reading_handler", []))
        print(f"| {d['model']} | {f} | {d['accepted']}/{d['actions']} | {bridge(d)} | {bad} |"
              + (f" properties reading the handler (not checked): {props}" if props else ""))
outside = {d["file"].split("/")[-1] for d in rows if "layout" in d}
if len(rows) != EXPECTED_MODELS or outside != OUTSIDE:
    print(f"scope changed: {len(rows)} models (expected {EXPECTED_MODELS}), outside {sorted(outside)}")
    sys.exit(1)
verdicts = {d["file"].split("/")[-1]: d.get("bridge", {}).get("verdict") for d in rows}
by = {v: sorted(f for f, x in verdicts.items() if x == v) for v in ("pass", "too-big", "fail")}
print(f"\nbridge: {len(by['pass'])} pass, {len(by['too-big'])} too big, {len(by['fail'])} fail")
if set(by["too-big"]) != BRIDGE_TOO_BIG or set(by["fail"]) != BRIDGE_FAIL \
        or len(by["pass"]) != len(rows) - len(BRIDGE_TOO_BIG) - len(BRIDGE_FAIL):
    print(f"bridge verdicts changed: too big {by['too-big']}, fail {by['fail']}")
    sys.exit(1)
PY
if [ "$status" -ne 0 ]; then echo "a model has a refused action"; exit 1; fi
python3 ci/discipline_mutants.py "$bin" "$work/ir" "$work/mutants"
