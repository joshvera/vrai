#!/usr/bin/env bash
# The Lean discipline check (formal/Discipline) on every effect model: dump each model's IR with
# the in-repo spock, translate every action into the source calculus, decide WT and SCommitted,
# then check the IR mutants are refused. Usage: ci/discipline.sh WORK (from the repo root, after
# `lake build` in formal/Discipline).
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
  bench/effects/voucher_transaction.spock)
(cd spock && ./target/release/examples/ir_dump "$work/ir" "${models[@]}" > "$work/census.jsonl")
if grep -q '"error"' "$work/census.jsonl"; then grep '"error"' "$work/census.jsonl"; exit 1; fi
status=0
"$bin" "$work"/ir/*.json > "$work/verdicts.jsonl" || status=$?
python3 - "$work/verdicts.jsonl" <<'PY'
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
print("| model | IR file | actions accepted | refused |")
print("|---|---|---|---|")
for d in rows:
    f = d["file"].split("/")[-1]
    if "layout" in d:
        print(f"| {d['model']} | {f} | outside the calculus | {d['layout']} |")
    else:
        bad = "; ".join(f"{n}: {v['why']}" for n, v in d["verdicts"].items() if not v["ok"])
        print(f"| {d['model']} | {f} | {d['accepted']}/{d['actions']} | {bad} |")
PY
if [ "$status" -ne 0 ]; then echo "a model has a refused action"; exit 1; fi
python3 ci/discipline_mutants.py "$bin" "$work/ir" "$work/mutants"
