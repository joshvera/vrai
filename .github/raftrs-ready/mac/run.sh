#!/bin/bash
# Mac run of the raft-rs Ready-boundary eval (long eval runs go to Josh's Mac, not Jog).
# usage: run.sh before|after [parallel shards, default 6]
# Runs `cargo xtask eval run raft-rs-ready` over ready-ids.txt with the dispatch in WHICH.json
# (testbed_ref, walk_args, env) and the clean measure the Jog run already took (WHICH-measure.tgz),
# then leaves results/WHICH-runs.tgz next to this script.
set -euo pipefail
which=$1; par=${2:-6}
here=$(cd "$(dirname "$0")" && pwd)
self=$(cd "$here/../../.." && pwd)
work=${RAFTRS_MAC_WORK:-$HOME/raftrs-ready-mac}
d=$here/$which.json
mkdir -p "$work" "$here/results"
(cd "$self/spock" && cargo build -q --release --locked -p spock-cli)
export SPOCK_BIN=$self/spock/target/release/spock PATH=$self/spock/target/release:$PATH
tb=$work/testbed-$which
[ -d "$tb" ] || git clone -q https://github.com/joshvera/conformance-testbed "$tb"
cd "$tb"
git fetch -q origin claude/project-thread-sxyykr
git checkout -q --detach "$(jq -r .testbed_ref "$d")"
rm -rf eval/runs/raftrs_ready
tar xzf "$here/$which-measure.tgz"
export SPOCK_WALK_ARGS="$(jq -r '.walk_args // ""' "$d")"
eval "$(jq -r '(.env // {}) | to_entries[] | "export \(.key)=\(.value | @sh)"' "$d")"
only=$(sed 's/^/--mutant /' "$here/ready-ids.txt" | tr '\n' ' ')
cargo build -q -p xtask
for s in $(seq 1 "$par"); do
  caffeinate -i cargo xtask eval run raft-rs-ready --shard "$s/$par" $only > "$work/$which-shard-$s.log" 2>&1 &
done
wait
tar czf "$here/results/$which-runs.tgz" eval/runs/raftrs_ready
tail -n 3 "$work"/$which-shard-*.log
