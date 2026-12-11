#!/usr/bin/env python3
"""spock check's counts for formal/Pipeline/scripts/counts.lean, which compares them with Lean's.

usage: counts_spock.py SPOCK_BIN SPOCK_DIR OUT.jsonl

Each entry runs the in-tree `spock check --json` on a corpus model, or on a copy of its file
with edits (the token ring's constants; Paxos with its symmetry removed or added), and writes
`{"key", "distinct", "generated", "depth"}`. The keys are counts.lean's. Fails unless every
check passes, so counts.lean never compares against a partial search.
"""
import json, os, subprocess, sys, tempfile

def tr(n, m):
    return [("const N = 6;", f"const N = {n};"), ("const M = 6;", f"const M = {m};")]

NO_SYM = [("    symmetry = [Acceptor, Value];\n", "")]
ADD_SYM = [("model three_acceptors {\n", "model three_acceptors {\n    symmetry = [Acceptor, Value];\n")]

# key, spec under SPOCK_DIR, model, edits to a copy of the spec
ENTRIES = [
    ("token_ring 3x3", "specs/token_ring.spock", "six", tr(3, 3)),
    ("token_ring 4x4", "specs/token_ring.spock", "six", tr(4, 4)),
    ("token_ring 5x5", "specs/token_ring.spock", "six", tr(5, 5)),
    ("token_ring.spock six", "specs/token_ring.spock", "six", []),
    ("paxos one_acceptor", "specs/paxos.spock", "one_acceptor", NO_SYM),
    ("paxos three_acceptors", "specs/paxos.spock", "three_acceptors", []),
    ("paxos one_acceptor, symmetry", "specs/paxos.spock", "one_acceptor", []),
    ("paxos three_acceptors, symmetry added", "specs/paxos.spock", "three_acceptors", ADD_SYM),
    ("paxos.spock one_acceptor", "specs/paxos.spock", "one_acceptor", NO_SYM),
    ("paxos.spock three_acceptors", "specs/paxos.spock", "three_acceptors", []),
    ("lost_update.spock one_proc", "specs/lost_update.spock", "one_proc", []),
    ("fifo.spock three_messages", "specs/fifo.spock", "three_messages", []),
    ("tcp.spock two_peers", "specs/tcp.spock", "two_peers", []),
    ("hour_clock.spock hc2", "specs/hour_clock.spock", "hc2", []),
    ("dining_philosophers.spock five", "specs/dining_philosophers.spock", "five", []),
    ("majority.spock three_values", "specs/majority.spock", "three_values", []),
    # Representatives under the declared symmetry, for the refinements' models.
    ("paxos.spock one_acceptor, symmetry", "specs/paxos.spock", "one_acceptor", []),
    ("voting.spock three_acceptors, symmetry", "specs/voting.spock", "three_acceptors", []),
    ("german_control.spock two_nodes, symmetry", "specs/german_control.spock", "two_nodes", []),
    ("german_data.spock two_nodes, symmetry", "specs/german_data.spock", "two_nodes", []),
]

def check(spock_bin, spock_dir, spec, model, edits, tmp):
    path = os.path.join(spock_dir, spec)
    if edits:
        src = open(path).read()
        for old, new in edits:
            if src.count(old) != 1:
                sys.exit(f"{spec}: {old!r} occurs {src.count(old)} times, not once")
            src = src.replace(old, new)
        path = os.path.join(tmp, os.path.basename(spec))
        open(path, "w").write(src)
    root = os.path.dirname(os.path.join(spock_dir, spec))
    r = subprocess.run([spock_bin, "check", "--json", "--no-cache", "--ignore-expect", "--root", root,
                        "--model", model, path], capture_output=True, text=True)
    reps = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    if len(reps) != 1 or reps[0]["outcome"]["kind"] != "ok":
        sys.exit(f"{spec} {model}: spock did not pass: {r.stdout[-500:]} {r.stderr[-500:]}")
    return reps[0]

def main():
    spock_bin, spock_dir, out = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3]
    with open(out, "w") as f, tempfile.TemporaryDirectory() as tmp:
        for key, spec, model, edits in ENTRIES:
            rep = check(spock_bin, spock_dir, spec, model, edits, tmp)
            line = {"key": key, "distinct": rep["distinct"], "generated": rep["generated"], "depth": rep["depth"]}
            print(json.dumps(line))
            f.write(json.dumps(line) + "\n")

if __name__ == "__main__":
    main()
