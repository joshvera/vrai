"""Model-specific checks for #176. The source arguments are in F0023, section 6."""
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import re

from props import require, unique

# These arguments depend on the complete declarations, including fairness and bounds.
PINS = {
    "specs/aba_asyn_byz.spock": "3b45f1bc5e304918f7e7e8ac526b79b7900c186a4ccccd9571d24862e073db56",
    "specs/mc_reachability.spock": "45886031146315c70c205375a290c00174eee4fa56c8805e7cbdd721a3d013c5",
    "specs/replicated_log.spock": "5047c3011ea234870f842d55c7242cfafc1d3b559cf4dcb1746a19733f9f89cd",
}


def source(spec: str) -> str:
    raw = (Path("spock") / spec).read_bytes()
    require(sha256(raw).hexdigest() == PINS[spec], f"{spec}: review the source argument")
    return raw.decode()


def aba_terminals() -> dict[str, str]:
    """Overapproximate fair constant suffixes by counts of process locations."""
    source("specs/aba_asyn_byz.spock")
    # In an all-V0 initialization, the first honest send needs three echoes
    # or two readies. A single Byzantine process cannot supply either.
    n, faults, echo, relay, accept = 4, 1, 3, 2, 3
    require(faults < min(echo, relay), "all-zero send possible")
    terminals = set()
    for pc in combinations_with_replacement(("V0", "V1", "EC", "RD", "AC", "BYZ"), n):
        bad = pc.count("BYZ")
        ready = pc.count("RD") + pc.count("AC")
        sent = pc.count("EC") + ready
        if bad > faults or ("AC" in pc and ready + bad < accept):
            continue
        # Disabled correct receives imply every receiver has at least the
        # honest send counts. A guard forced by these lower bounds must fire.
        if ("V1" in pc or (("V0" in pc or "EC" in pc) and (sent >= echo or ready >= relay))
                or ("RD" in pc and ready >= accept)):
            continue
        terminals.add(pc)
        require("V0" in pc or "AC" in pc, f"all-one progress unresolved: {pc}")
        require("AC" not in pc or set(pc) <= {"AC", "BYZ"}, f"agreement unresolved: {pc}")
    require(("AC",) * n in terminals and ("V0",) * n in terminals, "empty extreme cases")
    return dict.fromkeys(["State::unforg_ltl", "State::corr_ltl", "State::agreement_ltl"], "holds")


def graph_seven(order: tuple[int, ...] = (1, 35, 3, 26, 27, 13, 22, 4, 18, 21)) -> dict[str, str]:
    """Replay init_check, explore, all pending each steps, trc and a terminal self-loop."""
    text = source("specs/mc_reachability.spock")
    edges = unique(((int(v), set(map(int, re.findall(r"\d+", values))))
                    for v, values in re.findall(r"^ +([0-9]+) -> [{]([^}]*)[}]", text, re.M)),
                   "graph_7")
    vertices = set(range(1, 51))
    require(edges.keys() == vertices and all(s <= vertices for s in edges.values()), "bad graph")
    frontier, explored, parent = {1}, {1}, {}
    done = False
    for v in order:
        require(not done and v in frontier and frontier <= explored, f"illegal explore {v}")
        frontier.remove(v)
        next_vertices = edges[v] - {v}
        done = not next_vertices
        for t in sorted(next_vertices - explored):
            require(t != 50, "violation discovered before deadlock")
            parent[t] = v
            explored.add(t)
            frontier.add(t)
    require(done and order[-1] == 21, "no deadlock at vertex 21")
    path = [order[-1]]
    while path[0] != 1:
        path.insert(0, parent[path[0]])
    require(tuple(path) == order and path[-1] != 50, "bad predecessor chain")
    # Termination follows for *all* orders by the finite-work argument in F0023.
    return {"State::termination": "holds", "State::live": "violated"}


def replay_log(report: dict) -> None:
    """Check a concrete lasso under the specified weak fairness, independent of BFS."""
    source("specs/replicated_log.spock")
    nodes = ("n1", "n2", "n3")
    txs = ("tx1", "tx2")

    def state(step):
        value = step["state"]
        log = tuple(value["log"])
        offsets = unique(value["executed"], "executed")
        require(set(value) == {"log", "executed"} and set(offsets) == set(nodes)
                and len(log) < 5 and set(log) <= set(txs)
                and all(type(i) is int and 0 <= i <= len(log) for i in offsets.values()),
                "invalid constrained state")
        return log, tuple(offsets[n] for n in nodes)

    states = list(map(state, report["trace"]))
    require(states[0] == ((), (0, 0, 0)), "invalid log initialization")
    loop = report["back_to"]
    fair = {"stuttering": "none", "insufficiently_fair_a": "next",
            "insufficiently_fair_b": "write", "insufficiently_fair_c": "execute"}[report["model"]]
    pending = {"none": set(), "next": {"next"},
               "write": {(n, tx) for n in nodes for tx in txs},
               "execute": set(nodes)}[fair]
    for index, (s, t) in enumerate(zip(states, states[1:] + [states[loop]], strict=True)):
        log, offsets = s
        # Fairness uses enabledness before constraints. Admission is checked
        # separately on every state, including the closing edge's destination.
        actions = {}
        successors = set()
        for i, n in enumerate(nodes):
            caught_up = offsets[i] == len(log)
            advanced = tuple(x + int(j == i) for j, x in enumerate(offsets))
            cut = min(advanced)
            for tx in txs if caught_up else (None,):
                extended = log + (tx,) if caught_up else log
                actions[(n, tx) if caught_up else n] = (extended, advanced)
                successors.add((extended, advanced))
                successors.add((extended[cut:], tuple(x - cut for x in advanced)))
        require(s == t or t in successors, f"illegal reduction_next edge {index}")
        if index >= loop:
            require(min(offsets) < len(log), "convergence on loop")
            if t != s:
                pending.discard("next")
            # Each weakly fair obligation needs a disabling state or a taking edge.
            pending = {a for a in pending if a == "next" or (a in actions and actions[a] != t)}
    require(not pending, f"unfair log cycle: {pending}")
