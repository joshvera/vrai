"""Independent witness checks for F0023 formulas refused by the Lean translator.

These are negative checks on the selected IR claim. A diagnostic prefix
alone never establishes a branching or probability violation.
"""
from props import require, unique
from temporal_ir import Program, State, state_key


def past_fails(p: Program, formula: dict, trace: list[State]) -> bool:
    # Always failed at this prefix exactly when its implication fails now.
    # Once, Historically and Since include the present. For Since, the left
    # operand is required strictly after the most recent right operand.
    match formula:
        case {"Implies": [{"State": trigger}, history]}:
            if not p.predicate(trigger, trace[-1]):
                return False
        case _:
            raise ValueError("unsupported history implication")
    match history:
        case {"Once": {"State": a}}:
            return not any(p.predicate(a, s) for s in trace)
        case {"Historically": {"State": a}}:
            return not all(p.predicate(a, s) for s in trace)
        case {"PrevDistinct": {"State": a}}:
            return not next((p.predicate(a, s) for s in reversed(trace) if s != trace[-1]), False)
        case {"Since": [{"State": a}, {"State": b}]}:
            for s in reversed(trace):
                if p.predicate(b, s):
                    return False
                if not p.predicate(a, s):
                    break
            return True
    raise ValueError("unsupported history operator")


def reachable(p: Program, start: State, avoid: set[State]) -> set[State]:
    seen = set()
    todo = {start} - avoid
    while todo:
        s = todo.pop()
        seen.add(s)
        todo.update(p.edges(s) - seen - avoid)
    return seen


def fair_stutter(p: Program, state: State) -> bool:
    # This fragment only needs absorbing targets. Their sole continuation
    # stutters forever, so weak and strong fairness coincide there.
    require(not p.edges(state) - {state}, "non-absorbing fair target")
    for fair in p.model["fairness"]:
        require(not fair["binders"] and not fair["args"] and fair["changes"] is None,
                "unsupported fairness")
        if p.successors(fair["action"], [state]) - {state}:
            return False
    return True


def branch_fails(p: Program, formula: dict, end: State) -> bool:
    future = reachable(p, end, set())
    match formula:
        case {"Paths": [{"PossiblyFair": None}, {"State": target}]}:
            return not any(p.predicate(target, s) and fair_stutter(p, s) for s in future)
        case {"Paths": [{"Always": None}, {"Implies": [{"State": trigger}, goal]}]}:
            if not p.predicate(trigger, end):
                return False
            match goal:
                case {"And": [{"Paths": [{"Possibly": None}, {"State": a}]},
                              {"Paths": [{"Possibly": None}, {"State": b}]}]}:
                    return any(not any(p.predicate(q, s) for s in future) for q in (a, b))
                case {"Paths": [{"Inevitably": int(bound)}, {"State": target}]}:
                    # Within counts changes. A non-target with no change
                    # possible can stay there forever.
                    good = {s for s in future if p.predicate(target, s)}
                    for _ in range(min(bound, len(future))):
                        good |= {s for s in future if (changes := p.edges(s) - {s})
                                 and changes <= good}
                    return end not in good
    raise ValueError("unsupported branching prefix")


def probability_fails(p: Program, op: str, target: int, start: State) -> bool:
    # Greatest target-free trap. A scheduler must keep *every* outcome
    # of one enabled choice inside. A deadlock stays put.
    targets = {s for s in p.rows if p.predicate(target, s)}
    trap = p.rows.keys() - targets
    while True:
        keep = {s for s in trap if not p.rows[s] or any(c <= trap for c in p.rows[s])}
        if keep == trap:
            break
        trap = keep
    if op == "PositivelyAll":
        return start in trap
    if op == "AlmostSurely":
        # A finite positive-probability route to the trap suffices,
        # but reaching it after success cannot refute eventual delivery.
        return bool(reachable(p, start, targets) & trap)
    raise ValueError("unsupported probability operator")


def refutes(case: dict) -> bool:
    ir, report = case["program"], case["report"]
    name = case["property"]
    require(ir["files"] == [case["spec"]] and ir["model"]["name"] == case["model"],
            "IR identity")
    require(report["version"] == 1 and report["passed"] is False and
            report["model"] == case["model"] and report["spec"] == case["spec"] and
            report["outcome"] == {"kind": "property", "name": name}, "report identity")
    props = unique(((q["name"], q) for q in ir["model"]["properties"]), "IR properties")
    require(name in props and name not in report["unchecked"] and not props[name]["locals"],
            "missing, unchecked or open property")
    formula = props[name]["formula"]
    p = Program(ir)
    trace = []
    for row in report["trace"]:
        state = p.states.get(state_key(row["state"]))
        require(state is not None, "unreachable state")
        trace.append(state)
    require(trace and trace[0] in p.initial, "not initial")
    require(all(t in p.edges(s) for s, t in zip(trace, trace[1:])), "illegal edge")
    if p.model["fairness"]:
        match formula:
            case {"Branch": {"Paths": [{"PossiblyFair": None}, _]}}:
                pass
            case _:
                raise ValueError("unsupported fairness")
    kind = report.get("trace_kind")
    if "back_to" in report:
        i = report["back_to"]
        require(kind is None and type(i) is int and 0 <= i < len(trace), "bad loop")
        require(trace[i] in p.edges(trace[-1]), "illegal closure")
        match formula:
            case {"Branch": {"Paths": [{"Inevitably": None}, {"State": target}]}}:
                require(len(set(trace[i:])) > 1, "non-progressing loop")
                return not any(p.predicate(target, s) for s in trace)
        raise ValueError("unsupported loop")
    require("back_step" not in report, "dangling back step")
    match formula, kind:
        case {"Always": {"Past": history}}, None:
            return past_fails(p, history, trace)
        case {"Branch": branch}, "branching_prefix":
            require(all(s != t for s, t in zip(trace, trace[1:])), "non-progressing prefix")
            if "PossiblyFair" in branch["Paths"][0]:
                require(len(trace) == 1, "expected initial diagnostic")
            return branch_fails(p, branch, trace[-1])
        case {"Probability": [op, target]}, "probability_initial":
            require(len(trace) == 1, "expected initial diagnostic")
            return probability_fails(p, op, target, trace[0])
    raise ValueError("unsupported formula or witness kind")
