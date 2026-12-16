"""Small executable fragment of checked Spock IR for experimental F0023 replay.

Trust the same front end as the report, but neither the VM nor search. Values
are flat state records, nullary tags, Booleans and checked signed integers.
A row lists the scheduler's alternatives. Each alternative is one complete
positive support, including self-loops. Never flatten a draw into alternatives.
"""
from collections.abc import Iterator
import json

from props import require

Scalar = int | bool | str
State = tuple[Scalar, ...]
Value = State | Scalar
Env = dict[int, Value]
Support = frozenset[State]


def state_key(record: dict) -> str:
    # Python equality alone would let a JSON true replay as the integer 1.
    return json.dumps(record, sort_keys=True)


class Program:
    def __init__(self, ir: dict):
        self.ir = ir
        self.model = m = ir["model"]
        require(set(ir) == {"files", "tys", "types", "consts", "fns", "actions", "state", "model"},
                "unsupported program extensions")
        require(set(m) == {"name", "init", "next", "properties", "fairness", "deadlock", "span",
                           "assumptions", "invariants", "step_properties", "constraints",
                           "step_constraints", "symmetry", "view"} and m["view"] is None and
                all(m[k] == [] for k in ("assumptions", "invariants", "step_properties",
                                          "constraints", "step_constraints", "symmetry")),
                "unsupported model settings")
        fields = ir["types"][ir["state"]]["kind"]["Struct"]
        self.names = [f["name"] for f in fields]
        for f in fields:
            match ir["tys"][f["ty"]]:
                case "Bool" | "Int":
                    pass
                case {"Def": i} if all(not tag["fields"] for tag in ir["types"][i]["kind"]["Variant"]):
                    pass
                case _:
                    raise ValueError("unsupported state layout")
        self.initial = self.successors(m["init"], [])
        require(self.initial, "empty initialization")
        self.rows: dict[State, list[Support]] = {}
        pending = set(self.initial)
        while pending:
            state = pending.pop()
            require(len(self.rows) < 64, "replay state limit")
            choices = list(self.action(m["next"], [state]))
            require(choices or not m["deadlock"], "unexpected deadlock")
            self.rows[state] = choices
            pending.update(self.edges(state) - self.rows.keys())
        self.states = {state_key(dict(zip(self.names, s, strict=True))): s for s in self.rows}

    def edges(self, state: State) -> set[State]:
        return set().union(*self.rows[state])

    def predicate(self, index: int, state: State) -> bool:
        fn = self.ir["fns"][index]
        require(fn["params"] == 1, "expected a state predicate")
        result = self.expr(fn["body"], {0: state})
        require(type(result) is bool, "non-Boolean predicate")
        return result

    def expr(self, expr: dict, env: Env) -> Value:
        def ev(child: dict) -> Value:
            return self.expr(child, env)

        match expr["kind"]:
            case {"Bool": value} | {"Int": value}:
                return value
            case {"Local": i}:
                return env[i]
            case {"Const": i}:
                return self.expr(self.ir["consts"][i]["value"], {})
            case {"Ctor": [ty, index, []]}:
                return self.ir["types"][ty]["kind"]["Variant"][index]["name"]
            case {"Struct": [ty, fields]} if ty == self.ir["state"]:
                return tuple(map(ev, fields))
            case {"Field": [record, i]}:
                return ev(record)[i]
            case {"Update": {"base": base, "updates": updates}}:
                fields = list(ev(base))
                for path, value in updates:
                    [field] = path
                    fields[field["Field"]] = ev(value)
                return tuple(fields)
            case {"Call": [fn, args]}:
                return self.expr(self.ir["fns"][fn]["body"], dict(enumerate(map(ev, args))))
            case {"If": {"cond": c, "then": yes, "otherwise": no}}:
                return ev(yes if ev(c) else no)
            case {"Unary": ["Not", a]}:
                return not ev(a)
            case {"Binary": ["And", a, b]}:
                return ev(a) and ev(b)
            case {"Binary": ["Or", a, b]}:
                return ev(a) or ev(b)
            case {"Binary": ["Eq", a, b]}:
                return ev(a) == ev(b)
            case {"Binary": ["Ne", a, b]}:
                return ev(a) != ev(b)
            case {"Binary": ["Lt", a, b]}:
                return ev(a) < ev(b)
            case {"Binary": ["Add", a, b]}:
                value = ev(a) + ev(b)
                require(-(2**63) <= value < 2**63, "integer overflow")
                return value
        raise ValueError(f"unsupported expression at {expr['span']}")

    def action(self, index: int, args: list[Value]) -> Iterator[Support]:
        action = self.ir["actions"][index]
        require(len(args) == action["params"], "action arity")
        yield from self.step(action["body"], dict(enumerate(args)))

    def successors(self, index: int, args: list[Value]) -> set[State]:
        return set().union(*self.action(index, args))

    def step(self, step: dict | str, env: Env) -> Iterator[Support]:
        match step:
            case "Stop":
                return
            case {"Yield": expr}:
                yield frozenset([self.expr(expr, env)])
            case {"Any": arms}:
                for arm in arms:
                    yield from self.step(arm, env)
            case {"If": {"cond": c, "then": yes, "otherwise": no}}:
                yield from self.step(yes if self.expr(c, env) else no, env)
            case {"Match": {"scrutinee": expr, "arms": arms}}:
                value = self.expr(expr, env)
                for pattern, arm in arms:
                    if pattern == "Wild" or value == self.expr({"kind": pattern}, {}):
                        yield from self.step(arm, env)
                        return
                raise ValueError("non-exhaustive match")
            case {"Bind": {"action": act, "args": args, "local": i,
                           "then": {"Yield": {"kind": {"Local": j}}}}} if i == j:
                yield from self.action(act, [self.expr(a, env) for a in args])
            case {"Random": {"local": i, "domain": {"Set": {"kind": {"Set": draws}}},
                             "outcome": expr}}:
                if draws:
                    yield frozenset(self.expr(expr, env | {i: self.expr(d, env)}) for d in draws)
            case _:
                raise ValueError("unsupported action")
