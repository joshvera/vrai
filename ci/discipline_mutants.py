#!/usr/bin/env python3
"""IR mutants the Lean discipline check must refuse (formal/Discipline).

The Rust front end refuses these programs before any IR exists, so each mutant is made on the
exported IR of a model that passes: `State::pass` of the token ring (an operation with a
result, then a match that yields), `State::tm_commit` of two-phase commit (an operation
without a result), and `State::write` / `State::init` of the keyed log (an operation at a key
of a `Map<K, H>` carrier, and the carrier filled from the constructor's handler), and
`State::write` / `State::deliver` / `State::init` of the replicated log (two carrier fields, one
of them per key, and an operation on an instance after an operation on the other field), and
`State::bump_left` / `State::bump_right` / `State::init` of the two counters (three carrier fields
of one interface), and `State::left_publish` of Leo's dual pipeline (a read, `fn is_ready(&self)`,
in a condition before an operation). Each mutant breaks one rule. The checker must refuse
the mutated action for that reason and may also refuse `next` when it inlines that action.
The unmutated program is the control and must be accepted.

usage: discipline_mutants.py DISCIPLINE_BIN IR_DIR WORK_DIR
"""
import copy
import json
import os
import subprocess
import sys


def expr(kind, ty=0):
    return {"kind": kind, "span": {"file": 0, "lo": 0, "hi": 0}, "ty": ty}


def find_action(p, name):
    for i, a in enumerate(p["actions"]):
        if a["name"] == name:
            return i, a
    raise SystemExit(f"no action {name}")


def state_ty(p):
    for i, t in enumerate(p["tys"]):
        if t == {"Def": p["state"]}:
            return i
    raise SystemExit("no state type id")


def carrier(p, op_action):
    """The carrier field index: the one state field of the receiver's type."""
    recv_ty = p["actions"][op_action]["locals"][0]["ty"]
    fields = p["types"][p["state"]]["kind"]["Struct"]
    return [i for i, f in enumerate(fields) if f["ty"] == recv_ty][0]


def first(step, tag):
    """The first step of kind `tag` along `then` / first branches."""
    while True:
        if isinstance(step, str):
            return None
        (k, v), = step.items()
        if k == tag:
            return step
        if k in ("Let", "Bind", "OneOf"):
            step = v["then"]
        elif k == "If":
            step = v["then"]
        elif k == "Match":
            step = v["arms"][0][1]
        elif k == "Any":
            step = v[0]
        else:
            return None


def mutants_ring(p):
    """Token ring `pass`: if has[n] { bind (net, sent) = send(self.net, ..); match sent {..} }."""
    i, a = find_action(p, "State::pass")
    bind = first(a["body"], "Bind")["Bind"]
    op = bind["action"]
    cf = carrier(p, op)
    sty = state_ty(p)
    out = {}

    # Linearity: a second operation on self.net, which the first consumed.
    m = copy.deepcopy(p)
    b = first(m["actions"][i]["body"], "Bind")["Bind"]
    again = copy.deepcopy(b)
    again["then"] = b["then"]
    b["then"] = {"Bind": dict(again, local=b["local"])}
    out["op-twice"] = (m, "State::pass")

    # Linearity: yield the state without putting the new handler back (drop the carrier update).
    m = copy.deepcopy(p)
    y = first(m["actions"][i]["body"], "Yield")["Yield"]
    ups = y["kind"]["Update"]["updates"]
    y["kind"]["Update"]["updates"] = [u for u in ups if u[0] != [{"Field": cf}]]
    out["stale-yield"] = (m, "State::pass")

    # Commit: a require (if .. else stop) after the operation.
    m = copy.deepcopy(p)
    mt = first(m["actions"][i]["body"], "Match")
    inner = copy.deepcopy(mt)
    mt.clear()
    mt["If"] = {"cond": expr({"Bool": True}), "then": inner, "otherwise": "Stop"}
    out["guard-after-op"] = (m, "State::pass")

    # Commit: a one_of over a domain after the operation.
    m = copy.deepcopy(p)
    mt = first(m["actions"][i]["body"], "Match")
    inner = copy.deepcopy(mt)
    mt.clear()
    mt["OneOf"] = {"local": 1, "domain": {"Set": expr({"Set": []})}, "then": inner}
    out["one-of-after-op"] = (m, "State::pass")

    # Opacity: a condition that reads the handler (self.net == self.net).
    m = copy.deepcopy(p)
    body = m["actions"][i]["body"]
    netty = p["actions"][op]["locals"][0]["ty"]
    rd = expr({"Field": [expr({"Local": 0}, sty), cf]}, netty)
    body["If"]["cond"] = expr({"Binary": ["Eq", rd, copy.deepcopy(rd)]})
    out["read-handler"] = (m, "State::pass")

    # Opacity: pass the handler to the operation as data.
    m = copy.deepcopy(p)
    b = first(m["actions"][i]["body"], "Bind")["Bind"]
    b["args"][2] = copy.deepcopy(b["args"][0])
    out["handler-as-argument"] = (m, "State::pass")

    # Opacity: yield a state built with the handler taken from a field read.
    m = copy.deepcopy(p)
    y = first(m["actions"][i]["body"], "Yield")["Yield"]
    for u in y["kind"]["Update"]["updates"]:
        if u[0] == [{"Field": cf}]:
            u[1] = expr({"Field": [expr({"Local": 0}, sty), cf]}, netty)
    out["carrier-from-expression"] = (m, "State::pass")
    # Coverage: `next` reads the handler, and an unreachable action on the handler binds `next`
    # (which once made `next` a handler action and skipped it).
    m = copy.deepcopy(p)
    ni, nxt = find_action(m, "State::next")
    viol = expr({"Binary": ["Eq", rd, copy.deepcopy(rd)]})
    nxt["body"] = {"If": {"cond": viol, "then": nxt["body"], "otherwise": copy.deepcopy(nxt["body"])}}
    span = {"file": 0, "lo": 0, "hi": 0}
    m["actions"].append({"name": "Lossy::dead", "params": 1, "span": span,
        "locals": [{"name": "h", "ty": netty, "span": span}, {"name": "s", "ty": sty, "span": span}],
        "body": {"Bind": {"local": 1, "action": ni, "args": [expr({"Local": 1}, sty)], "then": "Stop"}}})
    out["next-bound-by-handler"] = (m, "State::next")

    # Coverage: `next`'s self retyped (the evaluator is untyped): refused, not skipped.
    m = copy.deepcopy(p)
    ni, nxt = find_action(m, "State::next")
    nxt["locals"][0]["ty"] = 1
    out["next-retyped"] = (m, "State::next")
    return out


def mutants_layout(p):
    """Models that must fall outside the calculus, with the exact reason."""
    out = {}
    m = copy.deepcopy(p)
    for a in m["actions"]:
        a.pop("op", None)
    out["no-op-marks"] = (m, "no interface operations")
    m = copy.deepcopy(p)
    i, a = find_action(m, "State::pass")
    bind = first(a["body"], "Bind")["Bind"]
    m["actions"][bind["action"]]["op"]["res"] = p["actions"][bind["action"]]["locals"][0]["ty"]
    out["result-holds-handler"] = (m, "an operation whose result can hold a handler")
    return out


def mutants_two_phase(p):
    """Two-phase `tm_commit`: if .. { bind msgs = send(self.msgs, Commit); yield {..self, msgs} }."""
    i, a = find_action(p, "State::tm_commit")
    out = {}
    # Linearity: the operation's handler is used twice (sent on again, then yielded).
    m = copy.deepcopy(p)
    b = first(m["actions"][i]["body"], "Bind")["Bind"]
    again = copy.deepcopy(b)
    again["local"] = b["local"]
    again["args"][0] = expr({"Local": b["local"]}, p["actions"][b["action"]]["locals"][0]["ty"])
    again["then"] = b["then"]
    second = copy.deepcopy(again)
    second["then"] = b["then"]
    b["then"] = {"Bind": second}
    # The second send binds a fresh name, so the yield still names the first handler.
    nl = len(m["actions"][i]["locals"])
    m["actions"][i]["locals"].append(dict(m["actions"][i]["locals"][b["local"]]))
    second["local"] = nl
    out["handler-reused"] = (m, "State::tm_commit")
    return out


def mutants_keyed(p):
    """Keyed log, carrier `Map<K, Log>`: `write` binds `append(self.logs[k], ..)` and yields
    `{..self, logs[k]: h}`; `init` yields `logs: {x -> h for x: K}`."""
    i, a = find_action(p, "State::write")
    b0 = first(a["body"], "Bind")["Bind"]
    cf = b0["args"][0]["kind"]["Index"][0]["kind"]["Field"][1]
    out = {}

    # Linearity: a second operation at the key, on the map the first consumed.
    m = copy.deepcopy(p)
    b = first(m["actions"][i]["body"], "Bind")["Bind"]
    again = copy.deepcopy(b)
    again["then"] = b["then"]
    b["then"] = {"Bind": dict(again, local=b["local"])}
    out["keyed-op-twice"] = (m, "State::write")

    # Linearity: yield without putting the instance back at the key.
    m = copy.deepcopy(p)
    y = first(m["actions"][i]["body"], "Yield")["Yield"]
    ups = y["kind"]["Update"]["updates"]
    y["kind"]["Update"]["updates"] = [u for u in ups if u[0][0] != {"Field": cf}]
    out["keyed-stale-yield"] = (m, "State::write")

    # The instance put back at a key other than the operation's (an expression, not its key).
    m = copy.deepcopy(p)
    y = first(m["actions"][i]["body"], "Yield")["Yield"]
    for u in y["kind"]["Update"]["updates"]:
        if u[0][0] == {"Field": cf}:
            u[0][1] = {"Index": expr({"Int": 0}, u[0][1]["Index"]["ty"])}
    out["keyed-other-key"] = (m, "State::write")

    # Opacity: the key read from the handler map (`self.logs[self.logs[k]]` is not a key local).
    m = copy.deepcopy(p)
    b = first(m["actions"][i]["body"], "Bind")["Bind"]
    idx = b["args"][0]["kind"]["Index"]
    idx[1] = copy.deepcopy(b["args"][0])
    out["keyed-key-reads-handler"] = (m, "State::write")

    # The carrier filled from data, not from the constructor's handler.
    m = copy.deepcopy(p)
    j, a = find_action(m, "State::init")
    y = first(a["body"], "Yield")["Yield"]
    mo = y["kind"]["Struct"][1][cf]["kind"]["MapOf"]
    mo["value"] = expr({"Int": 0}, 1)
    out["fill-from-data"] = (m, "State::init")

    # `bump` chains two operations at the key: the second runs on the instance the first
    # returned (a local), and the yield puts its result back.
    i, a = find_action(p, "State::bump")
    b1 = first(a["body"], "Bind")["Bind"]
    b2 = first(b1["then"], "Bind")["Bind"]
    inst = b2["args"][0]["kind"]["Local"]

    # Linearity: a third operation on the first instance, which the second consumed.
    m = copy.deepcopy(p)
    b = first(first(m["actions"][i]["body"], "Bind")["Bind"]["then"], "Bind")["Bind"]
    again = copy.deepcopy(b)
    again["then"] = b["then"]
    b["then"] = {"Bind": dict(again, local=b["local"])}
    out["keyed-chain-twice"] = (m, "State::bump")

    # Linearity: the first instance put back, not the second's result.
    m = copy.deepcopy(p)
    y = first(m["actions"][i]["body"], "Yield")["Yield"]
    for u in y["kind"]["Update"]["updates"]:
        if u[0][0] == {"Field": cf}:
            u[1]["kind"] = {"Local": inst}
    out["keyed-chain-stale"] = (m, "State::bump")
    return out


def mutants_multi(p):
    """Replicated log, two carrier fields: `net: Net` and `disk: Map<Node, Disk>`. `write`
    binds `save(self.disk[p], v)` then `send(self.net, ..)` and puts both back; `deliver`
    binds `recv(self.net)`, then `save(self.disk[b], v)`, then `send(n, ..)` on the instance
    `recv` returned, and puts the last back."""
    i, a = find_action(p, "State::write")
    b1 = first(a["body"], "Bind")["Bind"]
    b2 = first(b1["then"], "Bind")["Bind"]
    disk = b1["args"][0]["kind"]["Index"][0]["kind"]["Field"][1]
    net = b2["args"][0]["kind"]["Field"][1]
    sty = state_ty(p)
    netty = b2["args"][0]["ty"]
    out = {}

    # Linearity: a second operation on self.disk[p], which the first consumed.
    m = copy.deepcopy(p)
    b = first(m["actions"][i]["body"], "Bind")["Bind"]
    again = copy.deepcopy(b)
    again["then"] = b["then"]
    b["then"] = {"Bind": dict(again, local=b["local"])}
    out["multi-op-twice"] = (m, "State::write")

    # Linearity: the network the operation took is not put back.
    m = copy.deepcopy(p)
    y = first(m["actions"][i]["body"], "Yield")["Yield"]
    ups = y["kind"]["Update"]["updates"]
    y["kind"]["Update"]["updates"] = [u for u in ups if u[0] != [{"Field": net}]]
    out["multi-not-put-back"] = (m, "State::write")

    # The network's instance put into the disk field, at the key.
    m = copy.deepcopy(p)
    y = first(m["actions"][i]["body"], "Yield")["Yield"]
    netl = [u for u in y["kind"]["Update"]["updates"] if u[0] == [{"Field": net}]][0][1]
    for u in y["kind"]["Update"]["updates"]:
        if u[0][0] == {"Field": disk}:
            u[1] = copy.deepcopy(netl)
    out["multi-wrong-field"] = (m, "State::write")

    # Opacity: a condition that reads the other carrier field (self.net == self.net).
    m = copy.deepcopy(p)
    body = first(m["actions"][i]["body"], "If")
    rd = expr({"Field": [expr({"Local": 0}, sty), net]}, netty)
    body["If"]["cond"] = expr({"Binary": ["Eq", rd, copy.deepcopy(rd)]})
    out["multi-read-other-carrier"] = (m, "State::write")

    # `deliver`: recv on self.net, save on self.disk[b], send on the instance recv returned.
    i, a = find_action(p, "State::deliver")
    r = first(a["body"], "Bind")["Bind"]

    def deliver_send(body):
        arm = body["Bind"]["then"]
        mt = first(arm, "Match")["Match"]
        sv = mt["arms"][0][1]["If"]["then"]["Bind"]
        return sv, sv["then"]["Bind"]

    # Linearity: the send on self.net, which recv consumed, not on recv's instance.
    m = copy.deepcopy(p)
    _, snd = deliver_send(m["actions"][i]["body"])
    snd["args"][0] = copy.deepcopy(r["args"][0])
    out["multi-stale-receiver"] = (m, "State::deliver")

    # Linearity: recv's instance put back, not send's.
    m = copy.deepcopy(p)
    _, snd = deliver_send(m["actions"][i]["body"])
    y = first(snd["then"], "Yield")["Yield"]
    for u in y["kind"]["Update"]["updates"]:
        if u[0] == [{"Field": net}]:
            u[1] = copy.deepcopy(snd["args"][0])
    out["multi-old-instance"] = (m, "State::deliver")

    # A constructor twice in init.
    m = copy.deepcopy(p)
    j, a = find_action(m, "State::init")
    b = first(a["body"], "Bind")["Bind"]
    again = copy.deepcopy(b)
    again["then"] = b["then"]
    b["then"] = {"Bind": again}
    out["multi-ctor-twice"] = (m, "State::init")
    return out


def mutants_same(p):
    """Two counters, three carrier fields of one interface: `left`, `right: Counter` and
    `cells: Map<Node, Counter>`, made by one constructor three times. `bump_left` binds
    `add(self.left, by)` and puts it back; `bump_right` binds `add(self.right, by)`, then `add`
    on the instance that returned, and puts the second back."""
    fields = [f["name"] for f in p["types"][p["state"]]["kind"]["Struct"]]
    left, right = fields.index("left"), fields.index("right")
    out = {}

    # The left instance put back into `right`.
    m = copy.deepcopy(p)
    i, a = find_action(m, "State::bump_left")
    y = first(a["body"], "Yield")["Yield"]
    for u in y["kind"]["Update"]["updates"]:
        if u[0] == [{"Field": left}]:
            u[0] = [{"Field": right}]
    out["same-wrong-field"] = (m, "State::bump_left")

    # The second operation on `self.left`, a field of the same interface the step never took.
    m = copy.deepcopy(p)
    i, a = find_action(m, "State::bump_right")
    b1 = first(a["body"], "Bind")["Bind"]
    b2 = first(b1["then"], "Bind")["Bind"]
    recv = copy.deepcopy(b1["args"][0])
    recv["kind"]["Field"][1] = left
    b2["args"][0] = recv
    out["same-other-field"] = (m, "State::bump_right")

    # The second operation on `self.right` again, which the first consumed.
    m = copy.deepcopy(p)
    i, a = find_action(m, "State::bump_right")
    b1 = first(a["body"], "Bind")["Bind"]
    b2 = first(b1["then"], "Bind")["Bind"]
    b2["args"][0] = copy.deepcopy(b1["args"][0])
    out["same-stale-receiver"] = (m, "State::bump_right")

    # One constructor too few: `right` is never made.
    m = copy.deepcopy(p)
    j, a = find_action(m, "State::init")
    b = first(a["body"], "Bind")["Bind"]
    b.update(b["then"]["Bind"] | {"local": b["local"]})
    out["same-ctor-missing"] = (m, "State::init")
    return out


def mutants_read(p):
    """Leo's dual pipeline, two carrier fields of one trait with a read: `left_publish` is
    `if is_ready(self.left) { bind left = reset(self.left); yield .. }`, a read
    (`fn is_ready(&self)`) in the condition, then an operation."""
    out = {}

    def publish(m):
        i, a = find_action(m, "State::left_publish")
        return a["body"]["If"]

    # A read of `self.left` after `reset` consumed it.
    m = copy.deepcopy(p)
    f = publish(m)
    b = f["then"]["Bind"]
    b["then"] = {"If": {"cond": copy.deepcopy(f["cond"]), "then": b["then"], "otherwise": "Stop"}}
    out["read-stale-receiver"] = (m, "State::left_publish")

    # A read is no commit point, but an operation still is: `reset(self.left)` first, then the
    # read of `self.right` guards the yield (its `else` stops after the operation).
    m = copy.deepcopy(p)
    f = publish(m)
    b = f["then"]["Bind"]
    cond = copy.deepcopy(f["cond"])
    cond["kind"]["Call"][1][0]["kind"]["Field"][1] = 1
    i, a = find_action(m, "State::left_publish")
    b["then"] = {"If": {"cond": cond, "then": b["then"], "otherwise": "Stop"}}
    a["body"] = {"Bind": b}
    out["read-guard-after-op"] = (m, "State::left_publish")

    # A handler passed to a read as a further argument.
    m = copy.deepcopy(p)
    f = publish(m)
    extra = copy.deepcopy(f["cond"]["kind"]["Call"][1][0])
    extra["kind"]["Field"][1] = 1
    f["cond"]["kind"]["Call"][1].append(extra)
    out["read-handler-argument"] = (m, "State::left_publish")
    return out


def mutants_order(p):
    """`init_order`: two_counters with its init out of field order. The constructors make `c`,
    `b`, `a`; `a2` is what `add` on `a` returns; the literal is `cells: {k -> c}, right: a2,
    left: b`. A call makes the field the literal puts its instance into (`Step.want`); these
    literals are still refused."""
    fields = [f["name"] for f in p["types"][p["state"]]["kind"]["Struct"]]
    left, right = fields.index("left"), fields.index("right")
    out = {}

    def literal(m):
        _, a = find_action(m, "State::init")
        return first(a["body"], "Yield")["Yield"]["kind"]["Struct"][1]

    # One instance in two fields: `right: b` too, so `a2` goes nowhere.
    m = copy.deepcopy(p)
    fs = literal(m)
    fs[right] = copy.deepcopy(fs[left])
    out["order-one-instance-twice"] = (m, "State::init")

    # `right: a`, the instance the operation consumed, in place of the `a2` it returned.
    m = copy.deepcopy(p)
    _, a = find_action(m, "State::init")
    op = first(a["body"], "Bind")["Bind"]
    while not op["args"]:
        op = first(op["then"], "Bind")["Bind"]
    fs = literal(m)
    fs[right] = copy.deepcopy(op["args"][0])
    out["order-consumed-instance"] = (m, "State::init")
    return out


def run(binary, path):
    r = subprocess.run([binary, path], capture_output=True, text=True)
    if r.returncode not in (0, 1):
        raise SystemExit(f"{path}: {r.stderr}")
    return json.loads(r.stdout.strip().splitlines()[-1])


# A refusal for another rule can mask a regression in the rule under test.
# `next` may inline the action. In that case it must fail for the same reason.
ACTION_REASONS = {
    "op-twice": "an operation on a handler that an earlier operation consumed",
    "stale-yield": "the term is not well typed (WT)",
    "guard-after-op": "the term is not committed (SCommittedR)",
    "one-of-after-op": "the term is not committed (SCommittedR)",
    "read-handler": "a condition reads a handler",
    "handler-as-argument": "an operation argument reads a handler",
    "carrier-from-expression": "a yield that puts an expression in the carrier field",
    "next-bound-by-handler": "a condition reads a handler",
    "next-retyped": "not an action of the state",
    "handler-reused": "the term is not well typed (WT)",
    "keyed-op-twice": "an operation on a handler that an earlier operation consumed",
    "keyed-stale-yield": "the term is not well typed (WT)",
    "keyed-other-key": "a yield that puts an expression back at a key that is not a local",
    "keyed-key-reads-handler": "an operation at a key that is not a local, or in a value that is not a state",
    "fill-from-data": "a per-key carrier filled with an expression that is not a local",
    "keyed-chain-twice": "an operation on an instance that an earlier operation consumed",
    "keyed-chain-stale": "the term is not well typed (WT)",
    "multi-op-twice": "an operation on a carrier field that an earlier operation consumed",
    "multi-not-put-back": "a yield that does not put back a carrier field an operation took",
    "multi-wrong-field": "a yield that puts a value back at a key that is not the instance an operation at that key returned",
    "multi-read-other-carrier": "a condition reads a handler",
    "multi-stale-receiver": "an operation on a carrier field that an earlier operation consumed",
    "multi-old-instance": "a yield that puts back an instance a later operation consumed",
    "multi-ctor-twice": "a constructor that is not one of a row of constructors, one per carrier field",
    "same-wrong-field": "a yield that puts an instance into another carrier field",
    "same-other-field": "a yield that puts an instance into another carrier field",
    "same-stale-receiver": "an operation on a carrier field that an earlier operation consumed",
    "same-ctor-missing": "a constructor that is not one of a row of constructors, one per carrier field",
    "order-one-instance-twice": "a yield that puts an instance into another carrier field",
    "order-consumed-instance": "a yield that puts back an instance a later operation consumed",
    "read-stale-receiver": "an operation on a carrier field that an earlier operation consumed",
    "read-guard-after-op": "the term is not committed (SCommittedR)",
    "read-handler-argument": "a read argument reads a handler",
}


def matches_refusal(name: str, action: str, refused: dict[str, str]) -> bool:
    expected = ACTION_REASONS[name]
    return (action in refused and set(refused) <= {action, "State::next"}
            and all(why == expected for why in refused.values()))


def main():
    binary, ir_dir, work = sys.argv[1:4]
    os.makedirs(work, exist_ok=True)
    cases = []
    ring = json.load(open(os.path.join(ir_dir, "examples_effects_token_ring__lossy.json")))
    cases.append(("control-ring", ring, None))
    cases += [(k, m, a) for k, (m, a) in mutants_ring(ring).items()]
    tp = json.load(open(os.path.join(ir_dir, "bench_effects_two_phase__three_rms.json")))
    layouts = mutants_layout(ring)
    cases.append(("control-two-phase", tp, None))
    cases += [(k, m, a) for k, (m, a) in mutants_two_phase(tp).items()]
    kl = json.load(open(os.path.join(ir_dir, "examples_effects_keyed_log__mem.json")))
    cases.append(("control-keyed", kl, None))
    cases += [(k, m, a) for k, (m, a) in mutants_keyed(kl).items()]
    rl = json.load(open(os.path.join(ir_dir, "bench_effects_replicated_log__reliable_durable.json")))
    cases.append(("control-multi", rl, None))
    cases += [(k, m, a) for k, (m, a) in mutants_multi(rl).items()]
    tc = json.load(open(os.path.join(ir_dir, "examples_effects_two_counters__m.json")))
    cases.append(("control-same", tc, None))
    cases += [(k, m, a) for k, (m, a) in mutants_same(tc).items()]
    io = json.load(open(os.path.join(ir_dir, "examples_effects_init_order__m.json")))
    cases.append(("control-order", io, None))
    cases += [(k, m, a) for k, (m, a) in mutants_order(io).items()]
    du = json.load(open(os.path.join(ir_dir, "bench_traits_dual_pipeline_traits__dual_8.json")))
    cases.append(("control-read", du, None))
    cases += [(k, m, a) for k, (m, a) in mutants_read(du).items()]
    names = [name for name, _, action in cases if action is not None]
    if sorted(names) != sorted(ACTION_REASONS):
        raise SystemExit(f"mutant names changed: {names}")
    bad = 0
    for name, (prog, why) in layouts.items():
        path = os.path.join(work, f"{name}.json")
        json.dump(prog, open(path, "w"))
        got = run(binary, path).get("layout", "")
        ok = got == why
        print(f"ok   {name}: outside: {got}" if ok
              else f"FAIL {name}: expected layout {why!r}, got {got!r}")
        bad += not ok
    for name, prog, action in cases:
        path = os.path.join(work, f"{name}.json")
        json.dump(prog, open(path, "w"))
        v = run(binary, path)["verdicts"]
        refused = {n: x["why"] for n, x in v.items() if not x["ok"]}
        if action is None:
            ok = not refused
            print(f"{'ok  ' if ok else 'FAIL'} {name}: accepted {len(v)}/{len(v)}" if ok
                  else f"FAIL {name}: refused {refused}")
        else:
            ok = matches_refusal(name, action, refused)
            print(f"ok   {name}: refused {action}: {refused[action]}" if ok
                  else f"FAIL {name}: expected {action} refusal {ACTION_REASONS[name]!r}, got {refused}")
        bad += not ok
    total = len(cases) + len(layouts)
    print(f"{total - bad}/{total} as expected")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
