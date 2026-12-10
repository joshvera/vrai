#!/usr/bin/env python3
"""The engine's random walks against the Lean evaluator (formal/SpockIR, formal/Cert).

usage: walkdiff.py LEAN_EXE IR_DIR WALK_DIR WORK_DIR [--timeout S] [--only SUBSTR]
                   [--base] [--min-agree N] [--min-models DIM=N,...]
                   [--mutants N [--min-caught N] | --seeded]

LEAN_EXE is `spockwalk` (formal/Cert/WalkMain.lean); with --base it is `spockir`
(formal/SpockIR), which answers the model's part alone.

For every model with both an IR file (tools/spock/ir_dump.rs) and a walk file
(tools/spock/walk_dump.rs), runs the Lean side and compares, state by state. Values are
compared as each side wrote them: a set or map whose elements are in another order on the
two sides is a disagreement (`*_order`), not a match.

The model (every model):
  init       the walk's first state is one of Lean's initial states (Lean answers the
             membership: the list can be long);
  step       each next state of the walk is one of Lean's successors of the state before;
  error      Lean errs (undefined) exactly where the engine's walk ended in an error;
  invariant  Lean's invariant values against the walk going on or stopping;
  moves      Lean's number of successors that change the state equals the engine's offered
             moves (the engine's count is per action).
What a certificate reads (walks with the engine's probe), each a dimension of the report:
  succset    the engine's successors without the state itself are, as a set, Lean's
             (`World.succL`: the self-loops removed);
  succorder  and in the same order of first occurrence;
  canonical  the engine's state is, as written, the value Lean decodes it to, and no value
             Lean wrote is out of canonical form (`Val.canonical`);
  map        per refinement, the engine's image of each walk state is Lean's (`callFn` on
             the mapping);
  specinit   per refinement, the image of the walk's first state is a spec initial state
             (the engine checked it, or there would be no walk);
  specstep   per refinement, each step's images are a spec step or equal (the engine
             checked it, or the walk stopped there on the refinement's step property);
  instances  per refinement and for the model, the fairness instances: condition, binders,
             arguments, in order;
  strong     and each instance's strong flag;
  enabled    per instance and state, `<a>` enabled (Lean: `World.enabledB`, by full
             enumeration);
  taken      per instance, state and successor, the step is an `<a>` step (`World.angleB`);
  view       per instance with a `changes`, its view of the state.
Not gating, reported under OTHER: `scramble_*` (what the Lean evaluator answers from a state
whose sets and maps are reversed, against its answer from the canonical state).

Lean `limit` and `unsupported` answers are inconclusive. A walk with the engine's probe that
Lean leaves unanswered (no `spec`/`helpers` in its first line, no `refs`/`helpers` at a
state, or lists of another length than the model's refinements and instances) is a
disagreement (`probe_*`), not a skipped comparison; with --base Lean answers no probe and
none is compared.

Writes WORK_DIR/summary.json, prints one line per model, the totals and the table of
dimensions, and exits 1 if a model disagrees, the Lean side crashes, or the run is below a
floor: no model agrees at all, fewer than --min-agree models agree, or a dimension has fewer
agreeing models than --min-models gives it (so an empty walk directory, or a run in which
every model timed out, fails)."""
import argparse, collections, copy, json, os, subprocess, sys, time

DIMENSIONS = ["init", "step", "error", "invariant", "moves", "succset", "succorder", "canonical",
              "map", "specinit", "specstep", "instances", "strong", "enabled", "taken", "view"]

def canon(v):
    """A value with sets and maps in a fixed order. Used only to tell a difference of order
    from a difference of value: nothing is compared through it."""
    if isinstance(v, dict):
        (k, x), = v.items()
        if k == "Set":
            return {k: sorted((canon(e) for e in x), key=lambda e: json.dumps(e, sort_keys=True))}
        if k == "Map":
            return {k: sorted(([canon(a), canon(b)] for a, b in x), key=lambda e: json.dumps(e[0], sort_keys=True))}
        return {k: canon(x)}
    if isinstance(v, list):
        return [canon(x) for x in v]
    return v

def raw(v):
    """The value as written: lists keep their order (a value's objects have one key)."""
    return json.dumps(v, sort_keys=True)

def ckey(v):
    return json.dumps(canon(v), sort_keys=True)

def is_err(v):
    return isinstance(v, dict) and "error" in v

def lean_kind(v):
    """The kind of a Lean error object; an error building the World has none."""
    e = v["error"]
    return e["kind"] if isinstance(e, dict) else "world"

class Tally:
    """Counts per dimension (agree, disagree, inconclusive), and the kinds of disagreement."""
    def __init__(self):
        self.dim = {d: collections.Counter() for d in DIMENSIONS}
        self.kinds = collections.Counter()
        self.examples = []
        self.other = collections.Counter()

    def agree(self, d):
        self.dim[d]["agree"] += 1

    def inconclusive(self, d, why):
        self.dim[d]["inconclusive"] += 1
        self.other[f"{d}_inconclusive_{why}"] += 1

    def disagree(self, d, kind, detail):
        self.dim[d]["disagree"] += 1
        self.kinds[kind] += 1
        if len(self.examples) < 6:
            self.examples.append({"kind": kind, **detail})

    def values(self, d, engine, lean, detail):
        """Two values, or errors, of one thing."""
        if is_err(lean) and lean_kind(lean) != "undefined":
            return self.inconclusive(d, lean_kind(lean))
        if is_err(engine) and is_err(lean):
            return self.agree(d)
        if is_err(engine) or is_err(lean):
            return self.disagree(d, d + ("_engine_errs" if is_err(engine) else "_lean_errs"),
                                 {**detail, "engine": engine, "lean": lean})
        if raw(engine) == raw(lean):
            return self.agree(d)
        kind = d + ("_order" if ckey(engine) == ckey(lean) else "_differ")
        self.disagree(d, kind, {**detail, "engine": engine, "lean": lean})

def diff_model(exe, ir, walk_file, work, timeout, base=False, lean_edit=None):
    """`lean_edit`, a seeded bug: applied to Lean's parsed lines before the comparison."""
    name = os.path.basename(walk_file)[:-5]
    doc = json.load(open(walk_file))
    prog = json.load(open(ir))
    state_ty = prog["state"]
    out = os.path.join(work, name + ".lean.jsonl")
    cmd = [exe, "walks", ir, walk_file, out] if base else [exe, ir, walk_file, out]
    t0 = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"model": name, "class": "timeout", "secs": timeout}
    secs = round(time.time() - t0, 2)
    if r.returncode != 0 and "unsupported value" in r.stderr:
        return {"model": name, "class": "inconclusive_load", "error": r.stderr.strip()[-200:], "secs": secs}
    if r.returncode != 0:
        return {"model": name, "class": "lean_crash", "stderr": r.stderr[-500:], "secs": secs}
    lines = [json.loads(l) for l in open(out)]
    if lean_edit:
        lean_edit(lines)
    if "load" in lines[0]:
        return {"model": name, "class": "inconclusive_load", "error": lines[0]["load"], "secs": secs}
    walks = doc["walks"]
    if not walks or all(w.get("refused") for w in walks):
        return {"model": name, "class": "refused", "refused": walks[0].get("refused") if walks else None, "secs": secs}
    t = Tally()
    head = lines[0]
    at = {(l["walk"], l["i"]): l for l in lines[1:]}
    if head.get("noncanon"):
        t.disagree("canonical", "lean_noncanonical", {"where": "init", "n": head["noncanon"]})
    refs = prog["model"].get("refinements", [])
    for wi, w in enumerate(walks):
        if w["states"]:
            diff_walk(t, wi, w, head, at, state_ty, refs, base)
    agreeing = sum(c["agree"] for c in t.dim.values())
    cls = "disagree" if t.kinds else ("agree" if agreeing else "inconclusive")
    return {"model": name, "class": cls, "dims": {d: dict(c) for d, c in t.dim.items() if c},
            "kinds": dict(t.kinds), "other": dict(t.other), "examples": t.examples, "secs": secs,
            "refinements": len(refs), "probed": any(w.get("probe") for w in walks)}

def diff_walk(t, wi, w, head, at, state_ty, refs, base=False):
    """`base`: Lean is `spockir`, which answers the model's part and no probe."""
    init = head["init"]
    sv = [{"Struct": [state_ty, s["fields"]]} for s in w["states"]]
    outcome = w.get("outcome") if isinstance(w.get("outcome"), dict) else {}
    engine_error = "Error" in outcome
    violated = outcome.get("PropertyViolated", {}).get("name")
    probe = None if base else w.get("probe")
    first = at.get((wi, 0), {})
    if "error" in init:
        t.inconclusive("init", init["error"]["kind"])
    elif first.get("init"):
        t.agree("init")
    elif first.get("init_cmp"):
        t.disagree("init", "init_order", {"walk": wi, "state": sv[0]})
    else:
        t.disagree("init", "init_missing", {"walk": wi, "state": sv[0]})
    if probe:
        # Lean's first line must answer the probe, for each refinement the IR declares.
        if not (isinstance(head.get("spec"), list) and "helpers" in head
                and len(head["spec"]) == len(probe["spec"]) == len(refs)):
            t.disagree("instances", "probe_head_unanswered",
                       {"walk": wi, "refinements": len(refs), "engine": len(probe["spec"]),
                        "lean": len(head["spec"]) if isinstance(head.get("spec"), list) else None})
            probe = None  # nothing to compare the states' probes against
        else:
            diff_instances(t, wi, probe, head, refs)
    for i, s in enumerate(sv):
        l = at.get((wi, i))
        where = {"walk": wi, "i": i}
        if l is None:
            t.disagree("step", "no_answer", where); continue
        a = l["answer"]
        last = i == len(sv) - 1
        # The engine's state, as it wrote it, is the value Lean holds after decoding it.
        if "state" in l:
            if raw(l["state"]) != raw(s):
                t.disagree("canonical", "state_noncanonical", {**where, "engine": s, "lean": l["state"]})
            elif l.get("noncanon"):
                t.disagree("canonical", "lean_noncanonical", {**where, "n": l["noncanon"]})
            else:
                t.agree("canonical")
        invs = l.get("invariants", [])
        if any(isinstance(x, dict) and x.get("kind") == "undefined" for x in invs):
            t.disagree("invariant", "invariant_error", {**where, "state": s})
        elif any(isinstance(x, dict) for x in invs):
            t.inconclusive("invariant", "lean")
        elif last and w.get("stopped") == "violated":
            if False in invs:
                t.agree("invariant")
            else:
                t.other["violation_not_invariant"] += 1  # a range type or a step property
        elif False in invs:
            t.disagree("invariant", "invariant_false_engine_continued", {**where, "state": s})
        else:
            t.agree("invariant")
        scr = l.get("scramble")
        if scr:
            t.other["scramble_succs_" + scr["succs"]] += 1
            t.other["scramble_invariants_" + ("same" if scr["invariants"] else "differ")] += 1
            for r in scr.get("refs", []):
                if r:
                    t.other["scramble_image_" + ("same" if r["image"] else "differ")] += 1
                    t.other["scramble_enabled_" + ("same" if r["enabled"] else "differ")] += 1
        if "error" in a:
            kind = a["error"]["kind"]
            if kind != "undefined":
                t.inconclusive("error", kind)
            elif last and engine_error:
                t.agree("error")
            else:
                t.disagree("error", "lean_errs_engine_not", {**where, "lean": a["error"], "state": s})
            continue
        succ = [raw(x) for x in a["succs"]]
        sk = raw(s)
        if last and engine_error:
            t.disagree("error", "engine_errs_lean_not", {**where, "outcome": w["outcome"], "state": s})
            continue
        nk = None
        if not last:
            nk = raw(sv[i + 1])
            if nk in succ:
                t.agree("step")
            elif ckey(sv[i + 1]) in {ckey(x) for x in a["succs"]}:
                t.disagree("step", "step_order", {**where, "next": sv[i + 1]})
            else:
                t.disagree("step", "step_missing", {**where, "state": s, "next": sv[i + 1], "lean_n": len(succ)})
        changing = [x for x in succ if x != sk]
        if i < len(w["offered"]):
            moves = sum(n for _, n in w["offered"][i])
            if moves == len(changing):
                t.agree("moves")
            elif moves == len(set(changing)):
                t.agree("moves"); t.other["moves_agree_distinct"] += 1
            else:
                t.disagree("moves", "moves_differ", {**where, "engine": w["offered"][i],
                           "lean": len(changing), "lean_distinct": len(set(changing))})
        elif last and w.get("stopped") == "no_moves" and changing:
            t.disagree("moves", "lean_moves_at_engine_deadend", {**where, "lean_n": len(changing)})
        if probe:
            p = probe["at"][i]
            if not (isinstance(l.get("refs"), list) and isinstance(l.get("helpers"), list)
                    and len(l["refs"]) == len(refs) and "succl" in l):
                t.disagree("succset", "probe_state_unanswered", {**where, "lean_keys": sorted(l)})
            elif not is_err(p["succs"]) and len(p["refs"]) != len(refs):
                t.disagree("map", "probe_refs_count", {**where, "engine": len(p["refs"])})
            else:
                # The step to the walk's last state stopped the walk when it was violated.
                stops = not last and i + 1 == len(sv) - 1 and w.get("stopped") == "violated"
                diff_probe(t, where, p, l, s, succ, state_ty, refs, nk, stops, violated, head)

def inst_key(x):
    return (x["fairness"], raw(x["binders"]), raw(x["args"]))

def diff_instances(t, wi, probe, head, refs):
    """The fairness instances of each refinement's spec and of the model, per walk."""
    pairs = [(f"spec {k}", probe["spec"][k], head["spec"][k]) for k in range(len(refs))]
    pairs.append(("helpers", probe["helpers"], head["helpers"]))
    for which, e, l in pairs:
        where = {"walk": wi, "of": which}
        if is_err(l):
            if is_err(e):
                t.agree("instances")
            else:
                t.inconclusive("instances", "lean")
            continue
        if is_err(e):
            t.disagree("instances", "instances_engine_errs", {**where, "engine": e}); continue
        ek, lk = [inst_key(x) for x in e], [inst_key(x) for x in l]
        if ek == lk:
            t.agree("instances")
            for x, y in zip(e, l):
                if x["strong"] == y["strong"]:
                    t.agree("strong")
                else:
                    t.disagree("strong", "strong_differ", {**where, "instance": x, "lean": y["strong"]})
        elif sorted(ek) == sorted(lk):
            t.disagree("instances", "instances_order", {**where, "engine": e, "lean": l})
        else:
            t.disagree("instances", "instances_differ", {**where, "engine": e, "lean": l})

def diff_probe(t, where, p, l, s, succ, state_ty, refs, nk, stops, violated, head):
    """What a certificate reads at one state: `p` the engine's probe there, `l` Lean's
    line, `succ` Lean's successors as written, `nk` the walk's next state. The step to it
    stopped the walk when `stops`, on the step property `violated` if it names one. `head`
    is Lean's first line: its instance lists are the ones each state must answer for."""
    sk = raw(s)
    es = p["succs"]
    if is_err(es):
        t.disagree("succset", "succs_engine_errs", {**where, "engine": es}); return
    ek = [raw({"Struct": [state_ty, f]}) for _, f in es]
    first = {}
    for j, x in enumerate(succ):
        first.setdefault(x, j)
    # Self-loops removed on both sides: Lean's `succl` is what `World.succL` keeps, and
    # `nonself` the same by the values' encodings. Both must be the successors that are
    # not, as written, the state.
    kept = l["succl"]
    lean_ns = list(dict.fromkeys(succ[j] for j in kept))
    engine_ns = list(dict.fromkeys(x for x in ek if x != sk))
    if len(ek) != len(engine_ns):
        t.other["states_with_self_loops_or_repeats"] += 1
    if not ([j for j, x in enumerate(succ) if x != sk] == l["nonself"] == kept):
        t.disagree("succset", "selfloop_filter_differs", {**where, "nonself": l["nonself"], "succl": kept})
    elif set(lean_ns) == set(engine_ns):
        t.agree("succset")
        if lean_ns == engine_ns:
            t.agree("succorder")
        else:
            t.disagree("succorder", "succorder_differ", {**where, "engine": len(engine_ns)})
    else:
        both = {ckey(json.loads(x)) for x in lean_ns} == {ckey(json.loads(x)) for x in engine_ns}
        t.disagree("succset", "succset_order" if both else "succset_differ",
                   {**where, "engine_only": [json.loads(x) for x in set(engine_ns) - set(lean_ns)][:2],
                    "lean_only": [json.loads(x) for x in set(lean_ns) - set(engine_ns)][:2]})

    def insts(engine, lean, of, listed):
        """`listed`: the instances of Lean's first line, which `diff_instances` compared."""
        if is_err(listed):
            return  # Lean has no instance list: reported under `instances`
        if len(lean) != len(listed):
            # Lean listed instances it does not answer for at this state.
            t.disagree("enabled", "probe_instances_unanswered",
                       {**where, "of": of, "listed": len(listed), "lean": len(lean)})
            return
        if len(engine) != len(lean):
            return  # the instance lists disagree: reported under `instances`
        for n, (e, x) in enumerate(zip(engine, lean)):
            w2 = {**where, "of": of, "instance": n}
            steps = x["steps"]
            if is_err(steps) and lean_kind(steps) != "undefined":
                t.inconclusive("enabled", lean_kind(steps)); continue
            # Lean enumerates every step of the action and the view of each (`instOK`).
            lean_errs = is_err(steps) or not x["total"]
            en = e["enabled"]
            if is_err(en) and lean_errs:
                t.agree("enabled")
            elif is_err(en):
                t.disagree("enabled", "enabled_engine_errs", {**w2, "engine": en, "lean": x["enabled"]})
            elif lean_errs:
                t.disagree("enabled", "enabled_lean_errs", {**w2, "engine": en, "lean": steps})
            elif en == x["enabled"]:
                t.agree("enabled")
            else:
                t.disagree("enabled", "enabled_differ", {**w2, "engine": en, "lean": x["enabled"]})
            if not lean_errs:
                for j, tk in enumerate(e["taken"]):
                    lj = first.get(ek[j])
                    if lj is None:
                        continue  # a successor Lean doesn't have: reported under `succset`
                    if is_err(tk):
                        t.disagree("taken", "taken_engine_errs", {**w2, "succ": j, "engine": tk})
                    elif tk == x["taken"][lj]:
                        t.agree("taken")
                    else:
                        t.disagree("taken", "taken_differ", {**w2, "succ": j, "engine": tk, "lean": x["taken"][lj]})
            if e["view"] is not None or x["view"] is not None:
                t.values("view", e["view"], x["view"], w2)

    insts(p["helpers"], l["helpers"], "helpers", head["helpers"])
    for k, (pr, lr) in enumerate(zip(p["refs"], l["refs"])):  # both of len(refs): the caller checked
        w2 = {**where, "refinement": k}
        if is_err(lr):
            t.inconclusive("map", "world"); continue
        t.values("map", pr["image"], lr["image"], w2)
        if where["i"] == 0:
            # A walk starts at an initial state, which the engine checked against the
            # refinement's initial-states property: the run stops there otherwise.
            if is_err(lr["abs_init"]) or is_err(lr["image"]):
                t.inconclusive("specinit", "lean_error")
            elif lr["init"]:
                t.agree("specinit")
            else:
                t.disagree("specinit", "specinit_differ", {**w2, "image": lr["image"]})
        if nk is not None:
            lj = first.get(nk)
            if lj is None:
                t.inconclusive("specstep", "step_missing")
            elif is_err(lr["abs_next"]) or is_err(lr["image"]):
                t.inconclusive("specstep", "lean_error")
            elif stops and violated != refs[k]["name"]:
                t.inconclusive("specstep", "engine_stopped_elsewhere")
            elif lr["step"][lj] == (not stops):
                t.agree("specstep")
            else:
                t.disagree("specstep", "specstep_differ", {**w2, "engine": not stops, "lean": lr["step"][lj]})
        insts(pr["insts"], lr["insts"], f"spec {k}", head["spec"][k])

SWAPS = [("Add", "Sub"), ("Sub", "Add"), ("Lt", "Le"), ("Le", "Lt"), ("Gt", "Ge"), ("Ge", "Gt"),
         ("And", "Or"), ("Or", "And"), ("Eq", "Ne"), ("Ne", "Eq")]

def mutate(ir_path, out_path, k):
    """The k-th operator of the model's functions and actions swapped for a neighbour (a seeded
    bug on the Lean side), or None if the model has fewer than k+1 swappable operators."""
    prog = json.load(open(ir_path))
    seen = [0]
    done = [None]
    def walk(v):
        if isinstance(v, dict):
            if "Binary" in v and isinstance(v["Binary"], list) and done[0] is None:
                op = v["Binary"][0]
                for a, b in SWAPS:
                    if op == a:
                        if seen[0] == k:
                            v["Binary"][0] = b; done[0] = f"{a}->{b}"
                        seen[0] += 1
                        break
            for x in v.values(): walk(x)
        elif isinstance(v, list):
            for x in v: walk(x)
    walk(prog["actions"]); walk(prog["fns"])
    if done[0] is None:
        return None
    json.dump(prog, open(out_path, "w"))
    return done[0]

# Seeded bugs in what a certificate reads. Each changes, in place, the program Lean will
# read, and returns what it did, or None where the model has no place for it.

def wrong_map(prog):
    """The first Boolean, integer or set that the first refinement's mapping computes,
    changed: negated, plus one, or emptied."""
    refs = prog["model"].get("refinements", [])
    if not refs:
        return None
    tys = prog["tys"]
    def change(e):
        ty = tys[e["ty"]]
        if ty == "Bool":
            e["kind"] = {"Unary": ["Not", copy.deepcopy(e)]}; return "a Boolean negated"
        if ty == "Int" or (isinstance(ty, dict) and "Range" in ty):
            one = {"kind": {"Int": 1}, "span": e["span"], "ty": e["ty"]}
            e["kind"] = {"Binary": ["Add", copy.deepcopy(e), one]}; return "an integer plus one"
        if isinstance(ty, dict) and "Set" in ty and e["kind"] != {"Set": []}:
            e["kind"] = {"Set": []}; return "a set emptied"
        return None
    def walk(v):
        if isinstance(v, dict):
            did = change(v) if "kind" in v and "ty" in v and "span" in v else None
            return did or next(filter(None, map(walk, v.values())), None)
        if isinstance(v, list):
            return next(filter(None, map(walk, v)), None)
        return None
    return walk(prog["fns"][refs[0]["map"]]["body"])

def fairness_lists(prog):
    m = prog["model"]
    return [r["fairness"] for r in m.get("refinements", [])] + [m.get("fairness", [])]

def wrong_instances(prog):
    """The last fairness condition dropped from the first list that has one (a refinement's
    spec, else the model's)."""
    for fs in fairness_lists(prog):
        if fs:
            fs.pop(); return "a fairness condition dropped"
    return None

def wrong_strong(prog):
    """The strong flag of the first fairness condition flipped."""
    for fs in fairness_lists(prog):
        if fs:
            fs[0]["strong"] = not fs[0]["strong"]; return "a strong flag flipped"
    return None

def wrong_guard(prog):
    """The action of the first fairness condition replaced, for that condition only, by a
    copy with another guard: its leading `require` negated, or, without one, never enabled.
    The model's and the spec's `next` keep the original, so the successors still agree: only
    what the evaluator answers for the instance (`World.enabledB`, `World.angleB`) changes."""
    for fs in fairness_lists(prog):
        if fs:
            action = copy.deepcopy(prog["actions"][fs[0]["action"]])
            body = action["body"]
            if isinstance(body, dict) and "If" in body and body["If"]["otherwise"] == "Stop":
                cond = body["If"]["cond"]
                cond["kind"] = {"Unary": ["Not", copy.deepcopy(cond)]}
                what = "a fairness action's guard negated"
            else:
                action["body"] = "Stop"
                what = "a fairness action never enabled"
            prog["actions"].append(action)
            fs[0]["action"] = len(prog["actions"]) - 1
            return what
    return None

def reverse_first(v):
    """Reverses the first set or map of two or more elements inside the value `v`."""
    if isinstance(v, dict):
        for k, x in v.items():
            if k in ("Set", "Map") and isinstance(x, list) and len(x) >= 2:
                x.reverse(); return True
            if reverse_first(x):
                return True
    elif isinstance(v, list):
        return any(reverse_first(x) for x in v)
    return False

def noncanonical_engine(doc):
    """A set or map of a walk's state written in reverse, in the engine's file."""
    for w in doc["walks"]:
        for s in w["states"]:
            if reverse_first(s["fields"]):
                return "a set of an engine state reversed"
    return None

def noncanonical_lean(lines):
    """A set or map among Lean's successors written in reverse, in Lean's answers."""
    for l in lines[1:]:
        if "succs" in l["answer"] and reverse_first(l["answer"]["succs"]):
            return

# name, the bug, the dimensions one of which must disagree.
SEEDED = [("wrong_map", wrong_map, ["map"]), ("wrong_instances", wrong_instances, ["instances"]),
          ("wrong_strong", wrong_strong, ["strong"]), ("wrong_guard", wrong_guard, ["enabled", "taken"])]

def seeded(a):
    """Teeth of the certificate's comparisons. Each seeded bug, on every model that agrees
    and has a place for it, should make the diff disagree in the bug's own dimension
    (`wrong_guard`: in `enabled` or `taken`; the three others change data both sides read,
    `wrong_guard` what the Lean evaluator computes). A
    reversed set (seeded on the first --seeded-sets models with one in a walk) should show
    as `state_noncanonical` when the engine's file has it, and as a disagreement when
    Lean's answers do. A bug the walks don't see is `missed`. Exits 1 if some kind of bug
    is caught on no model."""
    names = [s[0] for s in SEEDED] + ["noncanonical_engine", "noncanonical_lean"]
    tot = {name: collections.Counter() for name in names}
    sets = 0
    for f in models(a):
        ir, wf = os.path.join(a.ir_dir, f), os.path.join(a.walk_dir, f)
        seeds = []
        for name, seed, dims in SEEDED:
            prog = json.load(open(ir))
            what = seed(prog)
            if what is not None:
                seeds.append((name, prog, dims, what))
        doc = json.load(open(wf)) if seeds or sets < a.seeded_sets else None
        reversed_set = noncanonical_engine(doc) if doc and sets < a.seeded_sets else None
        if not seeds and not reversed_set:
            continue
        base = diff_model(a.exe, ir, wf, a.work, min(a.timeout, a.seeded_secs))
        if base["class"] != "agree" or not base.get("probed"):
            continue
        def report(name, what, r, hit):
            tot[name]["caught" if hit else "missed"] += 1
            print(f"{'CAUGHT' if hit else 'missed':7s} {name:20s} {f[:-5]}: {what}; {json.dumps(r.get('kinds', r['class']))[:200]}", flush=True)
        for name, prog, dims, what in seeds:
            mir = os.path.join(a.work, f"{name}-" + f)
            json.dump(prog, open(mir, "w"))
            r = diff_model(a.exe, mir, wf, a.work, a.timeout)
            os.remove(mir)
            report(name, what, r, any(r.get("dims", {}).get(d, {}).get("disagree") for d in dims))
        if reversed_set:
            sets += 1
            mwf = os.path.join(a.work, "noncanon-" + f)
            json.dump(doc, open(mwf, "w"))
            r = diff_model(a.exe, ir, mwf, a.work, a.timeout)
            os.remove(mwf); os.remove(mwf[:-5] + ".lean.jsonl")
            report("noncanonical_engine", reversed_set, r, bool(r.get("kinds", {}).get("state_noncanonical")))
            r = diff_model(a.exe, ir, wf, a.work, a.timeout, lean_edit=noncanonical_lean)
            report("noncanonical_lean", "a set of a Lean successor reversed", r, r["class"] == "disagree")
    print("SEEDED", {k: dict(v) for k, v in tot.items()})
    blind = [k for k, v in tot.items() if not v["caught"]]
    if blind:
        print("NOT CAUGHT ON ANY MODEL:", blind)
        sys.exit(1)

def floors(text):
    """`DIM=N,...` as a dict; argparse reports a ValueError as a usage error."""
    out = {}
    for part in filter(None, text.split(",")):
        d, _, n = part.partition("=")
        if d not in DIMENSIONS:
            raise ValueError(f"unknown dimension {d}")
        out[d] = int(n)
    return out

def models(a):
    for f in sorted(os.listdir(a.walk_dir)):
        if f.endswith(".json") and a.only in f and os.path.exists(os.path.join(a.ir_dir, f)):
            yield f

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe"); ap.add_argument("ir_dir"); ap.add_argument("walk_dir"); ap.add_argument("work")
    ap.add_argument("--timeout", type=float, default=60); ap.add_argument("--only", default="")
    ap.add_argument("--base", action="store_true", help="LEAN_EXE is spockir: the model's part alone")
    ap.add_argument("--mutants", type=int, default=0,
                    help="instead of the diff, seed this many operator swaps per model into the IR Lean reads, and count how many the walks catch")
    ap.add_argument("--seeded", action="store_true",
                    help="instead of the diff, seed a wrong mapping, instance list, strong flag and fairness guard and a non-canonical set, and require each kind to be caught")
    ap.add_argument("--min-agree", type=int, default=1,
                    help="the diff fails if fewer models agree (default 1: a run that compared nothing fails)")
    ap.add_argument("--min-models", type=floors, action="append", default=[], metavar="DIM=N,...",
                    help="the diff fails if a dimension has fewer agreeing models than its N (may repeat)")
    ap.add_argument("--min-caught", type=int, default=1,
                    help="--mutants fails if fewer mutants are caught (default 1)")
    ap.add_argument("--seeded-secs", type=float, default=2, help="--seeded skips a model whose diff takes longer")
    ap.add_argument("--seeded-sets", type=int, default=20, help="--seeded reverses a set on this many models")
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    if a.mutants:
        return mutants(a)
    if a.seeded:
        return seeded(a)
    results = []
    for f in models(a):
        r = diff_model(a.exe, os.path.join(a.ir_dir, f), os.path.join(a.walk_dir, f), a.work, a.timeout, a.base)
        results.append(r)
        said = r.get("kinds") or r.get("error") or r.get("refused") or ""
        print(f"{r['class']:18s} {r.get('secs', 0):7.2f}s {r['model']} {json.dumps(said)[:300]}", flush=True)
    json.dump(results, open(os.path.join(a.work, "summary.json"), "w"), indent=1)
    classes = collections.Counter(r["class"] for r in results)
    print("TOTAL", dict(classes))
    agreeing = {}
    print(f"{'dimension':10s} {'agree':>9s} {'disagree':>9s} {'inconcl.':>9s}   models agree/disagree/inconclusive")
    for d in DIMENSIONS:
        c = collections.Counter(); m = collections.Counter()
        for r in results:
            x = r.get("dims", {}).get(d)
            if x:
                c.update(x)
                m["disagree" if x.get("disagree") else "agree" if x.get("agree") else "inconclusive"] += 1
        agreeing[d] = m["agree"]
        print(f"{d:10s} {c['agree']:9d} {c['disagree']:9d} {c['inconclusive']:9d}   {m['agree']}/{m['disagree']}/{m['inconclusive']}")
    other = collections.Counter()
    for r in results:
        other.update(r.get("other", {}))
    print("OTHER", dict(sorted(other.items())))
    bad = [r for r in results if r["class"] in ("disagree", "lean_crash")]
    for r in bad:
        print("DETAIL", r["model"], json.dumps(r.get("examples", r.get("stderr")))[:1500])
    # Floors: a run that compared too little is a failure, not a pass.
    low = []
    if classes["agree"] < a.min_agree:
        low.append(f"{classes['agree']} models agree, fewer than --min-agree {a.min_agree}")
    for d, n in ((d, n) for given in a.min_models for d, n in given.items()):
        if agreeing[d] < n:
            low.append(f"{d}: {agreeing[d]} models agree, fewer than its floor {n}")
    for x in low:
        print("BELOW FLOOR", x)
    sys.exit(1 if bad or low else 0)

def mutants(a):
    """Teeth: a seeded Lean-side bug should make the diff disagree, unless the swap is
    equivalent or the walks never evaluate it. Not every mutant can be caught, so the gate
    is a floor on the number caught (--min-caught), not all of them."""
    tot = collections.Counter()
    for f in models(a):
        ir = os.path.join(a.ir_dir, f)
        base = diff_model(a.exe, ir, os.path.join(a.walk_dir, f), a.work, a.timeout, a.base)
        if base["class"] != "agree" or base.get("secs", 0) > 5:
            continue
        for k in range(a.mutants):
            mir = os.path.join(a.work, f"mut{k}-" + f)
            what = mutate(ir, mir, k)
            if what is None:
                break
            r = diff_model(a.exe, mir, os.path.join(a.walk_dir, f), a.work, a.timeout, a.base)
            caught = r["class"] in ("disagree", "lean_crash")
            tot["caught" if caught else "missed"] += 1
            print(f"{'CAUGHT' if caught else 'missed':7s} {f[:-5]} #{k} {what} {r['class']}", flush=True)
    print("MUTANTS", dict(tot))
    if tot["caught"] < a.min_caught:
        print(f"BELOW FLOOR {tot['caught']} mutants caught, fewer than --min-caught {a.min_caught}")
        sys.exit(1)

if __name__ == "__main__":
    main()
