#!/usr/bin/env python3
"""Negative tests of the fairness derivation (F0016, tlc/fairness.py).

usage: [TLA_LIBRARY=DIR] fairness_negatives.py EXAMPLES_CHECKOUT TLA2TOOLS_JAR OUT

Each case changes the fixture tlc/negatives/base (Lo => Hi), or the cache example, in its
example JSON, a spec, a wrapper or a config, and runs dump.py on the result: the dump must be
refused, for the stated reason. The unchanged fixture must dump, with the instances and
strengths of its `Spec` formulas. Exits 1 if a case is not refused, is refused for another
reason, or the unchanged fixture is.
"""
import json, os, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.join(HERE, "negatives", "base", "base.json")
CACHE = os.path.join(HERE, "examples", "cache", "cache.json")
DECLARED = 'declares "{}"'
SUBSCRIPT = "it is not read as all variables"
CONJUNCT = "a conjunct that is not an initial predicate"
CONSTANTS = "its constants differ from the reference config's"
ABS_CONSTANTS = "its constants are not the reference config's"


def text(name, old, new):
    """A case that replaces `old` by `new` in the example's file `name`."""
    def change(d, ex):
        path = os.path.join(d, name)
        s = open(path).read()
        if old not in s:
            sys.exit(f"{name}: no {old!r} to change")
        open(path, "w").write(s.replace(old, new))
    return change


def declared(f):
    """A case that changes the example JSON."""
    return lambda d, ex: f(ex)


def both(*changes):
    def change(d, ex):
        for c in changes:
            c(d, ex)
    return change


def flip(key, k):
    def f(ex):
        c = ex[key][k]
        c["fairness"] = c["fairness"].replace("WF_", "?F_").replace("SF_", "WF_").replace("?F_", "SF_")
    return declared(f)


EXTRA = {"fairness": "WF_vars(Next)", "instances": 1}
WF_SET = "\\A p, q \\in {0, 1} : WF_vars(Set(p, q))"
# (name, example, change, the refusal's reason)
CASES = [
    # The example JSON against the spec.
    ("json: helper strength flipped (SF declared WF)", BASE, flip("helpers", 1), DECLARED.format("helpers")),
    ("json: helper strength flipped (WF declared SF)", BASE, flip("helpers", 0), DECLARED.format("helpers")),
    ("json: spec strength flipped", BASE, flip("spec", 0), DECLARED.format("spec")),
    ("json: extra helper", BASE, declared(lambda ex: ex["helpers"].append(EXTRA)), DECLARED.format("helpers")),
    ("json: helper missing", BASE, declared(lambda ex: ex["helpers"].pop()), DECLARED.format("helpers")),
    ("json: spec condition missing", BASE, declared(lambda ex: ex["spec"].pop()), DECLARED.format("spec")),
    ("json: instance missing", BASE, declared(lambda ex: ex["helpers"][0].update(instances=3)), DECLARED.format("helpers")),
    ("json: wrong action", BASE,
     declared(lambda ex: ex["helpers"][1].update(fairness="SF_<<y, x>>(Next)")), DECLARED.format("helpers")),
    ("json: no reference_cfg", BASE, declared(lambda ex: ex.pop("reference_cfg")), "no reference_cfg"),
    ("json (cache): SF of RdMiss/DoWr declared WF", CACHE, flip("helpers", 1), DECLARED.format("helpers")),
    ("json (cache): extra helper", CACHE, declared(lambda ex: ex["helpers"].append(EXTRA)), DECLARED.format("helpers")),
    # The spec against the example JSON.
    ("spec: SF weakened to WF", BASE, text("Lo.tla", "SF_<<y, x>>(Flip)", "WF_<<y, x>>(Flip)"), DECLARED.format("helpers")),
    ("spec: WF strengthened to SF", BASE, text("Lo.tla", "WF_vars(Set(p, q))", "SF_vars(Set(p, q))"), DECLARED.format("helpers")),
    ("spec: condition added", BASE, text("Lo.tla", "/\\ Fairness", "/\\ Fairness /\\ WF_vars(Next)"), DECLARED.format("helpers")),
    ("spec: condition dropped", BASE, text("Lo.tla", "            /\\ SF_<<y, x>>(Flip)\n", ""), DECLARED.format("helpers")),
    ("spec: smaller domain", BASE, text("Lo.tla", "\\A p, q \\in {0, 1} : WF", "\\A p \\in {0, 1}, q \\in {0} : WF"),
     DECLARED.format("helpers")),
    ("spec: abstract WF strengthened to SF", BASE, text("Hi.tla", "WF_x(", "SF_x("), DECLARED.format("spec")),
    ("spec: another action", BASE, text("Lo.tla", "WF_vars(Set(p, q))", "WF_vars(Set(q, q))"), DECLARED.format("helpers")),
    # Subscripts other than all variables: tlccert would read them as all variables.
    ("subscript: SF_y, one of two variables", BASE, text("Lo.tla", "SF_<<y, x>>(Flip)", "SF_y(Flip)"), SUBSCRIPT),
    ("subscript: WF_<<x>> under the quantifier", BASE, text("Lo.tla", "WF_vars(Set(p, q))", "WF_<<x>>(Set(p, q))"), SUBSCRIPT),
    ("subscript: [][Next]_x", BASE, text("Lo.tla", "[][Next]_vars", "[][Next]_x"), SUBSCRIPT),
    ("subscript: not a tuple of variables", BASE, text("Lo.tla", "SF_<<y, x>>(Flip)", "SF_(x + y)(Flip)"),
     "is not a tuple of variables"),
    # Formulas the derivation does not read: refused, not skipped.
    ("spec: a []<> conjunct", BASE, text("Lo.tla", "/\\ Fairness", "/\\ Fairness /\\ []<>(x = 0)"), CONJUNCT),
    ("spec: fairness under a definition with a parameter", BASE,
     text("Lo.tla", "Fairness == /\\ \\A p, q \\in {0, 1} : WF_vars(Set(p, q))",
          "F(p, q) == WF_vars(Set(p, q))\nFairness == /\\ \\A p, q \\in {0, 1} : F(p, q)"), CONJUNCT),
    ("spec: fairness under \\E", BASE, text("Lo.tla", "/\\ \\A p, q \\in {0, 1} : WF", "/\\ \\E p, q \\in {0, 1} : WF"), CONJUNCT),
    ("spec: an unbounded quantifier", BASE, text("Hi.tla", "\\A v \\in {0, 1} : WF_x(", "\\A v : WF_x("), CONJUNCT),
    ("spec: a tuple quantifier", BASE,
     text("Lo.tla", "\\A p, q \\in {0, 1} : WF", "\\A <<p, q>> \\in {0, 1} \\X {0, 1} : WF"), "an unbounded or tuple quantifier"),
    ("spec: a domain that depends on a bound variable", BASE,
     text("Lo.tla", "\\A p, q \\in {0, 1} : WF", "\\A p \\in {0, 1} : \\A q \\in {p} : WF"), "depends on a bound variable"),
    ("spec: fairness through an INSTANCE", BASE,
     both(text("Lo.tla", "Spec == Init /\\ [][Next]_vars /\\ Fairness", "H == INSTANCE Hi\nSpec == Init /\\ [][Next]_vars /\\ H!Spec"),
          declared(lambda ex: ex.update(helpers=[]))), "through an INSTANCE"),
    # The written module's copies must mean what the spec's text means.
    ("copy: the action's name is LOCAL in the spec and another operator in the wrapper", BASE,
     both(text("Lo.tla", "Flip == /\\ y' = 1 - y\n        /\\ x' = x\nNext == Flip \\/",
               "LOCAL Flip == /\\ y' = 1 - y\n              /\\ x' = x\nNext == Flip \\/"),
          text("TLC_Lo.tla", "EXTENDS Lo\n", "EXTENDS Lo\nFlip == x' = x /\\ y' = y\n")),
     "the copied text means something else here"),
    # The reference check and the configs.
    ("wrapper: Refines is not a formula of the abstract wrapper", BASE,
     text("TLC_Lo.tla", "Refines == Abs!Spec", "Other == INSTANCE Hi\nRefines == Other!Spec"),
     "not of the abstract wrapper"),
    ("wrapper: Refines is a conjunction", BASE,
     text("TLC_Lo.tla", "Refines == Abs!Spec", "Refines == Abs!Spec /\\ TRUE"), "must be I!T"),
    ("cfg: the reference config has no PROPERTY", BASE, text("TLC_Lo_ref.cfg", "PROPERTY Refines\n", ""),
     "need one SPECIFICATION and one PROPERTY"),
    ("cfg: a dump config names its own SPECIFICATION", BASE,
     text("TLC_Lo.cfg", "ALIAS Alias", "ALIAS Alias\nSPECIFICATION Spec"), "gives SPECIFICATION"),
    # A dump config with constants or overrides the reference config does not give: TLC
    # would dump another spec than the one whose refinement it checks. Unrefused, the first
    # dumps Lo with a narrower Flip (SF of it labels 2 steps, not 4) as "Lo => Hi".
    ("cfg: the concrete dump config overrides an operator", BASE,
     both(text("TLC_Lo.tla", "EXTENDS Lo\n", "EXTENDS Lo\nFlip2 == /\\ x = 0 /\\ y' = 1 - y /\\ x' = x\n"),
          text("TLC_Lo.cfg", "ALIAS Alias", "CONSTANT Flip <- Flip2\nALIAS Alias")), CONSTANTS),
    ("cfg: the abstract dump config overrides an operator", BASE,
     both(text("TLC_Hi.tla", "EXTENDS Hi\n", "EXTENDS Hi\nNext2 == T(1)\n"),
          text("TLC_Hi.cfg", "ALIAS Alias", "CONSTANT Next <- Next2\nALIAS Alias")), ABS_CONSTANTS),
    ("cfg (cache): the concrete dump config gives a constant another value", CACHE,
     text("TLC_LiveWTC.cfg", "QLen = 1", "QLen = 2"), CONSTANTS),
    ("cfg (cache): the concrete dump config drops an override", CACHE,
     text("TLC_LiveWTC.cfg", "  InitMemInt <- MCInitMemInt\n", ""), CONSTANTS),
    ("cfg (cache): the abstract dump config gives a constant another value", CACHE,
     text("TLC_LiveIM.cfg", "Val = {v1, v2}", "Val = {v1}"), ABS_CONSTANTS),
    # The abstract fairness action must be a sub-action of Next where it is enabled. Here
    # x stays 1 with T(0) enabled and Next /\ T(0) not: TLC's check of the refinement fails,
    # and without FairSubL the World gets a certificate that tlccert passes.
    ("abstract: WF_x(A) with A enabled where Next /\\ A is not", BASE,
     both(text("Hi.tla", "Next == \\E v \\in {0, 1} : T(v)", "Next == T(1) \\/ (x = 0 /\\ T(0))"),
          text("Hi.tla", "WF_x(/\\ T(v)\n                                  /\\ x # v)", "WF_x(T(v))"),
          text("Lo.tla", "Next == Flip \\/ \\E p, q \\in {0, 1} : Set(p, q)", "Next == Flip \\/ Set(0, 1)"),
          text("Lo.tla", "/\\ \\A p, q \\in {0, 1} : WF_vars(Set(p, q))", "/\\ WF_vars(Set(0, 1))")),
     "FairSubL"),
]


def dump(example, change, examples, jar, d):
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree(os.path.dirname(example), d, ignore=shutil.ignore_patterns("*.json"))
    ex = json.load(open(example))
    change(d, ex)
    json.dump(ex, open(os.path.join(d, "example.json"), "w"))
    world = os.path.join(d, "world.json")
    r = subprocess.run([sys.executable, os.path.join(HERE, "dump.py"), os.path.join(d, "example.json"),
                        examples, jar, world], capture_output=True, text=True)
    return r, world


def main():
    examples, jar, out = (os.path.abspath(a) for a in sys.argv[1:4])
    os.makedirs(out, exist_ok=True)
    failed = 0
    r, world = dump(BASE, lambda d, ex: None, examples, jar, os.path.join(out, "base"))
    if r.returncode != 0:
        print(f"the unchanged fixture is refused: {(r.stdout + r.stderr).strip()[-400:]}")
        failed += 1
    else:
        w = json.load(open(world))
        got = ([h["strong"] for h in w["helpers"]], [s["strong"] for s in w["spec"]])
        want = ([False] * 4 + [True], [False] * 2)
        print(f"the unchanged fixture: helpers {got[0]}, spec {got[1]}" + ("" if got == want else f", expected {want}"))
        failed += got != want
    for k, (name, example, change, reason) in enumerate(CASES):
        r, _ = dump(example, change, examples, jar, os.path.join(out, f"case{k}"))
        said = (r.stdout + r.stderr).strip()
        if r.returncode != 0 and reason in said:
            print(f"refused: {name} | {' '.join(said.split())[:150]}")
        else:
            print(f"NOT REFUSED for \"{reason}\": {name} | exit {r.returncode}: {said[-400:]}")
            failed += 1
    print(f"fairness negatives: {failed} failed" if failed else f"fairness negatives: all {len(CASES)} refused")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
