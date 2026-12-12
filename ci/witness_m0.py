"""python3 ci/witness_m0.py CLEAN_BASE NEW_ARTIFACT_DIR

CLEAN_BASE is a separate checkout at PIN. Requires cached Cargo dependencies,
Rust 1.97 and the repository's Lean toolchain. No network or product CLI changes.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from copy import deepcopy

PIN = "32eb6f732690a699022187942e58013575cc1a0e"
SOURCE = "a892674f3b74ffe0dfe0b5bc73d1745417abc4b67586dc22f075eda87155fd6b"
SPEC = "specs/lost_update.spock"
MODEL = "two_procs"
CLAIM = "State::no_lost_update"
HEAD = Path(__file__).resolve().parents[1]
LEAN = Path("formal/Pipeline")
PC = ["Read", "Write", "Done"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Refused(ValueError):
    pass


def require(condition, why):
    if not condition:
        raise ValueError(why)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def integer(v):
    if type(v) is dict and "type" in v:
        raise Refused("integer encoding")
    require(type(v) is int and -(2**63) <= v < 2**63, "i64")
    return v


def table(entries):
    require(type(entries) is list and len(entries) == 2, "map")
    require(all(type(e) is list and len(e) == 2 and e[0] in ("a", "b")
                for e in entries), "Proc")
    return unique(entries)


def row(step, i):
    require(type(step) is dict and step.keys() == {"action", "args", "state"}, "step")
    action, args, s = step["action"], step["args"], step["state"]
    require(type(args) is list and (action is None or (i and type(action) is str)), "action")
    require((action is not None and args in (["a"], ["b"])) or
            (action is None and not args), "args")
    require(type(s) is dict and s.keys() == {"x", "reg", "pc"}, "fields")
    pc, reg = table(s["pc"]), table(s["reg"])
    require(all(v in PC for v in pc.values()), "Pc")
    return dict(x=integer(s["x"]), pa=PC.index(pc["a"]), pb=PC.index(pc["b"]),
                ra=integer(reg["a"]), rb=integer(reg["b"]))


def decode(raw, digest=SOURCE, model=MODEL):
    require(digest == SOURCE, "source")
    require(model in (MODEL, "one_proc"), "instance")
    j = json.loads(raw, object_pairs_hook=unique)
    require(type(j) is dict, "report")
    if type(j.get("version")) is not int or j["version"] != 1:
        raise Refused("version")
    require(j.get("spec") == SPEC and j.get("model") == model, "instance")
    if j.keys() & {"trace_kind", "back_to", "back_step"}:
        raise Refused("trace encoding")
    o, steps = j.get("outcome"), j.get("trace")
    require(type(o) is dict and type(steps) is list, "envelope")
    if model == "one_proc":
        require(o == {"kind": "ok"} and not steps, "control")
        return None
    if o.get("kind") != "invariant":
        raise Refused("kind")
    require(o.keys() == {"kind", "name"} and type(o["name"]) is str and steps, "claim")
    states = []
    for i, step in enumerate(steps):
        try:
            states.append(row(step, i))
        except Refused:
            raise
        except ValueError as e:
            raise ValueError(f"{e} {i}") from e
    return dict(name=o["name"], states=states)


def check_graph(graph):
    module = HEAD / LEAN / "Pipeline/Surface/GenG/LostUpdate.lean"
    embedded = json.loads(module.read_text().split("def lostUpdate : String :=")[1].splitlines()[1])
    expected = json.dumps(json.loads(embedded), sort_keys=True)

    def matches(export):
        # Mirror leanGraphModule on a copy. Sorted JSON keeps booleans distinct from integers.
        return json.dumps({**export, "root": ""}, sort_keys=True) == expected

    require(type(graph.get("root")) is str and matches(graph) and
            [f["path"] for f in graph["files"]] == [SPEC], "export drift")
    changed = deepcopy(graph)
    changed["files"][0]["ast"]["items"].pop()
    require(not matches(changed), "missing AST item went undetected")


def capture(base, out):
    cwd = base / "spock"
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=base).decode().strip()

    require(base != HEAD and git("rev-parse", "HEAD") == PIN and
            not git("status", "--porcelain"), "need separate clean pinned checkout")
    for root in (base, HEAD):
        require(sha((root / "spock" / SPEC).read_bytes()) == SOURCE, "source")
    for target in (["-p", "spock-cli", "--bin", "spock"],
                   ["-p", "spock_types", "--example", "ast_dump"]):
        subprocess.run(["cargo", "build", "--offline", "--locked", "--release",
                        "--target-dir", str(out / "target"), *target], cwd=cwd, check=True)
    release = out / "target/release"
    exe = release / "spock"
    version = subprocess.check_output([exe, "--version"], cwd=cwd).decode().strip()
    require(f"({git('rev-parse', '--short', 'HEAD')})" in version, "binary revision")
    export = subprocess.check_output([release / "examples/ast_dump", SPEC], cwd=cwd)
    (out / "graph.json").write_bytes(export)
    graph = json.loads(export, object_pairs_hook=unique)
    check_graph(graph)
    names = "WORKERS SROA PACK FLAT VM PERF_MAP LIVE_KEPT_EDGES GPU_DEBUG CUDA_NO_CACHE CUDA_OPT CUDA_DEBUG"
    env = {k: v for k, v in os.environ.items() if not k.startswith("SPOCK_")}
    env.update(SPOCK_SROA="0", SPOCK_VM="1")
    for model in (MODEL, "one_proc"):
        cmd = [str(exe), "check", "--no-config", "--no-cache", "--no-gpu",
               "--workers", "1", "--model", model, "--json", SPEC]
        require(sha((cwd / SPEC).read_bytes()) == SOURCE, "source before")
        run = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE)
        (out / f"{model}.json").write_bytes(run.stdout)
        require(sha((cwd / SPEC).read_bytes()) == SOURCE, "source after")
        manifest = dict(revision=PIN, binary=sha(exe.read_bytes()), version=version,
                        command=cmd, cwd=str(cwd), root=graph["root"], entry=SPEC,
                        sources=[[SPEC, SOURCE]], graph=sha(export), model=model,
                        bindings={"Proc": list("ab" if model == MODEL else "a")},
                        claim=CLAIM, report=sha(run.stdout), exit=run.returncode,
                        environment={"SPOCK_"+k: env.get("SPOCK_"+k) for k in names.split()},
                        effective=dict(coi=False, por=False, reduce=False, max_distinct=None,
                                       gpu=False, fallback=False, cpu_replay=False, backend="VM",
                                       config=False, cache=False, workers=1, allocation=1,
                                       sroa=False, pack="unknown", flat="unknown",
                                       perf_map=False, live_kept_edges="unused"))
        (out / f"{model}.manifest").write_text(json.dumps(manifest, indent=2))


def schedule(order):
    """Independent v1 schema probe for the states of a given interleaving."""
    x, pc, reg = 0, dict.fromkeys("ab", "Read"), dict.fromkeys("ab", 0)
    trace = []
    for p in [None, *order]:
        action = None
        if p and pc[p] == "Read":
            action, pc[p], reg[p] = "State::read", "Write", x
        elif p:
            action, pc[p], x = "State::write", "Done", reg[p] + 1
        state = dict(x=x, pc=[list(e) for e in pc.items()], reg=[list(e) for e in reg.items()])
        trace.append(dict(action=action, args=[p] if p else [], state=state))
    return trace


def guard(j, decoded):
    require(decoded["name"] == CLAIM, "claim drift")
    # Permit either process first at each phase, and either map serialization order.
    states = [deepcopy(step["state"]) for step in j["trace"]]
    tags = {0: "Read", 1: "Write", 2: "Done"}
    for state, r in zip(states, decoded["states"], strict=True):
        for k in ("pc", "reg"):
            state[k].sort()
        require(state == dict(x=r["x"], pc=[["a", tags[r["pa"]]], ["b", tags[r["pb"]]]],
                              reg=[["a", r["ra"]], ["b", r["rb"]]]), "row drift")
    # row() validates the annotation envelope. Recovery is optional.
    require(any(states == [step["state"] for step in schedule(s)]
                for s in ("abab", "abba", "baab", "baba")), "v1 drift")


def cases(j):
    unlabeled = deepcopy(j)
    unlabeled["trace"][1].update(action=None, args=[])
    yield "unlabeled", unlabeled, "accepted"
    bad_args = deepcopy(unlabeled)
    bad_args["trace"][1]["args"] = ["a"]
    yield "orphan-args", bad_args, "args 1"
    for name, field, value, expected in (
        ("instance", "model", "one_proc", "instance"),
        ("path", "spec", "other.spock", "instance"),
        ("future", "version", 3, "version"),
        ("kind", "outcome", {"kind": "deadlock"}, "kind"),
        ("loop", "back_to", 0, "trace encoding"),
        ("empty", "trace", [], "claim"),
        ("serial", "trace", schedule("aabb"), "predicate 4"),
        ("truncated", "trace", j["trace"][:-1], "predicate 3"),
    ):
        yield name, {**j, field: value}, expected
    alt = deepcopy(j)
    for step in alt["trace"]:
        for k in ("pc", "reg"):
            for pair in step["state"][k]:
                pair[0] = "b" if pair[0] == "a" else "a"
        step["args"] = ["b" if p == "a" else "a" for p in step["args"]]
    yield "alternate", alt, "accepted"
    for name, i, update, expected in (
        ("initial", 0, {"x": 1}, "init 0"),
        ("edge", 2, {"x": 1}, "edge 2"),
        ("extra", 1, {"extra": 0}, "fields 1"),
        ("missing", 1, None, "fields 1"),
        ("tagged", 0, {"x": {"type": "u64", "value": "0"}}, "integer encoding"),
        ("bool", 0, {"x": False}, "i64 0"),
        ("overflow", 1, {"x": 2**63}, "i64 1"),
        ("ctor", 1, {"pc": [["a", "Bad"], ["b", "Read"]]}, "Pc 1"),
        ("duplicate", 0, {"reg": [["a", 0], ["a", 0]]}, "duplicate key 0"),
    ):
        bad = deepcopy(j)
        state = bad["trace"][i]["state"]
        if update is None:
            del state["pc"]
        else:
            state.update(update)
        yield name, bad, expected


def run_lean(root, script, data):
    run = subprocess.run(["lake", "env", "lean", "--run", script, data],
                         cwd=root / LEAN, text=True, stdout=subprocess.PIPE)
    if run.returncode:
        print(run.stdout, file=sys.stderr)
        run.check_returncode()
    return run.stdout.strip().splitlines()


def check(out, name, raw, observed, expected, *, trust, source=SOURCE):
    status = ("replayed" if observed == "accepted" else
              "refused" if observed in ("version", "kind", "trace encoding", "integer encoding") else "rejected")
    m = (out / f"{MODEL}.manifest").read_bytes()
    engine = name == "engine"
    if not engine:
        (out / f"{name}.json").write_bytes(raw)
    result = dict(case=name, status=status, reason=observed, expected=expected,
                  origin="engine" if engine else "synthetic", trust=trust, source=source,
                  manifest=sha(m), capture=json.loads(m)["report"], witness=sha(raw))
    with (out / "results.jsonl").open("a") as log:
        print(json.dumps(result), file=log)
    print(json.dumps(result))
    require(observed == expected, f"{name}: expected {expected}, got {observed}")
    return result["witness"]


def identity_test(results):
    require(results == ["accepted", "identity"], f"expected [accepted, identity], got {results}")


def base_gap(base, out, pair):
    src = HEAD / LEAN
    adapter = (src / "Pipeline/WitnessInput.lean").read_text()
    test = (src / "scripts/WitnessTest.lean").read_text()
    subprocess.run(["lake", "build", "Pipeline.Surface.Tr.Accept", "Pipeline.Surface.Diff",
                    "Pipeline.Surface.GenG.LostUpdate", "Surface.Json"], cwd=base / LEAN, check=True)
    script = out / "Base.lean"
    script.write_text(adapter + """
def Pipeline.Witness.replay (r : Pipeline.Witness.Report) : Bool :=
  match Pipeline.Witness.load with
  | .ok b => Pipeline.replayC b.model.M (Pipeline.Witness.traceOf b r)
  | .error _ => false
""" + test.removeprefix("import Pipeline.Witness"))
    red = run_lean(base, script, pair)
    print("base", PIN, json.dumps(red))
    require(red == ["accepted", "accepted"], f"no generic baseline: {red}")
    try:
        identity_test(red)
    except ValueError as e:
        print("expected base failure", e)
    else:
        raise AssertionError("base unexpectedly validated identity")


def matrix(base, out):
    raw = (out / f"{MODEL}.json").read_bytes()
    manifest = json.loads((out / f"{MODEL}.manifest").read_bytes())
    try:
        require(sha(raw) == manifest["report"], "raw digest")
        engine = decode(raw, manifest["sources"][0][1])
    except ValueError as e:
        check(out, "engine", raw, str(e), "accepted", trust="Python decoder")
        raise
    j = json.loads(raw)
    other = deepcopy(j)
    other["outcome"]["name"] = "Other::no_lost_update"
    wrong_raw = json.dumps(other).encode()
    wrong = decode(wrong_raw)
    require(wrong["states"] == engine["states"], "adapter changed states")
    pair = out / "pair.json"
    pair.write_text(json.dumps([engine, wrong]))
    src = HEAD / LEAN
    subprocess.run(["lake", "build", "Pipeline.Witness"], cwd=src, check=True)
    script = src / "scripts/WitnessTest.lean"
    green = run_lean(HEAD, script, pair)
    print("head", json.dumps(green))
    genuine = check(out, "engine", raw, green[0], "accepted", trust="Lean runtime")
    changed = check(out, "wrong-name", wrong_raw, green[1], "identity", trust="Lean runtime")
    require(genuine == manifest["report"] and changed != genuine, "witness digest drift")
    identity_test(green)
    guard(j, engine)
    decode((out / "one_proc.json").read_bytes(), SOURCE, "one_proc")
    base_gap(base, out, pair)

    pending = {}
    for name, case, expected in cases(j):
        case_raw = json.dumps(case).encode()
        try:
            data = decode(case_raw)
        except ValueError as e:
            check(out, name, case_raw, str(e), expected, trust="Python decoder")
        else:
            if expected == "accepted":
                guard(case, data)
            pending[name] = case_raw, data, expected
    for name, data, digest, why in (
        ("hash", raw, "0"*64, "source"),
        ("object", b'{"version":1,' + raw.lstrip()[1:], SOURCE, "duplicate key"),
    ):
        try:
            decode(data, digest)
        except ValueError as e:
            check(out, name, data, str(e), why, trust="Python decoder", source=digest)
        else:
            raise AssertionError(name)
    batch = out / "decoded.json"
    batch.write_text(json.dumps([v for _, v, _ in pending.values()]))
    results = run_lean(HEAD, script, batch)
    for (name, (case_raw, _, expected)), observed in zip(pending.items(), results, strict=True):
        check(out, name, case_raw, observed, expected, trust="Lean runtime")


if __name__ == "__main__":
    base, out = (Path(p).resolve() for p in sys.argv[1:])
    out.mkdir()
    capture(base, out)
    matrix(base, out)
