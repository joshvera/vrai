"""F0023 source run. All observations are made here, never loaded from a baseline."""
import argparse
from enum import StrEnum
import shutil
from typing import TypedDict
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

from props import (checked, decode, exact, indexed, lean_results, reconcile, report,
                   require, rust_results, unique)

SCHEMA = "vrai.property-ledger/1"
EXITS = {"complete": 0, "failure": 1, "partial_safety": 15, "incomplete": 15}
IRRELEVANT = dict.fromkeys(["hidden", "inputs", "environment", "log"], "trace only")
IRRELEVANT.update(expect="suite only", inductive="no induction", rankings="no ranking proof",
                  symmetry="unreduced Lean search")
APPLIED = {"init", "next", "assumptions", "invariants", "step_properties", "deadlock",
           "constraints", "step_constraints", "terminal", "properties", "fairness"}


class Status(StrEnum):
    proved = "proved"
    refuted = "refuted"
    unsupported = "unsupported"
    unchecked = "unchecked"
    unknown = "unknown"


class Evidence(TypedDict):
    status: Status
    reason: str


def result(status: str, reason: str) -> Evidence:
    return {"status": Status(status), "reason": reason}


def aggregate(base: Evidence, obligations: list[Evidence]) -> str:
    statuses = [Status(x["status"]) for x in [base, *obligations]]
    if "refuted" in statuses:
        return "failure"
    if statuses[0] != "proved":
        return "incomplete"
    return "complete" if set(statuses) == {"proved"} else "partial_safety"


def run_outcome(values, subset):
    require(values, "empty model inventory")
    if "failure" in values:
        return "failure"
    if "incomplete" in values or subset:
        return "incomplete"
    return "partial_safety" if "partial_safety" in values else "complete"


def classify(m, row, settings):
    if not row["ok"]:
        return result("unsupported", "translation: " + row["error"]), {}, {}
    if "view" in settings:
        return result("unsupported", "setting: view"), {}, {}
    verdict = row["verdict"]
    require(verdict["model"] == m.name, "wrong safety model")
    if row["safety"]:
        require(verdict["verdict"] == "safe" if not row["stateless"] else
                verdict["verdict"] == "no_states" and verdict["assumptions"], "safety conflict")
        base = result("proved", "verifyAssumed_sound" if row["stateless"] else "admissible_sound")
    elif not row["stateless"] and not row["admitted"]:
        base = result("refuted", "no admitted initial state (empty_sound)")
    elif verdict["verdict"] == "unsafe":
        base = result("refuted", "refuteCB_sound")
    else:
        base = result("unknown", verdict.get("why", "safety not shown"))
    live, deps = {}, {}
    if m.temporal or "fairness" in settings:
        raw = row["props"]
        _, answers = lean_results(m, (int(not row["passed"]), raw))
        why = raw.get("why") or raw.get("search")
        blocked = m.blocker or why
        if m.blocker:
            closure = result("unsupported", "setting: " + m.blocker)
        elif blocked and blocked != "safety not shown":
            closure = result("unknown", blocked)
        else:
            closure = result("proved", "propsBlocker: coverage and machine closure")
        deps["closure"] = closure
        for key, answer in answers.items():
            if answer == "established":
                live[key] = result("proved", "checkPropIn_sound") if base["status"] == "proved" else (
                    result("unknown", "safety prerequisite open"))
            elif answer.startswith("unsupported:"):
                reason = answer.split(":", 1)[1]
                category = "translation" if m.temporal[key]["error"] else (
                    "shape" if reason == "shape" else "setting")
                live[key] = result("unsupported", category + ": " + reason)
            else:
                live[key] = result("unknown", answer)
    return base, deps, live


def model(m, row, raw, fair, generated=False):
    settings = {}
    for k, (lo, hi) in row["settings"]:
        require(k in APPLIED | IRRELEVANT.keys() | {"view"} and k not in settings,
                f"unclassified or duplicate setting {k}")
        require(generated or 0 <= lo < hi <= len(raw), f"invalid setting span {k}")
        mode = "irrelevant: " + IRRELEVANT[k] if k in IRRELEVANT else "applied"
        if k == "view" or k in row.get("ignored", []) and k in ("properties", "fairness"):
            mode = "unsupported" if k != "properties" else "per claim"
        settings[k] = {"value": "Pure.read" if generated else raw[lo:hi].decode(), "span": [lo, hi], "lean": mode}
    require(("fairness" in settings) == fair, "fairness settings mismatch")
    base, deps, live = classify(m, row, settings)
    refs = indexed(row.get("refs", []), "index", m.key)
    claims = []
    for key, q in m.claims.items():
        kind = q["kind"]
        if not row["ok"] or "view" in settings:
            answer = base
        elif kind == "temporal":
            answer = live[key]
        elif kind == "law":
            answer = result("unchecked", "generated model" if q["emitted"] else "enumeration limit")
        elif kind == "refinement":
            ref = refs.pop(q["index"])
            if "error" in ref:
                answer = result("unsupported", "translation: " + ref["error"])
            elif not ref["plain"]:
                answer = result("unsupported", "setting: requires constrained certificate")
            elif ref["proved"]:
                require(not ref["refuted"], "conflicting refinement results")
                answer = result("proved", "elabRefinesN")
            elif ref["refuted"]:
                answer = result("refuted", "elabNotRefinesN")
            else:
                answer = result("unknown", "refinement not shown")
            q["target"] = ref
        else:
            answer = base if base["status"] == "proved" else result("unchecked", "aggregate safety")
        claims.append(dict(q, key=key, lean=answer))
    require(not refs or "view" in settings, "extra refinement evidence")
    return dict(model=m.name, bindings=m.settings, settings=settings, accepted=row["ok"],
                safety=base["status"], mandatory={"safety": base, **deps}, claims=claims, raw=row)


def engine(m, out, binary):
    cmd = [binary, "check", m.source, "--model", m.name, "--json", "--ignore-expect", "--no-cache"]
    rr = report(cmd, None, m.key, "Rust")
    out["engine"] = {"command": cmd, "raw": rr}
    pending = result("unchecked", "earlier stop")
    base = result("unknown", "timeout")
    deps = {}
    if rr is not None:
        raw = rr[1]
        o = raw["outcome"]
        ok = o["kind"] == "ok"
        rust_results(m, rr, None, dict.fromkeys(m.temporal))
        require(raw.get("passed") is ok and type(raw["version"]) is int
                and all(type(raw[k]) is int and raw[k] >= 0 for k in ("distinct", "generated", "depth"))
                and isinstance(raw["trace"], list), "malformed version 1 search")
        if ok:
            require(not raw["trace"] and raw.get("nonvacuity_checked") is not False
                    and (raw["seen_set"] != "keyed" or "symmetry" in out["settings"]),
                    "incompatible search evidence")
            require(out["raw"]["stateless"] or type(raw["distinct"]) is int and raw["distinct"] > 0,
                    "missing engine states")
            base = result("proved", "complete engine search")
        else:
            base = result("unknown", "reported violation without replay")
        if ok and ("symmetry" in out["settings"] or "view" in out["settings"]):
            base = result("unsupported", "setting: reduction")
        if base["status"] == "proved" and out["safety"] == "refuted":
            out.setdefault("disagreements", []).append("safety")
        for q in out["claims"]:
            if q["kind"] == "law":
                continue
            match = (o["kind"], o.get("name")) == (
                "property" if q["kind"] == "temporal" else q["kind"], q["name"])
            if q["kind"] == "refinement":
                match = o.get("name") == q["name"] or o.get("name", "").startswith(q["name"] + ": ")
            q["rust"] = base if ok or match else pending
            if (match and q["lean"]["status"] == "proved") or (
                    ok and q["lean"]["status"] == "refuted"):
                out.setdefault("disagreements", []).append(q["key"])
    if "fairness" in out["settings"]:
        deps["closure"] = result("unchecked", "no independent engine closure evidence")
    out["engine"]["mandatory"] = dict(safety=base, **deps)
    for q in out["claims"]:
        q.setdefault("rust", pending if rr else base)


def finish(models, tier):
    for name, out in models.items():
        checks = (out if tier == "lean" else out["engine"])["mandatory"]
        for q in out["claims"]:
            if q["kind"] == "law" and q["emitted"]:
                child = models.get(name + "_laws")
                if child:
                    safety = (child if tier == "lean" else child["engine"])["mandatory"]["safety"]
                    if safety["status"] == "proved":
                        q[tier] = result("proved", name + "_laws: " + q["alias"])
        obligations = [v for k, v in checks.items() if k != "safety"]
        value = aggregate(checks["safety"], obligations + [q[tier] for q in out["claims"]])
        if tier == "lean":
            out["outcome"] = value
            require((value == "complete") == out["raw"]["checked"], f"{name}: checker disagreement")
        else:
            out["engine_outcome"] = "engine_complete" if value == "complete" else value


def digest(binary):
    return sha256(Path(shutil.which(binary) or binary).read_bytes()).hexdigest()


def spans(node, ends):
    # Diagnostic lookup only. Never create a request from parser occurrences.
    if isinstance(node, list):
        for v in node:
            spans(v, ends)
    elif isinstance(node, dict):
        if "span" in node:
            lo, hi = node["span"]["lo"], node["span"]["hi"]
            ends[lo] = max(ends.get(lo, lo), hi)
        for v in node.values():
            spans(v, ends)


def run(a, cmd, doc):
    path = Path(a.entry)
    require(not path.is_absolute() and ".." not in path.parts and path.is_file()
            and path.resolve().is_relative_to(Path.cwd()), "invalid entry")
    source = str(path)
    export = [a.exporter, "--inventory", source]
    data = checked(export)
    graph = decode(data)
    require(graph["entry"] == source and "error" not in graph, graph.get("error", "wrong graph"))
    raw = path.read_bytes()
    names = unique(((n, i) for i, n in enumerate(graph["models"])), source)
    require(a.model is None or a.model in names, "missing model inventory")
    items = graph["files"][0]["ast"]["items"]
    declared = unique(((i["Model"]["name"]["text"], i["Model"]["span"])
                       for i in items if "Model" in i), source)
    selected = [a.model] if a.model else list(names)
    if a.model and a.model + "_laws" in names.keys() - declared.keys():
        selected.append(a.model + "_laws")  # dependency, verified below
    doc.update(source=source, scope="subset" if a.model else "source",
               graph_sha256=sha256(data.encode()).hexdigest(), source_sha256=sha256(raw).hexdigest(),
               excluded={n: result("unchecked", "subset") for n in names if n not in selected},
               evaluation="Lean executable observation: Pipeline.Ledger.checkModel_sound",
               checker_sha256=digest(cmd[0]), exporter_sha256=digest(a.exporter),
               adapter_sha256=digest(__file__), inventory_adapter_sha256=digest(
                   Path(__file__).with_name("props.py")))
    if len(cmd) > 1:
        doc["interpreted"] = {f: digest(f) for f in
            ["Main.lean", "Pipeline/Ledger.lean", "Pipeline/LedgerReport.lean"]}
    if a.engine:
        doc["engine_sha256"] = digest(a.engine)
    require(graph["files"][0]["path"] == source, "wrong entry unit")
    indexed(graph["files"], "path", source)
    exact(source, names, graph["lowered"])
    errors = {k: v for k, v in graph["lowered"].items() if v is not None}
    if errors:
        doc["unresolved"] = {k: dict(result("unsupported", v), span=declared.get(k))
                             for k, v in errors.items()}
        doc["unresolved_source"] = [i["Model"] for i in items if "Model" in i]
        raise ValueError(f"missing #178 IR inventory: {errors}")
    ir = indexed(graph["inventory"], "model", source)
    exact("IR", names, ir)
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "entry.json"
        file.write_text(data)
        evidence = decode(checked([*cmd, "ledger-evidence", str(file), *selected]))
    src = evidence["inventory"]
    require(src["entry"] == source, "wrong census")
    requests = indexed(src["requests"], "model", source)
    rows = indexed(evidence["rows"], "model", source)
    exact("inventory", names, requests)
    exact("observations", selected, rows)
    ends = {}
    spans(items, ends)
    require(list(declared) == src["declared"] and declared.keys() <= names.keys(), "wrong declarations")
    laws = indexed(src["laws"], "alias", source)
    for n in declared:
        child = n + "_laws"
        included = [k for k, v in laws.items() if n in v["included"]]
        if laws:
            require(bool(included) == (child in ir and child not in declared), "wrong law generation")
            exact(child, included, ir.get(child, {}).get("invariant", []))
    if not names:
        doc.update(outcome="incomplete", reason="empty source")
        return 15
    models = doc["models"]
    for n, row in rows.items():
        req = requests[n]
        for lo, hi in req["bindings"]:
            require(0 <= lo < hi <= len(raw), "invalid binding span")
        m = reconcile(source, file, raw, req, row, ir[n], declared, laws)
        models[n] = model(m, row, raw, req["fairness"], n not in declared)
        models[n]["binding_spans"] = req["bindings"]
        for q in models[n]["claims"]:
            lo = q["offset"]
            hi = ends[lo]
            q.update(span=[lo, hi], spelling=raw[lo:hi].decode())
        if a.engine:
            engine(m, models[n], a.engine)
    finish(models, "lean")
    if a.engine:
        finish(models, "rust")
        values = [m["engine_outcome"].removeprefix("engine_") for m in models.values()]
        value = run_outcome(values, a.model is not None)
        doc["engine_outcome"] = "engine_complete" if value == "complete" else value
    require(not any(m.get("disagreements") for m in models.values()), "checker disagreement")
    require(checked(export) == data and path.read_bytes() == raw, "source changed during check")
    doc["outcome"] = run_outcome([m["outcome"] for m in models.values()], a.model is not None)
    return EXITS[doc["outcome"]]


if __name__ == "__main__":
    doc = dict(schema=SCHEMA, models={})
    try:
        exe, main, *args = sys.argv[1:]
        parser = argparse.ArgumentParser(prog="pipeline ledger")
        parser.add_argument("entry")
        parser.add_argument("--model")
        parser.add_argument("--engine")
        parser.add_argument("--exporter", default="surface_ast_dump")
        a = parser.parse_args(args)
        cmd = [exe, "--run", main] if Path(exe).name == "lean" else [exe]
        code = run(a, cmd, doc)
    except (Exception, SystemExit) as e:
        doc.update(error=str(e), outcome="error")
        code = 150
    print(json.dumps(doc, sort_keys=True))
    sys.exit(code)
