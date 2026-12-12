"""F0019 temporal regression accounting. No model theorem or counterexample replay.

The source tree, fresh export and Lean census determine the keys. The ledger
only chooses search policy and pins observations. A short CLI name is usable
only after checking a bijection with the resolved names in that model.
"""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs, where):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"{where}: duplicate {key}: {str(result[key])[:200]} and {str(value)[:200]}")
        result[key] = value
    return result


def decode(line):
    return json.loads(line, object_pairs_hook=lambda pairs: unique(pairs, "JSON"))


def exact(where, wanted, observed):
    missing, extra = set(wanted) - set(observed), set(observed) - set(wanted)
    if missing or extra:
        raise ValueError(f"{where}: missing {sorted(missing)}, unexpected {sorted(extra)}")


def indexed(rows, field, where):
    return unique(((r[field], r) for r in rows), where)


def checked(cmd, cwd=None):
    r = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    require(r.returncode == 0, f"{cmd[:2]} failed: {r.stderr[-600:]}")
    return r.stdout


@dataclass
class Model:
    source: str
    name: str
    graph: Path
    settings: str
    claims: dict
    census: dict
    ir: dict

    @property
    def key(self):
        return f"{self.source} {self.name}"

    @property
    def temporal(self):
        return {k: q for k, q in self.claims.items() if q["kind"] == "temporal"}

    @property
    def blocker(self):
        if not self.census["ok"]:
            return "translation: " + self.census["error"]
        if "fairness" in self.census["ignored"]:
            return "fairness not modelled"
        if self.census["constrained"]:
            return "constraints not supported"
        return None


def inventory(a, stem):
    root = Path(a.spock)
    paths = sorted(str(p.relative_to(root)) for d in ("specs", "examples")
                   for p in (root / d).rglob("*.spock"))
    require(paths, "empty property corpus")
    # The workflow also puts non-corpus fixtures in src. Read only the independently
    # enumerated corpus, but check each split graph against a fresh parse, including
    # imports. A skipped error, stale file or colliding stem cannot supply evidence.
    filenames = unique(((stem(p) + ".json", p) for p in paths), "graph filename")
    data = checked([str(Path(a.exporter).resolve()), "--inventory", *paths], root)
    graphs = indexed(map(decode, data.splitlines()), "entry", "export")
    exact("export", paths, graphs)
    for filename, path in filenames.items():
        graph = graphs[path]
        require("error" not in graph, f"{path}: export failed: {graph.get('error')}")
        split = Path(a.ast) / filename
        require(split.is_file(), f"{path}: missing graph {split}")
        saved = decode(split.read_text())
        for field in ("models", "lowered"):
            exact(f"{path} graph {field}", graph[field], saved.get(field, []))
        require(saved == {k: v for k, v in graph.items() if k != "inventory"},
                f"{path}: split graph differs from current source export")
    for split in Path(a.ast).glob("*.json"):
        if split.name not in filenames:
            entry = decode(split.read_text())["entry"]
            require(not entry.startswith(("specs/", "examples/")),
                    f"{entry}: unexpected or duplicate graph {split}")
    with tempfile.TemporaryDirectory() as tmp:
        batch = Path(tmp) / "inventory.jsonl"
        batch.write_text(data)
        output = checked([a.pipeline, "trcensus", str(batch)])
    rows = [decode(line) for line in output.splitlines() if line.startswith("{")]
    sources = indexed((r for r in rows if "entry" in r), "entry", "Lean entries")
    exact("Lean entries", paths, sources)
    verdicts = unique((((r["spec"], r["model"]), r) for r in rows if "spec" in r), "Lean models")
    models = {}
    for filename, path in filenames.items():
        g, src = graphs[path], sources[path]
        declared = unique(((x["Model"]["name"]["text"], x["Model"]["span"])
                           for x in g["files"][0]["ast"]["items"] if "Model" in x), path)
        require(list(declared) == src["declared"], f"{path}: parser model mismatch {declared}")
        ir = indexed(g["inventory"], "model", path)
        requests = indexed(src["requests"], "model", path)
        rewritten = unique(((m, i) for i, m in enumerate(g["models"])), path)
        for label, names in [("rewrite", rewritten), ("lowering", g["lowered"]), ("IR", ir)]:
            exact(f"{path} {label}", requests, names)
        for name in declared:
            require(name in requests, f"{path}: missing declared model {name}")
        laws = indexed(src["laws"], "alias", path)
        raw = (root / path).read_bytes()
        for name, request in requests.items():
            key = (path, name)
            require(key in verdicts, f"{path} {name}: missing Lean census")
            if laws and name in declared:
                included = [alias for alias, law in laws.items() if name in law["included"]]
                generated = name + "_laws"
                exact(f"{path} {generated}", included, ir.get(generated, {}).get("invariant", []))
                require(bool(included) == (generated in ir), f"{path}: inconsistent {generated}")
            m = reconcile(path, Path(a.ast) / filename, raw, request, verdicts[key],
                          ir[name], declared, laws)
            models[key] = m
    exact("Lean census", models, verdicts)
    require(models, "empty model inventory")
    print(f"Inventory: {len(paths)} entries, {len(models)} models, "
          f"{dict(Counter(q['kind'] for m in models.values() for q in m.claims.values()))}")
    return models


def lean_rows(where, aliases, pairs):
    # propsOf appends translation errors in request order. Both trcensus and
    # props print "?" for each inline refusal, after the translated properties.
    # Consume one inline identity per refusal, never join on the placeholder.
    inline = iter(a for a, q in aliases.items() if q.get("inline"))
    rows = []
    for alias, value in pairs:
        if alias == "?":
            alias = next(inline, None)
            require(alias and value, f"{where}: unexpected anonymous property")
        else:
            require(not aliases.get(alias, {}).get("inline"), f"{where}: unexpected alias {alias}")
        rows.append((alias, value))
    result = unique(rows, where)
    exact(where, aliases, result)
    return result


def reconcile(path, graph, raw, request, census, ir, declared, laws):
    name = request["model"]
    key = f"{path} {name}"
    claims = request["claims"]
    for kind in ("invariant", "step_property", "temporal", "refinement"):
        resolved = indexed((q for q in claims if q["kind"] == kind), "name", key)
        # Rust lowers each refinement to extra step and temporal predicates.
        actual = unique(((n, i) for i, n in enumerate(ir[kind])), key)
        if kind in ("step_property", "temporal"):
            actual = [n for n in actual if not any(n == r or n.startswith(r + ": ")
                                                   for r in ir["refinement"])]
        exact(f"{key} {kind} IR", resolved, actual)
    aliases = indexed((q for q in claims if q["kind"] == "temporal"), "alias", key)
    if census["ok"]:
        translated = [(n, None) for n in census["translated"]]
        outcomes = lean_rows(f"{key} Lean properties", aliases, translated + census["unsupported"])
        for alias, q in aliases.items():
            q["error"] = outcomes[alias]
    census["constrained"] = request["constrained"]
    fair = request["fairness"]
    require(fair or not ir["fairness"], f"{key}: unexpected IR fairness")
    # Lean expands quantified conditions, Rust may keep a single binder.
    settings = f"fair={int(fair)}/{census.get('fairness', '-')}/{ir['fairness']}"
    if request["bindings"]:
        values = [raw[lo:hi] for lo, hi in request["bindings"]]
        settings += " bindings=" + sha256(b"\0".join(values)).hexdigest()
    if name in declared:
        # Cases omitted by the limit belong to the parent, even if *no*
        # generated model exists. Never infer generation from a suffix alone.
        claims = claims + [dict(q, kind="law", file=path,
                                emitted=name in q["included"])
                           for q in laws.values()]
    else:
        parent = name.removesuffix("_laws")
        require(parent != name and parent in declared and laws, f"{key}: unexpected generated model")
        settings += f" parent={parent}"
        for q in claims:
            require(q["kind"] == "invariant" and q["name"] in laws,
                    f"{key}: unaccounted generated invariant {q}")
        # The parent's law record accounts for each generated invariant.
        claims = []
    def identity(q):
        module = "" if q["file"] == path else q["file"] + "::"
        location = f"@{q['offset']}" if q.get("inline") else ""
        return f"{q['kind']} {module}{q['name']}{location}"
    return Model(path, name, graph, settings, unique(((identity(q), q) for q in claims), key),
                 census, ir)


def report(cmd, cwd, key, tier):
    try:
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        return None
    lines = r.stdout.splitlines()
    require(len(lines) == 1, f"{key}: expected one {tier} result, got {len(lines)}: {r.stderr[-300:]}")
    try:
        return r.returncode, decode(lines[0])
    except ValueError as e:
        raise ValueError(f"{key}: invalid {tier} report: {e}") from e


def incomplete_lean(m, fallback):
    answers = {}
    for key, q in m.temporal.items():
        blocker = q.get("error") or m.blocker
        answers[key] = "unsupported:" + blocker if blocker else fallback
    return answers


def lean_results(m, result):
    if result is None:
        return "unknown:timeout", incomplete_lean(m, "unknown:timeout")
    code, out = result
    if "search" in out and code == 1:
        reason = "unknown:search " + out["search"]
        return reason, incomplete_lean(m, reason)
    require(out.get("model") == m.name and type(out.get("ok")) is bool
            and code == int(not out["ok"]), f"{m.key}: invalid Lean result {out}")
    aliases = indexed(m.temporal.values(), "alias", m.key)
    rows = lean_rows(m.key + " Lean results", aliases,
                     ((r["property"], r["verdict"]) for r in out["properties"]))
    why = out.get("why")
    require(not m.blocker or why == m.blocker, f"{m.key}: missing blocker {m.blocker}")
    answers = {}
    for key, q in m.temporal.items():
        v = rows[q["alias"]]
        if q["error"]:
            require(v == "not modelled: " + q["error"], f"{m.key} {key}: expected {q['error']}")
            status = "unsupported:" + q["error"]
        elif why and why != "safety not shown":
            require(v == "not shown", f"{m.key} {key}: {v} despite {why}")
            status = ("unsupported:" if m.blocker else "unknown:") + why
        else:
            status = {"holds": "established", "not shown": "unknown:not shown",
                      "not a checked shape": "unsupported:shape"}.get(v)
            require(status, f"{m.key} {key}: invalid Lean verdict {v}")
        answers[key] = status
    require(out["ok"] == (not why and all(v == "established" for v in answers.values())),
            f"{m.key}: inconsistent Lean aggregate")
    return ("ok" if out["ok"] else why or "open"), answers


def rust_results(m, result, aggregate, lean):
    require(result is not None, f"{m.key}: unknown:timeout, missing required Rust result")
    code, out = result
    require((out.get("version"), out.get("spec"), out.get("model")) == (1, m.source, m.name),
            f"{m.key}: wrong Rust report identity")
    o = out["outcome"]
    kind, name = o["kind"], o.get("name")
    exits = {"ok": 0, "assumption": 10, "deadlock": 11, "invariant": 12,
             "property": 13, "step_property": 13}
    require(exits.get(kind) == code, f"{m.key}: Rust exit {code}, outcome {o}")
    if kind in ("property", "step_property", "invariant"):
        category = "temporal" if kind == "property" else kind
        require(name in m.ir[category], f"{m.key}: unexpected Rust {kind} {name}")
    if kind == "ok":
        require(out.get("passed") is True and not name and out.get("seen_set") in
                ("plain", "keyed", "packed"), f"{m.key}: no affirmative Rust search evidence")
        # Stateless checks allow zero states and cannot request temporal properties.
        if m.temporal:
            distinct = out.get("distinct")
            require(type(distinct) is int and distinct > 0,
                    f"{m.key}: expected positive Rust distinct state count, got {distinct!r}")
    unchecked = out["unchecked"]
    require(isinstance(unchecked, list) and len(set(unchecked)) == len(unchecked)
            and set(unchecked) <= set(m.ir["temporal"]) and not (kind == "ok" and unchecked)
            and not (kind == "property" and name in unchecked),
            f"{m.key}: inconsistent Rust unchecked {unchecked}")
    refinement = (kind == "step_property" and name in m.ir["refinement"]) or (
        kind == "property" and any(name.startswith(r + ": ") for r in m.ir["refinement"]))
    require(aggregate != "ok" or kind == "ok" or refinement,
            f"{m.key}: Lean ok disagrees with Rust {o}")
    answers = {}
    for key, q in m.temporal.items():
        if kind == "property" and name == q["name"]:
            require(lean[key] != "established", f"{m.key} {key}: Rust violation disagrees with Lean")
            # A raw engine violation has no independently validated witness here.
            status = "unknown:reported violation"
        elif kind == "ok":
            status = "established:engine report"
        else:
            status = "unchecked:engine" if q["name"] in unchecked else "unchecked:early stop"
        answers[key] = status
    summary = kind + (" " + name if name else "")
    if unchecked:
        summary += " unchecked=" + ",".join(sorted(unchecked))
    return summary, answers


def observe(a, m, policy):
    if policy == "run":
        require(m.census["ok"], f"{m.key}: translator refusal {m.census.get('error')}")
        lr = report([a.pipeline, "props", m.graph, m.name], None, m.key, "Lean")
        aggregate, lean = lean_results(m, lr)
        rr = report([str(Path(a.spock_bin).resolve()), "check", m.source, "--model", m.name,
                     "--json", "--ignore-expect", "--no-cache"], a.spock, m.key, "Rust")
        engine, rust = rust_results(m, rr, aggregate, lean)
    else:
        require(policy == "slow" or (policy == "no-temporal" and not m.temporal)
                or (policy == "blocked" and m.blocker), f"{m.key}: invalid policy {policy}")
        engine = "unchecked:" + policy
        aggregate = "unsupported:" + m.blocker if m.blocker else engine
        lean = incomplete_lean(m, engine)
        rust = dict.fromkeys(m.temporal, engine)
    yield "model", policy + " " + m.settings, aggregate, engine
    for key, q in m.claims.items():
        if q["kind"] == "temporal":
            yield key, policy, lean[key], rust[key]
        else:
            reason = "outside temporal comparison"
            if q["kind"] == "law":
                reason = (f"{m.name}_laws {q['alias']}" if q["emitted"] else "enumeration limit")
            yield key, "inventory", "unchecked:" + reason, "unchecked:" + reason


def expectations(path, only):
    rows = {}
    with open(path) as f:
        for i, line in enumerate(f, 1):
            if line.startswith("#") or not line.strip():
                continue
            model, claim, policy, lean, rust = (s.strip() for s in line.split("|"))
            if only and only not in model:
                continue
            key = (model, claim)
            if key in rows:
                raise ValueError(f"{path}:{i}: duplicate {key} (first at {rows[key][0]})")
            rows[key] = i, (policy, lean, rust)
    return {k: row for k, (_, row) in rows.items()}


def compare(a, stem):
    scope = "investigative subset (cannot certify corpus)" if a.only else "full"
    print(f"Property scope: {scope}", flush=True)
    models = [m for m in inventory(a, stem).values() if not a.only or a.only in m.key]
    require(models, "empty property selection")
    expected = expectations(a.expected, a.only)
    exact("expected rows", [(m.key, claim) for m in models for claim in ["model", *m.claims]],
          expected)
    counts = [Counter(), Counter()]
    bad = 0
    for m in models:
        policy = expected[m.key, "model"][0].partition(" ")[0]
        try:
            actual = unique(((k, row) for k, *row in observe(a, m, policy)), m.key)
            exact(m.key, ["model", *m.claims], actual)
            for claim, row in actual.items():
                wanted = expected[m.key, claim]
                if tuple(row) != wanted:
                    bad += 1
                    print(f"{m.key} {claim}: expected {wanted}, observed {row}", file=sys.stderr)
                if claim == "model" or claim in m.temporal:
                    print(" | ".join([m.key, claim, *row]), flush=True)
                if claim in m.temporal:
                    for counter, status in zip(counts, row[1:]):
                        counter[status.partition(":")[0]] += 1
        except (KeyError, TypeError, AttributeError) as e:
            raise ValueError(f"{m.key}: {e}") from e
    require(not bad, f"{bad} property regression(s)")
    print(f"{scope}: {len(expected)} records match expectations")
    for tier, counter in zip(("Lean CLI", "Rust engine"), counts):
        unresolved = sum(counter.values()) - counter["established"] - counter["refuted"]
        totals = " ".join(f"{s}={counter[s]}" for s in
                          ("established", "refuted", "unknown", "unsupported", "unchecked"))
        print(f"{tier} temporal: {totals} unresolved={unresolved}")
    print("Model-wide semantic completion is not assessed by this differential.")
