"""F0019 temporal regression accounting. No model theorem or counterexample replay.

The source tree, fresh export and Lean census determine the corpus keys.
Pinned testbed requests outside that corpus carry no checker evidence.
A short CLI name is usable only after checking a bijection with the resolved names in that model.
"""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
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
    ir: dict | None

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
        for label, names in [("rewrite", rewritten), ("lowering", g["lowered"])]:
            exact(f"{path} {label}", requests, names)
        # The exporter emits one IR exactly when concrete lowering succeeded.
        exact(f"{path} IR", [n for n, why in g["lowered"].items() if why is None], ir)
        for name in declared:
            require(name in requests, f"{path}: missing declared model {name}")
        laws = indexed(src["laws"], "alias", path)
        raw = (root / path).read_bytes()
        for name, request in requests.items():
            key = (path, name)
            if name not in ir:
                why = g["lowered"][name]
                require(name in declared and not laws and key not in verdicts
                        and why and why == request.get("rustRefusal") and request.get("leanRefusal"),
                        f"{path} {name}: inconsistent concrete refusal")
                claims = request["claims"]
                require(all(q["kind"] in ("invariant", "step_property") and q["file"] == path
                            for q in claims), f"{path} {name}: unsupported source-only request")
                settings = "constrained" if request["constrained"] else ""
                models[key] = Model(path, name, Path(a.ast) / filename, settings,
                                    unique(((q["kind"] + " " + q["name"], q) for q in claims), key),
                                    request, None)
                continue
            require(key in verdicts, f"{path} {name}: missing Lean census")
            if laws and name in declared:
                included = [alias for alias, law in laws.items() if name in law["included"]]
                generated = name + "_laws"
                exact(f"{path} {generated}", included, ir.get(generated, {}).get("invariant", []))
                require(bool(included) == (generated in ir), f"{path}: inconsistent {generated}")
            m = reconcile(path, Path(a.ast) / filename, raw, request, verdicts[key],
                          ir[name], declared, laws)
            models[key] = m
    exact("Lean census", [k for k, m in models.items() if m.ir is not None], verdicts)
    require(models, "empty model inventory")
    print(f"Inventory: {len(paths)} entries, {len(models)} models, "
          f"{dict(Counter(q['kind'] for m in models.values() for q in m.claims.values()))}")
    return models


def lean_rows(where, aliases, pairs):
    result = unique(pairs, where)
    require("?" not in result, f"{where}: unexpected anonymous property")
    exact(where, aliases, result)
    for alias, q in aliases.items():
        if q.get("inline"):
            require(alias == f"{q['name']}@{q['offset']}", f"{where}: wrong inline identity {alias}")
            require(result[alias], f"{where}: missing refusal for {alias}")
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
    if request["constrained"]:
        settings += " constrained"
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
    if m.ir is None:
        require(policy == "unlowered", f"{m.key}: no concrete IR")
        yield "model", (policy + " " + m.settings).strip(), (
            "unsupported:" + m.census["leanRefusal"]), "unsupported:" + m.census["rustRefusal"]
        for key in m.claims:
            yield key, "inventory", "unchecked:no concrete IR", "unchecked:no concrete IR"
        return
    if policy == "run":
        lr = report([a.pipeline, "props", m.graph, m.name], None, m.key, "Lean")
        if m.census["ok"]:
            aggregate, lean = lean_results(m, lr)
        else:
            # Still check Rust on untranslatable fairness. Other refusals need the blocked policy.
            require(m.census["error"].startswith("translator: the model's fairness is not modelled ("),
                    f"{m.key}: translator refusal {m.census['error']}")
            require(lr == (1, {"rejected": m.census["error"]}), f"{m.key}: inconsistent refusal {lr}")
            aggregate = "unsupported:" + m.blocker
            lean = incomplete_lean(m, aggregate)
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
    with open(path) as f:
        return parse_expectations(path, only, f)


def parse_expectations(path, only, lines):
    rows = {}
    for i, line in enumerate(lines, 1):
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


INVENTORY = "ci/props_inventory.txt"
EXPLANATIONS = "ci/props_explanations.txt"
ITEMS = "docs/review/items.toml"
STATUS = {"established": "checked", "refuted": "checked", "unsupported": "refused",
          "unknown": "unknown", "unchecked": "omitted"}
TIERS = ("lean", "rust")
KINDS = ("invariant", "step_property", "law", "temporal", "refinement")
SCOPES = {
    "C1": "safety (invariants, steps and laws)",
    "C2": "all temporal requests, including shapes beyond weak fairness of next",
    "C3": "all refinements",
    "C4": "all corpus requests",
    "C5": "lowering of safety requests (invariants, steps and laws)",
    "C6": "examples/effects",
    "C7": "trace examples (sensor_trace and ewd998_chan trace)",
    "C8": "pinned redb model",
    "C9": "pinned raft-rs models",
    "C10": "pinned consensus, exact 0.18 migration in specs/consensus.spock",
}


def claim_scopes(manifest):
    claims = indexed(manifest["claim"], "id", ITEMS)
    items = indexed(manifest["item"], "id", ITEMS)
    external = []
    for cid, claim in claims.items():
        require(cid in SCOPES and claim["items"], f"{cid}: missing inventory scope")
        sources = [items[k] for k in claim["items"]]
        if cid in ("C8", "C9"):
            require(all(i["repo"] == "testbed" for i in sources)
                    and len({i["rev"] for i in sources}) == 1, f"{cid}: inconsistent pins")
            models = [f"testbed@{i['rev']}/{i['file']} {i['decl'][6:]}" for i in sources
                      if i.get("decl", "").startswith("model ")]
            require(models, f"{cid}: missing pinned model")
            external.extend((m, cid) for m in models)
        elif cid == "C10":
            require([(i["repo"], i["rev"], i["file"]) for i in sources] ==
                    [("testbed", "4fe6f53", "specs/paxos/consensus.spock")],
                    "C10: recheck the consensus pin")
        else:
            require(all(i["repo"] == "vrai" for i in sources), f"{cid}: review model scope")
    return claims, unique(external, ITEMS)


def corpus_claims(model, kind):
    # C1-C7 cite generic Lean declarations, not particular model instances.
    # Use overlapping populations. Membership does not assert theorem applicability.
    yield "C4"
    if kind == "temporal":
        yield "C2"
    elif kind == "refinement":
        yield "C3"
    else:
        yield "C1"
        yield "C5"
    if model.startswith("examples/effects/"):
        yield "C6"
    if model.startswith("examples/sensor_trace.spock ") or model == "specs/ewd998_chan.spock trace":
        yield "C7"
    if model.startswith("specs/consensus.spock "):
        yield "C10"


def model_instance(model, settings):
    bindings = [field for field in settings.split() if field.startswith("bindings=")]
    if not bindings:
        return model
    require(len(bindings) == 1 and re.fullmatch(r"bindings=[0-9a-f]{64}", bindings[0]),
            f"{model}: invalid bindings fingerprint")
    return f"{model} {bindings[0]}"


def headline_inventory(ledger, manifest, bootstrap=False):
    claims, external = claim_scopes(manifest)
    rows = []
    counts = {cid: [Counter(), Counter()] for cid in claims}
    seen_external = set()
    for (model, prop), (policy, lean, rust) in sorted(ledger.items()):
        if prop == "model":
            require(not model.startswith("testbed@"), f"unexpected external model row: {model}")
            continue
        kind, _, name = prop.partition(" ")
        require(kind in KINDS and name, f"{model}: invalid property {prop}")
        gaps = []
        if model.startswith("testbed@"):
            require(model in external and policy == "external" and
                    lean == rust == "unchecked:legacy effects", f"invalid external row: {model}")
            seen_external.add(model)
            ids = [external[model]]
            gaps.append("legacy effects")
        else:
            settings, _, _ = ledger[model, "model"]
            ids = sorted(corpus_claims(model, kind), key=lambda cid: int(cid[1:]))
            require(set(ids) <= claims.keys(), f"{model} {prop}: missing headline in {ITEMS}")
            if kind == "temporal":
                gaps.append("antecedent")
            if "constrained" in settings.split():
                gaps.append("constrained closure")
            model = model_instance(model, settings)
        statuses = [STATUS[s.partition(":")[0]] for s in (lean, rust)]
        for cid in ids:
            for counter, status in zip(counts[cid], statuses):
                counter[status] += 1
        rows.append(" | ".join([",".join(ids), model, prop, *statuses, ", ".join(gaps) or "-"]))
    require(rows, "empty property inventory")
    if not bootstrap:
        exact("pinned models", external, seen_external)
    lines = [
        "# Generated by python3 ci/elabdiff.py props-inventory --write",
        "# Requested = named and inline ledger rows. Totals overlap across claims.",
        "# Only the temporal differential is counted. Other suites and proofs are out of scope.",
        "# Checked = decisive CLI observation by that tier. See ci/props_expected.txt for reasons.",
        "# Gaps (#163): antecedent non-vacuity where applicable and constrained machine closure",
        "# are unchecked even when a property is checked. Legacy effects are outside this run.",
        "# claim | requested | Lean checked refused unknown omitted | Rust checked refused unknown omitted | scope",
    ]
    for cid, tiers in counts.items():
        n = sum(tiers[0].values())
        require(n or (bootstrap and cid in ("C8", "C9")), f"{cid}: empty property inventory")
        totals = [" ".join(str(c[s]) for s in ("checked", "refused", "unknown", "omitted"))
                  for c in tiers]
        lines.append(" | ".join([f"# {cid}", str(n), *totals, SCOPES[cid]]))
    lines.append("# claims | entry model [bindings=SHA256] | requested property | Lean | Rust | gaps")
    return "\n".join(lines + rows) + "\n"


def records(data):
    for line in data.splitlines():
        if line.strip() and not line.startswith("#"):
            yield [s.strip() for s in line.split("|")]


def dispositions(data, legacy_ledger=None):
    results = []
    for ids, model, prop, lean, rust, _ in records(data):
        require(lean in STATUS.values() and rust in STATUS.values(), f"bad status for {model} {prop}")
        if legacy_ledger is not None and not model.startswith("testbed@"):
            model = model_instance(model, legacy_ledger[model, "model"][0])
        for cid in ids.split(","):
            results.append(((cid, model, prop), (lean, rust)))
    require(results, "empty property inventory")
    return unique(results, INVENTORY)


def explanations(data):
    notes = []
    for cid, model, prop, tier, loss, reason, issue in records(data):
        key = cid, model, prop, tier, loss
        require(cid in SCOPES and model and prop and reason and re.fullmatch(r"#[1-9][0-9]*", issue),
                f"{key}: expected a claim, property, reason and issue number")
        require((tier == "both" and loss == "removed") or
                (tier in TIERS and loss in ("refused", "unknown", "omitted")), f"invalid loss {key}")
        notes.append((key, (reason, issue)))
    return unique(notes, EXPLANATIONS)


def check_losses(previous, current, notes):
    losses = []
    for key, before in previous.items():
        if key not in current:
            losses.append((*key, "both", "removed"))
            continue
        for tier, old, new in zip(TIERS, before, current[key]):
            if old == "checked" and new != old:
                losses.append((*key, tier, new))
    errors = ["unexplained loss: " + " | ".join(k) for k in losses if k not in notes]
    require(not errors, "\n".join(errors))


def inventory_baseline(root, base):
    import tomllib

    def git(*args):
        return checked(["git", *args], root)

    require(base and base.strip(), "empty comparison base")
    rev = git("rev-parse", "--verify", "--end-of-options", base + "^{commit}").strip()

    def base_ledger():
        path = f"{rev}:ci/props_expected.txt"
        return parse_expectations(path, None, git("show", path).splitlines())

    if git("ls-tree", rev, "--", INVENTORY):
        snapshot = git("show", f"{rev}:{INVENTORY}")
        # The first snapshot omitted bindings. Recover only its instance names
        # from the same revision, retaining the historical scopes and outcomes.
        legacy = base_ledger() if "# claims | entry model | requested property" in snapshot else None
        return dispositions(snapshot, legacy), explanations(git("show", f"{rev}:{EXPLANATIONS}"))

    # First rollout only. Protect the merged PR 178 rows too.
    require(not git("log", "-1", "--format=%H", rev, "--", INVENTORY), "missing base inventory")
    manifest = tomllib.loads(git("show", f"{rev}:{ITEMS}"))
    return dispositions(headline_inventory(base_ledger(), manifest, bootstrap=True)), {}


def check_consensus(root: Path) -> None:
    # The full testbed file is in the review packet. Keep its original byte pin.
    packet = (root / "docs/review/headline-claims.md").read_bytes()
    excerpt = packet.partition(b"<!-- item: paxos.consensus -->")[2]
    pinned = excerpt.partition(b"```rust\n")[2].partition(b"```")[0]
    require(sha256(pinned).hexdigest() == "82713e196e139caa6bf9f61c61a8f8daccdc093873489dd4236be6eff10086d9",
            "C10: review excerpt differs from testbed@4fe6f53")

    # Spock rejects pipe closures. Reproduce only this file's formatter edits so
    # any additional change to the corpus, including whitespace, still fails.
    migrated = pinned.replace(b"{ v for v: Value }", b"{v for v: Value}")
    migrated = migrated.replace(b"any v: Value { State { chosen: {v} } }",
                                b"any v: Value {\n            State { chosen: {v} }\n        }")
    migrated = migrated.replace(b"|s: State| !s.chosen.is_empty()", b"fn(s: State) { !s.chosen.is_empty() }")
    require((root / "spock/specs/consensus.spock").read_bytes() == migrated,
            "C10: corpus copy differs from the migration of testbed@4fe6f53")


def check_inventory(path, ledger, base, write=False):
    import tomllib

    root = Path(path).resolve().parents[1]
    manifest = tomllib.loads((root / ITEMS).read_text())
    generated = headline_inventory(ledger, manifest)
    if any(c["id"] == "C10" for c in manifest["claim"]):
        check_consensus(root)
    if write:
        (root / INVENTORY).write_text(generated)
        return
    previous, old_notes = inventory_baseline(root, base)
    notes = explanations((root / EXPLANATIONS).read_text())
    check_losses(previous, dispositions(generated), notes.keys() - old_notes.keys())
    require((root / INVENTORY).read_text() == generated,
            f"stale {INVENTORY}, run python3 ci/elabdiff.py props-inventory --write")
    print(generated.split("# claims |")[0].rstrip())


def compare(a, stem):
    scope = "investigative subset (cannot certify corpus)" if a.only else "full"
    print(f"Property scope: {scope}", flush=True)
    models = [m for m in inventory(a, stem).values() if not a.only or a.only in m.key]
    require(models, "empty property selection")
    ledger = expectations(a.expected, a.only)
    expected = {k: v for k, v in ledger.items() if not k[0].startswith("testbed@")}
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
    if a.inventory_base is not None:
        require(not a.only, "a subset cannot certify headline coverage")
        check_inventory(a.expected, ledger, a.inventory_base)
    print(f"{scope}: {len(expected)} records match expectations")
    for tier, counter in zip(("Lean CLI", "Rust engine"), counts):
        unresolved = sum(counter.values()) - counter["established"] - counter["refuted"]
        totals = " ".join(f"{s}={counter[s]}" for s in
                          ("established", "refuted", "unknown", "unsupported", "unchecked"))
        print(f"{tier} temporal: {totals} unresolved={unresolved}")
    print("Model-wide semantic completion is not assessed by this differential.")
