#!/usr/bin/env python3
"""Dump the state graphs of a TLA+ refinement with TLC (F0016).

usage: [TLA_LIBRARY=DIR] dump.py [--mutant] EXAMPLE.json EXAMPLES_CHECKOUT TLA2TOOLS_JAR OUT_WORLD.json

TLA_LIBRARY: extra modules, such as tlapm's library/ for specs that EXTEND TLAPS.

EXAMPLE.json names two wrapper modules in its directory over a tlaplus/Examples spec: the
concrete one (`concrete`) and the abstract one (`abstract`), each checked with the config of
its own name unless `concrete_cfg`/`abstract_cfg` names another, and the config under which
TLC itself checks the refinement (`reference_cfg`: SPECIFICATION S, PROPERTY I!T). A wrapper
EXTENDS its spec and gives an ALIAS `[a |-> ...]`: in the abstract wrapper the abstract
state, in the concrete one its image under the refinement mapping. The fairness is not
written here: fairness.py derives the conditions of S and T from SANY's semantic tree and
writes the modules TLC explores (`-dump dot,actionlabels`), in which each condition's action
is a labelled disjunct of `Next` (the graph is unchanged, and TLC labels the steps of each
fairness instance with the operator's name and arguments). This script reads both graphs,
maps each concrete node to the abstract node whose ALIAS prints the same (a fresh abstract
node with no steps when none does), and writes the World that `tlccert` checks.

EXAMPLE.json also declares the conditions it expects, `helpers` (concrete) and `spec`
(abstract), each `{"fairness": formula, "instances": n}`: the derived lists must equal them,
so a change of the spec's fairness is a change of the example. --mutant (tla_mutants.py)
skips that comparison and allows a condition instances that label no step.

The dump is trusted: nothing here is checked by Lean.
"""
import json, os, re, shutil, sys, tempfile, time

import fairness

DECLARED = {"helpers": "concrete", "spec": "abstract"}  # EXAMPLE.json key -> side
REFUSED = re.compile(r"^\s*(CONSTRAINTS?|ACTION_CONSTRAINTS?|SYMMETRY|VIEW)\b", re.M)
NODE = re.compile(r'^(-?\d+) \[label="((?:[^"\\]|\\.)*)"(.*)\];?\s*$')
EDGE = re.compile(r'^(-?\d+) -> (-?\d+) \[label="((?:[^"\\]|\\.)*)"')


def run_tlc(jar, work, module, cfgname):
    cfg = open(os.path.join(work, cfgname + ".cfg")).read()
    if REFUSED.search(cfg):
        sys.exit(f"{module}.cfg: constraints, symmetry or a view: the graph would not be the spec's")
    dot = os.path.join(work, cfgname + ".dot")
    t0 = time.time()
    out = fairness.java(jar, "tlc2.TLC", [
        "-deadlock", "-noGenerateSpecTE", "-workers", "1", "-metadir", os.path.join(work, "states", module),
        "-config", cfgname + ".cfg", "-dump", "dot,actionlabels", dot, module], work)
    secs = time.time() - t0
    if "Invariant FairSubL is violated" in out.stdout:
        sys.exit(f"{module}: a fairness action is enabled where its conjunction with Next is not "
                 f"(FairSubL): the theorem's fairness of Next /\\ A is weaker than the spec's")
    if out.returncode != 0 or "Model checking completed. No error has been found." not in out.stdout:
        why = [l for l in out.stdout.splitlines() if l.startswith("Error") or "Attempted to" in l]
        sys.exit(f"TLC on {module} failed: {' | '.join(why[:4])}\n{out.stdout[-3000:]}\n{out.stderr[-2000:]}")
    text = out.stdout.replace(",", "")
    m = re.search(r"(\d+) states generated (\d+) distinct states found 0 states left on queue", text)
    i = re.search(r"Finished computing initial states: (\d+) (?:distinct )?states? generated", text)
    rev = re.search(r"TLC2 Version (.*)", out.stdout)
    counts = {"distinct": int(m.group(2)), "generated": int(m.group(1)), "initial": int(i.group(1))}
    return dot, counts, secs, rev.group(1).strip() if rev else "?", out.stdout


def reference(jar, work, module, cfgname):
    """TLC's own check of the refinement (PROPERTY), for comparison: verdict and time."""
    t0 = time.time()
    out = fairness.java(jar, "tlc2.TLC", [
        "-deadlock", "-noGenerateSpecTE", "-workers", "1",
        "-metadir", os.path.join(work, "states", cfgname), "-config", cfgname + ".cfg", module], work)
    secs = round(time.time() - t0, 2)
    m = re.search(r"(\d+) distinct states found 0 states left on queue", out.stdout.replace(",", ""))
    states = int(m.group(1)) if m else None
    if "Model checking completed. No error has been found." in out.stdout:
        return {"verdict": "holds", "tlc_seconds": secs, "states": states}
    if re.search(r"^Error: .*violated", out.stdout, re.M):
        return {"verdict": "violated", "tlc_seconds": secs, "states": states}
    sys.exit(f"TLC's reference check {cfgname} failed:\n{out.stdout[-3000:]}")


def norm(label):
    return " ".join(label.replace("\\n", " ").split())


def read_dot(path, counts):
    ids, label, init, edges = {}, {}, [], []
    def node(fp):
        if fp not in ids:
            ids[fp] = len(ids)
        return ids[fp]
    for line in open(path):
        line = line.strip()
        e = EDGE.match(line)
        if e:
            edges.append((node(e.group(1)), node(e.group(2)), e.group(3)))
            continue
        if " -> " in line:
            sys.exit(f"{path}: an edge line that does not parse: {line[:120]}")
        n = NODE.match(line)
        if n:
            k = node(n.group(1))
            label[k] = norm(n.group(2))
            if "style = filled" in n.group(3):
                init.append(k)
    distinct = counts["distinct"]
    if len(ids) != distinct or len(label) != distinct:
        sys.exit(f"{path}: {len(ids)} nodes, {len(label)} labelled, TLC found {distinct}")
    # TLC counts every generated successor (and each initial state) once; the dump writes one
    # edge per successor generated, so a dropped or doubled edge shows here.
    if len(edges) != counts["generated"] - counts["initial"]:
        sys.exit(f"{path}: {len(edges)} edges, but TLC generated {counts['generated']} states "
                 f"of which {counts['initial']} initial")
    return len(ids), label, init, edges


def alias_value(label, path):
    if not label.startswith("a = "):
        sys.exit(f"{path}: the ALIAS must be [a |-> ...]: {label[:80]}")
    return label[len("a = "):]


def main():
    args = sys.argv[1:]
    mutant = args[:1] == ["--mutant"]
    ex_path, examples, jar, out = args[mutant:mutant + 4]
    ex_dir = os.path.dirname(os.path.abspath(ex_path))
    ex = json.load(open(ex_path))
    work = tempfile.mkdtemp(prefix="tlcdump-")
    try:
        fairness.stage(ex, ex_dir, examples, work)
        sides = fairness.prepare(jar, work, ex)
        graphs, stats, conds = {}, {}, {}
        for side, s in sides.items():
            dot, counts, secs, rev, printed = run_tlc(jar, work, s.module, s.cfg)
            graphs[side] = read_dot(dot, counts)
            stats[side] = {"states": counts["distinct"], "edges": len(graphs[side][3]), "tlc_seconds": round(secs, 2)}
            stats["tlc"] = rev
            sizes = fairness.instance_counts(printed, len(s.conditions))
            conds[side] = [dict(c, instances=n) for c, n in zip(s.conditions, sizes)]
        ref = stats["reference"] = reference(jar, work, ex["concrete"], ex["reference_cfg"])
        # The labelled spec's graph is the spec's: same states (when TLC explored them all).
        if ref["verdict"] == "holds" and ref["states"] != stats["concrete"]["states"]:
            sys.exit(f"the labelled spec has {stats['concrete']['states']} states, "
                     f"the spec {ref['states']}")
    except fairness.Refused as e:
        sys.exit(f"fairness refused: {e}")
    finally:
        shutil.rmtree(work, ignore_errors=True)
    stats["fairness"] = {}
    for key, side in DECLARED.items():
        derived = [{"fairness": c["fairness"], "instances": c["instances"]} for c in conds[side]]
        stats["fairness"][key] = derived
        if not mutant and ex.get(key) != derived:
            sys.exit(f"fairness refused: {os.path.basename(ex_path)} declares \"{key}\": "
                     f"{json.dumps(ex.get(key))}, but the {side} spec's fairness is "
                     f"{json.dumps(derived)}")
    labels = sorted({l for g in graphs.values() for (_, _, l) in g[3]})
    lid = {l: i for i, l in enumerate(labels)}

    def graph(side):
        n, _, init, edges = graphs[side]
        succ = [[] for _ in range(n)]
        for s, t, l in edges:
            succ[s].append([t, lid[l]])
        if side == "abstract":
            succ += [[] for _ in range(extra)]
        return {"init": sorted(set(init)), "succ": succ}

    an, alab, _, _ = graphs["abstract"]
    by_value = {}
    for k in range(an):
        v = alias_value(alab[k], ex["abstract"])
        if v in by_value:
            sys.exit(f"{ex['abstract']}: two abstract nodes print as {v[:80]}")
        by_value[v] = k
    cn, clab, _, _ = graphs["concrete"]
    # An image that is no reachable abstract state gets a fresh abstract node with no steps,
    # not initial: the refinement fails, and the certificate check says where.
    mapping, extra = [], 0
    for k in range(cn):
        v = alias_value(clab[k], ex["concrete"])
        if v not in by_value:
            by_value[v] = an + extra
            extra += 1
        mapping.append(by_value[v])
    stats["unreachable_images"] = extra

    def insts(side):
        # Each condition must label exactly as many instances as its domains have elements:
        # an instance that labels no step would otherwise drop out of the World, and with
        # it the fairness the theorem states.
        side_labels = {l for (_, _, l) in graphs[side][3]}
        out, claimed = [], set()
        for c in conds[side]:
            mine = sorted(l for l in side_labels if l == c["op"] or l.startswith(c["op"] + "("))
            # A mutant (tla_mutants.py) may disable an instance everywhere: its condition is
            # then vacuous, so fewer labelled instances are allowed there, never more.
            if len(mine) != c["instances"] and not (mutant and len(mine) < c["instances"]):
                sys.exit(f"{side} fairness {c['op']}: {len(mine)} labelled instances, "
                         f"its domains have {c['instances']}: {mine[:6]} ({c['fairness']})")
            claimed.update(mine)
            out += [{"name": f"{l}: {c['fairness']}", "labels": [lid[l]], "strong": c["strong"]} for l in mine]
        stray = sorted(l for l in side_labels if l.startswith("Fair_") and l not in claimed)
        if stray:
            sys.exit(f"{side}: Fair_ labels no condition claims: {stray[:6]}")
        return out

    world = {
        "version": 1,
        "name": ex["name"],
        "stats": stats,
        "labels": labels,
        "concrete": graph("concrete"),
        "abstract": graph("abstract"),
        "map": mapping,
        "spec": insts("abstract"),
        "helpers": insts("concrete"),
    }
    json.dump(world, open(out, "w"), separators=(",", ":"))
    print(f"{ex['name']}: concrete {cn} states, abstract {an} states, "
          f"{len(world['spec'])} spec fairness instances, {len(world['helpers'])} helpers; "
          f"TLC {stats['concrete']['tlc_seconds']} s + {stats['abstract']['tlc_seconds']} s; "
          f"TLC's own check: {stats['reference']['verdict']} in {stats['reference']['tlc_seconds']} s")


if __name__ == "__main__":
    main()
