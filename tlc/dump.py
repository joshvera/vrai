#!/usr/bin/env python3
"""Dump the state graphs of a TLA+ refinement with TLC (F0016).

usage: [TLA_LIBRARY=DIR] dump.py EXAMPLE.json EXAMPLES_CHECKOUT TLA2TOOLS_JAR OUT_WORLD.json

TLA_LIBRARY: extra modules, such as tlapm's library/ for specs that EXTEND TLAPS.

EXAMPLE.json names two wrapper modules in its directory over a tlaplus/Examples spec: the
concrete one (`concrete`) and the abstract one (`abstract`), each checked with the config of
its own name unless `concrete_cfg`/`abstract_cfg` names another. Each wrapper EXTENDS its spec,
defines one operator per fairness condition, `Op(p) == Next /\\ A(p)`, adds them as
disjuncts of `Next` (so the graph is unchanged and TLC labels the steps of each fairness
instance with the operator's name and arguments), and an ALIAS `[a |-> ...]`: in the abstract
wrapper the abstract state, in the concrete one its image under the refinement mapping. TLC
explores each wrapper (`-dump dot,actionlabels`); this script reads both graphs, maps each
concrete node to the abstract node whose ALIAS prints the same, and writes the World that
`tlccert` checks. The dump is trusted: nothing here is checked by Lean.
"""
import json, os, re, shutil, subprocess, sys, tempfile, time

REFUSED = re.compile(r"^\s*(CONSTRAINTS?|ACTION_CONSTRAINTS?|SYMMETRY|VIEW)\b", re.M)
NODE = re.compile(r'^(-?\d+) \[label="((?:[^"\\]|\\.)*)"(.*)\];?\s*$')
EDGE = re.compile(r'^(-?\d+) -> (-?\d+) \[label="((?:[^"\\]|\\.)*)"')


def run_tlc(jar, work, module, cfgname):
    cfg = open(os.path.join(work, cfgname + ".cfg")).read()
    if REFUSED.search(cfg):
        sys.exit(f"{module}.cfg: constraints, symmetry or a view: the graph would not be the spec's")
    dot = os.path.join(work, cfgname + ".dot")
    t0 = time.time()
    out = subprocess.run(
        ["java", "-XX:+UseParallelGC", "-Xss16m"]
        + ([f"-DTLA-Library={os.environ['TLA_LIBRARY']}"] if os.environ.get("TLA_LIBRARY") else [])
        + ["-cp", jar, "tlc2.TLC", "-deadlock",
         "-noGenerateSpecTE", "-workers", "1", "-metadir", os.path.join(work, "states", module),
         "-config", cfgname + ".cfg", "-dump", "dot,actionlabels", dot, module],
        cwd=work, capture_output=True, text=True)
    secs = time.time() - t0
    if out.returncode != 0 or "Model checking completed. No error has been found." not in out.stdout:
        sys.exit(f"TLC on {module} failed:\n{out.stdout[-3000:]}\n{out.stderr[-2000:]}")
    m = re.search(r"states generated (\d+) distinct states found 0 states left on queue",
                  out.stdout.replace(",", ""))
    rev = re.search(r"TLC2 Version (.*)", out.stdout)
    return dot, int(m.group(1)), secs, rev.group(1).strip() if rev else "?"


def reference(jar, work, module, cfgname):
    """TLC's own check of the refinement (PROPERTY), for comparison: verdict and time."""
    t0 = time.time()
    out = subprocess.run(
        ["java", "-XX:+UseParallelGC", "-Xss16m"]
        + ([f"-DTLA-Library={os.environ['TLA_LIBRARY']}"] if os.environ.get("TLA_LIBRARY") else [])
        + ["-cp", jar, "tlc2.TLC", "-deadlock", "-noGenerateSpecTE", "-workers", "1",
           "-metadir", os.path.join(work, "states", cfgname), "-config", cfgname + ".cfg", module],
        cwd=work, capture_output=True, text=True)
    secs = round(time.time() - t0, 2)
    if "Model checking completed. No error has been found." in out.stdout:
        return {"verdict": "holds", "tlc_seconds": secs}
    if re.search(r"^Error: .*violated", out.stdout, re.M):
        return {"verdict": "violated", "tlc_seconds": secs}
    sys.exit(f"TLC's reference check {cfgname} failed:\n{out.stdout[-3000:]}")


def norm(label):
    return " ".join(label.replace("\\n", " ").split())


def read_dot(path, distinct):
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
        n = NODE.match(line)
        if n:
            k = node(n.group(1))
            label[k] = norm(n.group(2))
            if "style = filled" in n.group(3):
                init.append(k)
    if len(ids) != distinct or len(label) != distinct:
        sys.exit(f"{path}: {len(ids)} nodes, {len(label)} labelled, TLC found {distinct}")
    return len(ids), label, init, edges


def alias_value(label, path):
    if not label.startswith("a = "):
        sys.exit(f"{path}: the ALIAS must be [a |-> ...]: {label[:80]}")
    return label[len("a = "):]


def main():
    ex_path, examples, jar, out = sys.argv[1:5]
    ex_dir = os.path.dirname(os.path.abspath(ex_path))
    ex = json.load(open(ex_path))
    work = tempfile.mkdtemp(prefix="tlcdump-")
    try:
        for src in ex["sources"]:
            sd = os.path.join(examples, src)
            for f in os.listdir(sd):
                if f.endswith(".tla"):
                    shutil.copy(os.path.join(sd, f), work)
        for f in os.listdir(ex_dir):
            if f.endswith((".tla", ".cfg")):
                shutil.copy(os.path.join(ex_dir, f), work)
        graphs, stats = {}, {}
        for side in ("concrete", "abstract"):
            dot, distinct, secs, rev = run_tlc(jar, work, ex[side], ex.get(side + "_cfg", ex[side]))
            graphs[side] = read_dot(dot, distinct)
            stats[side] = {"states": distinct, "edges": len(graphs[side][3]), "tlc_seconds": round(secs, 2)}
            stats["tlc"] = rev
        if "reference_cfg" in ex:
            stats["reference"] = reference(jar, work, ex["concrete"], ex["reference_cfg"])
    finally:
        shutil.rmtree(work, ignore_errors=True)
    labels = sorted({l for g in graphs.values() for (_, _, l) in g[3]})
    lid = {l: i for i, l in enumerate(labels)}

    def graph(side):
        n, _, init, edges = graphs[side]
        succ = [[] for _ in range(n)]
        for s, t, l in edges:
            succ[s].append([t, lid[l]])
        return {"init": sorted(set(init)), "succ": succ}

    an, alab, _, _ = graphs["abstract"]
    by_value = {}
    for k in range(an):
        v = alias_value(alab[k], ex["abstract"])
        if v in by_value:
            sys.exit(f"{ex['abstract']}: two abstract nodes print as {v[:80]}")
        by_value[v] = k
    cn, clab, _, _ = graphs["concrete"]
    mapping = []
    for k in range(cn):
        v = alias_value(clab[k], ex["concrete"])
        if v not in by_value:
            sys.exit(f"concrete node {k}: its image {v[:200]} is not a reachable abstract state")
        mapping.append(by_value[v])

    def insts(conds):
        out = []
        for c in conds:
            mine = [l for l in labels if l == c["op"] or l.startswith(c["op"] + "(")]
            out += [{"name": l, "labels": [lid[l]], "strong": c["strong"]} for l in mine]
        return out

    world = {
        "version": 1,
        "name": ex["name"],
        "stats": stats,
        "labels": labels,
        "concrete": graph("concrete"),
        "abstract": graph("abstract"),
        "map": mapping,
        "spec": insts(ex["spec"]),
        "helpers": insts(ex["helpers"]),
    }
    json.dump(world, open(out, "w"), separators=(",", ":"))
    print(f"{ex['name']}: concrete {cn} states, abstract {an} states, "
          f"{len(world['spec'])} spec fairness instances, {len(world['helpers'])} helpers; "
          f"TLC {stats['concrete']['tlc_seconds']} s + {stats['abstract']['tlc_seconds']} s; "
          f"TLC's own check: {stats.get('reference', {}).get('verdict', '-')} "
          f"in {stats.get('reference', {}).get('tlc_seconds', '-')} s")


if __name__ == "__main__":
    main()
