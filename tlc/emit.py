#!/usr/bin/env python3
"""Emit a liveness certificate for a TLC World (F0016).

usage: emit.py [--force] WORLD.json OUT.json

--force writes a certificate even where it would refuse (a `none` level where no ranking
exists, segments that are no abstract steps), for tests that the checker rejects it.

Reads the World `dump.py` wrote and writes {"world", "certificate"}: the certificate in the
version-2 layout of F0014 (`formal/Cert`, `LCert`), with graph nodes for states. Per node its
image (`rep`); per edge the abstract segment [f(x), f(y)]; per spec fairness instance `q`
(its action enabled at the node's image) and the lexicographic ranking that `LGraph.check`
wants, built as spock's `cert.rs` builds it: Tarjan's components over the edges that are not
the instance's steps, sinks first. Nothing here is trusted: `tlccert` checks all of it. Exits
1, with no certificate, when some instance has no ranking (a fair concrete path avoids that
abstract action forever) or an edge's image is not an abstract step.
"""
import json, sys


def angle(succ, ls, s, t):
    return t != s and any(e[0] == t and e[1] in ls for e in succ[s])


def enabled(succ, ls, s):
    return any(e[0] != s and e[1] in ls for e in succ[s])


def steps(succ, s):
    seen, out = set(), []
    for t, _ in succ[s]:
        if t != s and t not in seen:
            seen.add(t)
            out.append(t)
    return out


def components(n, nxt, taken, nodes):
    """Tarjan's SCCs of `nodes` over edges e of nxt[m] with not taken[m][e], sinks first."""
    member = [False] * n
    for m in nodes:
        member[m] = True
    def edges(m):
        return [t for e, t in enumerate(nxt[m]) if member[t] and not taken[m][e]]
    NONE = -1
    index, low, on = [NONE] * n, [0] * n, [False] * n
    stack, out, nxt_i = [], [], 0
    for root in nodes:
        if index[root] != NONE:
            continue
        frames = [(root, edges(root), 0)]
        index[root] = low[root] = nxt_i; nxt_i += 1
        stack.append(root); on[root] = True
        while frames:
            v, es, done = frames[-1]
            if done < len(es):
                frames[-1] = (v, es, done + 1)
                w = es[done]
                if index[w] == NONE:
                    index[w] = low[w] = nxt_i; nxt_i += 1
                    stack.append(w); on[w] = True
                    frames.append((w, edges(w), 0))
                elif on[w]:
                    low[v] = min(low[v], index[w])
                continue
            frames.pop()
            if frames:
                u = frames[-1][0]
                low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                scc = []
                while True:
                    w = stack.pop(); on[w] = False; scc.append(w)
                    if w == v:
                        break
                out.append(sorted(scc))
    return out


def rank(n, nxt, inst, helpers, nodes, out, name):
    """Appends a level to each of `nodes` (cert.rs `Ranker::rank`)."""
    for r, scc in enumerate(components(n, nxt, inst["taken"], nodes)):
        inside = set(scc)
        def never_taken(h):
            return all(inst["taken"][m][e] or t not in inside or not h["taken"][m][e]
                       for m in scc for e, t in enumerate(nxt[m]))
        pick = next((k for k, h in enumerate(helpers)
                     if all(h["enabled"][m] for m in scc) and never_taken(h)), None)
        if pick is not None:
            for m in scc:
                out[m].append([r, pick])
            continue
        if inst["strong"] and not any(inst["enabled"][m] for m in scc):
            for m in scc:
                out[m].append([r, None])
            continue
        pick = next((k for k, h in enumerate(helpers) if h["strong"]
                     and any(h["enabled"][m] for m in scc) and never_taken(h)), None)
        if pick is None and FORCE:
            for m in scc:
                out[m].append([r, None])
            continue
        if pick is None:
            sys.exit(f"no ranking for {name} at node {scc[0]}: a fair concrete path can "
                     f"avoid its step forever, so the refinement's liveness fails")
        for m in scc:
            out[m].append([r, pick])
        rank(n, nxt, inst, helpers, [m for m in scc if not helpers[pick]["enabled"][m]], out, name)


FORCE = "--force" in sys.argv


def refuse(msg):
    if not FORCE:
        sys.exit(msg)


def main():
    wpath, out = [a for a in sys.argv[1:] if a != "--force"]
    w = json.load(open(wpath))
    csucc, asucc, f = w["concrete"]["succ"], w["abstract"]["succ"], w["map"]
    n = len(csucc)
    nxt = [steps(csucc, s) for s in range(n)]
    for s in range(n):
        for t in nxt[s]:
            if f[t] != f[s] and not any(e[0] == f[t] for e in asucc[f[s]]):
                refuse(f"edge {s} -> {t}: its image {f[s]} -> {f[t]} is not an abstract step")
    if any(f[s] not in w["abstract"]["init"] for s in w["concrete"]["init"]):
        refuse("an initial state's image is not an abstract initial state")
    helpers = [{"strong": h["strong"],
                "enabled": [enabled(csucc, h["labels"], s) for s in range(n)],
                "taken": [[angle(csucc, h["labels"], s, t) for t in nxt[s]] for s in range(n)]}
               for h in w["helpers"]]
    sys.setrecursionlimit(10000)
    fairness = []
    for i, a in enumerate(w["spec"]):
        inst = {"strong": a["strong"],
                "enabled": [enabled(asucc, a["labels"], f[s]) for s in range(n)],
                "taken": [[angle(asucc, a["labels"], f[s], f[t]) for t in nxt[s]] for s in range(n)]}
        levels = [[] for _ in range(n)]
        nodes = [s for s in range(n) if inst["strong"] or inst["enabled"][s]]
        rank(n, nxt, inst, helpers, nodes, levels, a["name"])
        fairness.append({"fairness": i, "name": a["name"], "strong": a["strong"],
                         "q": inst["enabled"], "levels": levels})
    depth = max((len(l) for fa in fairness for l in fa["levels"]), default=0)
    cert = {
        "version": 2,
        "nodes": [{"state": s, "rep": f[s]} for s in range(n)],
        "init": sorted(w["concrete"]["init"]),
        "edges": [[{"to": t, "seg": [f[s], f[t]], "wit": [0] * len(w["spec"])} for t in nxt[s]]
                  for s in range(n)],
        "fairness": fairness,
        "helpers": [{"name": h["name"], "strong": h["strong"]} for h in w["helpers"]],
        "depth": depth,
    }
    json.dump({"world": w, "certificate": cert}, open(out, "w"), separators=(",", ":"))
    print(f"{w['name']}: certificate with {n} nodes, {sum(map(len, nxt))} edges, depth {depth}")


if __name__ == "__main__":
    main()
