#!/usr/bin/env python3
"""Spock/TLC differential (F0016): are two Worlds of one refinement isomorphic?

usage: differential.py [--bijection OUT.json] TLC_WORLD.json SPOCK_WORLD.json

With --bijection, an isomorphism found is written to OUT: for each kind of vertex (`C`, `A`,
`helper`, `spec`), the SPOCK_WORLD index of each TLC_WORLD index.

TLC_WORLD comes from tlc/dump.py (TLC's graphs, its ALIAS images); SPOCK_WORLD from
`spockworld` (Spock's graph, images by the Lean IR evaluator). Two Worlds mean the same
refinement problem when there is a bijection of concrete states, of abstract states, and of
fairness instances (spec with spec, helper with helper, strong with strong) that preserves
initial states, steps (distinct targets, no self-loops: `EGraph.next`), the map, and each
instance's steps (`angleB`). Node ids, label names and edge multiplicity are not compared,
since `certify` does not read them.

The search: colour refinement on the disjoint union of the two Worlds, then individualise a
vertex of the first and try the candidates of the second (backtracking), until the colouring
is discrete; the bijection it gives is then checked edge by edge. Different colour counts
prove the Worlds not isomorphic. Exit 0: isomorphic, with the bijection checked; 1: not.
"""
import json, sys, time
from collections import Counter

sys.setrecursionlimit(10000)


def structure(w):
    """Vertices with initial colours and coloured directed edges for one World."""
    col, edges, ids = [], [], {}

    def vertex(c):
        col.append(c)
        return len(col) - 1

    def side(g, kind, insts, ikind):
        n = len(g["succ"])
        init = set(g["init"])
        vs = [vertex((kind, i in init)) for i in range(n)]
        iv = [vertex((ikind, x["strong"])) for x in insts]
        ids[kind], ids[ikind] = vs, iv
        by_label = {}
        for k, x in enumerate(insts):
            for l in x["labels"]:
                by_label.setdefault(l, []).append(k)
        for s, row in enumerate(g["succ"]):
            labs = {}
            for t, l in row:
                if t != s:
                    labs.setdefault(t, set()).update(by_label.get(l, ()))
            for t, ks in labs.items():
                if ks:
                    e = vertex((kind + "-step",))
                    edges.extend([(vs[s], e, "src"), (e, vs[t], "dst")])
                    edges.extend((e, iv[k], "inst") for k in ks)
                else:
                    edges.append((vs[s], vs[t], "next"))
        return vs

    cv = side(w["concrete"], "C", w["helpers"], "helper")
    av = side(w["abstract"], "A", w["spec"], "spec")
    edges.extend((cv[s], av[a], "map") for s, a in enumerate(w["map"]))
    return col, edges, ids


class Union:
    def __init__(self, w1, w2):
        c1, e1, self.ids1 = structure(w1)
        c2, e2, self.ids2 = structure(w2)
        self.n1 = len(c1)
        self.n = len(c1) + len(c2)
        self.base = c1 + c2
        self.adj = [[] for _ in range(self.n)]
        for off, es in ((0, e1), (self.n1, e2)):
            for s, t, k in es:
                self.adj[s + off].append((k, 1, t + off))
                self.adj[t + off].append((k, -1, s + off))
        self.edges = (set((s, t, k) for s, t, k in e1), set((s, t, k) for s, t, k in e2))

    def refine(self, colour):
        """Stable colouring from `colour` (a list of ints)."""
        ncol = len(set(colour))
        while True:
            sig = [(colour[v], tuple(sorted((k, d, colour[u]) for k, d, u in self.adj[v])))
                   for v in range(self.n)]
            ids = {}
            new = [ids.setdefault(s, len(ids)) for s in sig]
            if len(ids) == ncol:
                return new
            colour, ncol = new, len(ids)

    def balanced(self, colour):
        return Counter(colour[:self.n1]) == Counter(colour[self.n1:])

    def search(self, colour, budget):
        """A discrete balanced colouring refining `colour`, or None."""
        if not self.balanced(colour):
            return None
        cells = Counter(colour[:self.n1])
        multi = [c for c, k in cells.items() if k > 1]
        if not multi:
            return colour
        c = min(multi, key=lambda c: cells[c])
        x = next(v for v in range(self.n1) if colour[v] == c)
        fresh = max(colour) + 1
        for y in (v for v in range(self.n1, self.n) if colour[v] == c):
            budget[0] -= 1
            if budget[0] < 0:
                return None
            trial = list(colour)
            trial[x] = trial[y] = fresh
            got = self.search(self.refine(trial), budget)
            if got is not None:
                return got
        return None

    def bijection(self, colour):
        """For each kind of vertex the World has (C, A, helper, spec), the second World's
        index of each of the first World's."""
        at = {colour[v]: v - self.n1 for v in range(self.n1, self.n)}
        out = {}
        for kind, vs in self.ids1.items():
            back = {v: k for k, v in enumerate(self.ids2[kind])}
            out[kind] = [back[at[colour[v]]] for v in vs]
        return out

    def verify(self, colour):
        """Check that the discrete colouring is an isomorphism (not only a colour match)."""
        at = {colour[v]: v for v in range(self.n1, self.n)}
        f = [at[colour[v]] - self.n1 for v in range(self.n1)]
        if any(self.base[v] != self.base[f[v] + self.n1] for v in range(self.n1)):
            return False
        image = {(f[s], f[t], k) for s, t, k in self.edges[0]}
        return image == self.edges[1]


def main():
    args = sys.argv[1:]
    out = None
    if args[:1] == ["--bijection"]:
        out, args = args[1], args[2:]
    w1, w2 = (json.load(open(p)) for p in args[:2])
    t0 = time.time()
    u = Union(w1, w2)
    kinds = {}
    start = u.refine([kinds.setdefault(c, len(kinds)) for c in u.base])
    sizes = lambda w: (len(w["concrete"]["succ"]), len(w["abstract"]["succ"]),
                       len(w["spec"]), len(w["helpers"]))
    head = (f"concrete/abstract states, spec/helper instances: TLC {sizes(w1)}, "
            f"Spock {sizes(w2)}")
    if not u.balanced(start):
        d = Counter(start[:u.n1]) - Counter(start[u.n1:])
        print(f"NOT isomorphic ({head}): colour refinement separates them "
              f"({sum(d.values())} vertices of the TLC World unmatched)")
        sys.exit(1)
    done = u.search(start, [100000])
    ok = done is not None and u.verify(done)
    print(f"{'isomorphic' if ok else 'NOT isomorphic (no bijection found)'} ({head}); "
          f"{len(set(start[:u.n1]))} colour classes before individualising; "
          f"{time.time() - t0:.1f} s")
    if ok and out:
        json.dump(u.bijection(done), open(out, "w"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
