# F0016 - Checking TLC refinements with the Lean certificate checker

- Status: Draft, rev 1. Built; this text describes what is built, and "Not yet" lists what
  isn't. Fork RFD; not proposed upstream.
- Author: Josh Vera
- Date: 2026-12-08
- Builds on: [F0014](F0014-effects-and-certificates.md) §2 (the `LiveOracle` check, the
  version-2 certificate layout, Spock's ranking), leslie-sim Part 6 (`LCert`, `LiveOracle`,
  `LGraph.check_iff`).
- Code: `formal/Cert/Cert/Explicit.lean`, `formal/Cert/TlcMain.lean` (exe `tlccert`), `tlc/`
  (dump, emitter, examples, CI driver), `.github/workflows/tlc-certificates.yml`.

## Purpose and scope

F0014's certificate checker is stated over an abstract `LiveOracle`: executable successor
enumeration, abstract step tests, fairness predicates, each with a soundness or completeness
obligation. F0014 instantiates it once, for Spock, through the Lean IR evaluator. This note
instantiates it a second time, for TLC, through state graphs that TLC dumps, and runs the
unchanged check (`LiveOracle.check`, `LGraph.check`) on refinements from tlaplus/Examples. The
claim it supports is narrow: the certificate interface does not depend on the checker that
produced the verdict. It does not make TLC's verdicts kernel-checked theorems about TLA+
specs: the dump is trusted (below).

## What a pass means

`certify w F := w.oracle.check (F.lcert w)` (`Explicit.lean`), where `w` is built from the dump
alone and `F` is the certificate file.

`certify_sound`: every path of the concrete graph (`Init ∧ □[Next]`, steps being edges,
self-loops being stutters) in which each concrete fairness instance holds, weakly or strongly
as declared, maps by the node map, up to stuttering, to a path of the abstract graph in which
each abstract fairness instance is weakly fair, and strongly fair where declared. It is
`LiveOracle.refines` applied to the oracle below, and depends on `propext`,
`Classical.choice` and `Quot.sound` only (printed in CI).

There is no `total` side condition: every oracle function is a total table lookup.

## The World (from the dump)

| `LiveOracle` field | TLC instance |
|---|---|
| `σ`, `τ`, `O` | `Nat`: concrete node, abstract node, abstract node |
| `concrete`, `abstract` | the dumped graphs: initial nodes; steps = distinct edge targets other than the source |
| `obs_c`, `obs_a` | the node map (concrete node to the abstract node its image prints as), the identity |
| `ι`, `A i` | per abstract fairness instance, edges `a → b`, `b ≠ a`, carrying its label |
| `enB i` | some such edge leaves the node |
| `κ`, `H k`, `HenB k` | the same for concrete fairness instances |
| `sf k`, `strong i` | declared per fairness condition in the example's JSON |

Every soundness and completeness field of `LiveOracle` holds by definition (`Explicit.lean`
proves `enabledB_iff`; the rest are `id`).

## How TLC produces the dump

Each example has two wrapper modules over an unmodified tlaplus/Examples spec, and a JSON
file naming them (`tlc/examples/*/`).

- The concrete wrapper `EXTENDS` the implementation and defines, per fairness condition
  `WF_vars(A(p))` or `SF_vars(A(p))` of its spec, `Fair_A(p) == Next /\ A(p)`, and
  `NextL == (\E p : Fair_A(p)) \/ ... \/ Next`. Since every `Fair_A(p)` implies `Next`,
  `NextL` and `Next` have the same steps, so the graph is the spec's; TLC labels each step of
  `Fair_A(p)` with `Fair_A(p1)` etc. (`-dump dot,actionlabels`), writing one edge per action
  and successor, so a step of several instances carries all their labels.
- `Abs == INSTANCE <abstract wrapper> WITH <the example's own substitutions>`, and
  `ALIAS [a |-> Abs!AbsState]`. TLC prints the alias as each node's label: the image of the
  state under the refinement mapping.
- The abstract wrapper `EXTENDS` the abstract spec, labels its fairness instances the same
  way, and defines `AbsState` as the record of its variables, `ALIAS [a |-> AbsState]`.
- `tlc/dump.py` runs TLC on both wrappers (one worker, no deadlock check), refuses configs
  with constraints, symmetry or a view, checks that the dot file has exactly TLC's count of
  distinct states, maps each concrete node to the abstract node whose label prints the same
  (and fails if two abstract nodes print alike, or an image is not a reachable abstract
  state), and writes the World. Instance labels become per-instance label lists.
- It also runs TLC's own check of the refinement (`PROPERTY Refines`, `Refines == Abs!Spec`
  with the spec's fairness) and records verdict and time, for comparison only.

`tlc/emit.py` writes the certificate in F0014's version-2 layout with node ids for states:
`rep` = the node's image, one two-state segment `[f(x), f(y)]` per edge, `q` = the abstract
instance enabled at the image, and the lexicographic ranking. The ranking is a port of
Spock's (`spock_engine/src/cert.rs`: iterative Tarjan over non-`C` edges, sinks first; weak,
`none` and strong levels). `emit.py` exits without a certificate when an edge's image is not
an abstract step or an instance has no ranking. `tlccert --world WORLD.json FILE` decodes the
World from the file's `world`, requires it to equal the given one, aligns the certificate with
the World's enumeration order as `spockcert` does, and runs `certify`.

## What is trusted

- TLC: that the dumped graphs are the specs' reachable state graphs (fingerprints as state
  identity, with TLC's collision estimate), that every edge is written with its action label,
  and that the ALIAS prints a value injectively. This is the status F0014's `partial`
  evaluator has: the specs `certify_sound` speaks of are defined by the dump.
- The wrappers: that the labelled `Fair_*` operators are the spec's fairness conditions, that
  the `INSTANCE ... WITH` substitution copies the example's refinement mapping, and that the
  fairness subscript is the tuple of all variables, so `<A>_vars` is "edge to a different
  node". All nine examples satisfy the last; none of it is checked mechanically.
- Fairness is proved of `A ∧ Next`, not of `A`. On the concrete side that is a weaker
  assumption (sound); on the abstract side a weaker conclusion where `A` has steps outside
  `Next`. In every example `A` is a disjunct, or a conjunct of one, of `Next`.
- An abstract instance that never labels an edge is absent from the World. It is never
  enabled at a reachable abstract state, so its fairness holds vacuously; but the World does
  not list it.
- `dump.py`'s parsing and `tlccert`'s JSON decoding and alignment; `tlccert` runs `certify` as
  compiled code.
- Binding: as with `spockcert --ir`, `--world` binds a pass to a dump; CI makes both with the
  same scripts, so this catches an edited file, not a dumper fault.

## Results

`tlc/run.sh` (`.github/workflows/tlc-certificates.yml`, run 48093683448 at e444e1f; TLC 2026.12.06 rev ee917f6, jar sha256 28db9aef…; tlaplus/Examples efba04f, tlapm
b161453, CommunityModules debd73d):

| refinement | concrete states / dumped edges | abstract states | fairness instances (spec / model) | TLC dump (s) | TLC's own check (s) | emit (s) | `tlccert` load / check (ms) | certificate (B/state) |
|---|---|---|---|---|---|---|---|---|
| TwoPhase ⇒ TCommit (3 RMs) | 288 / 1,145 | 34 | 0 / 0 | 0.58 + 0.42 | 0.50 | 0.02 | 1 / 0 | 100 |
| Paxos ⇒ Voting (3 acc., 2 values, ballots 0..1) | 3,921 / 23,562 | 599 | 0 / 0 | 1.77 + 1.45 | 3.21 | 0.09 | 14 / 5 | 113 |
| Paxos ⇒ Voting (ballots 0..2) | 185,369 / 1,361,379 | 6,752 | 0 / 0 | 19.87 + 1.96 | 70.21 | 3.84 | 955 / 300 | 134 |
| Voting ⇒ Consensus (ballots 0..1) | 599 / 3,123 | 3 | 0 / 0 | 0.95 + 0.58 | 1.34 | 0.03 | 2 / 0 | 134 |
| Peterson ⇒ Lock | 42 / 76 | 12 | 0 / 0 | 0.66 + 0.52 | 0.58 | 0.02 | 0 / 0 | 81 |
| Barriers ⇒ Barrier (N = 6) | 29,279 / 104,514 | 64 | 0 / 0 | 2.14 + 0.47 | 2.70 | 0.52 | 112 / 31 | 152 |
| EWD840 ⇒ SyncTerminationDetection (N = 3) | 302 / 2,271 | 9 | 1 / 1 | 0.69 + 0.47 | 0.68 | 0.03 | 2 / 1 | 165 |
| SchedulingAllocator ⇒ SimpleAllocator (3 clients, 2 resources) | 1,690 / 9,576 | 400 | 6 (3 strong) / 7 | 4.01 + 1.05 | 1.45 | 0.12 | 12 / 14 | 266 |
| LiveWriteThroughCache ⇒ LiveInternalMemory (2 procs, 1 addr, 2 values, QLen 1) | 5,196 / 36,576 | 288 | 2 / 5 (2 strong) | 1.86 + 0.62 | 1.95 | 0.29 | 38 / 22 | 226 |

- All nine pass with `--world`; TLC's own check of each refinement (with fairness) holds.
  "Dumped edges" counts TLC's labelled edges, self-loops included; certificate edges are the
  distinct non-self targets (491,535 for the large Paxos).
- A liveness-failing refinement: the cache with its strong helpers `SF_vars(RdMiss(p) \/
  DoWr(p))` made weak. TLC's own check reports the temporal property violated;
  `emit.py` finds no ranking and writes no certificate; the passing cache certificate, with
  the weakened world embedded, fails `tlccert`.
- 43 of 43 seeded wrong certificates and worlds fail (`tlc/mutants.py` on five examples:
  representative, edge, initial state, node state, levels, `q`, helper index; concrete
  fairness dropped, strong helpers weakened, one image moved).
- The concrete state counts of Barriers (29,279) and the live write-through cache (5,196)
  equal those of their Spock ports in F0014's corpus.
- Cost: for the 185k-state Paxos, dump + emit + check take 26 s against 70 s for TLC's own
  refinement check; the Lean check itself is about 1.3 s. A quadratic list lookup in the
  loader cost 113 s before it was fixed (F0014's `spockcert` loader has the same lookup).

## Not yet

- The dump is trusted. Removing it needs a Lean semantics of the TLA+ fragment (the
  counterpart of F0014's IR denotation), or a TLC-independent replay of the graph.
- Fairness subscripts other than all variables: the ALIAS can print each subscript, and the
  `angle` test compares those instead of node ids.
- Refinements with constraints or symmetry (EWD998, MCPaxos's symmetry): refused, as in
  F0014. F0015's renaming certificates are the route for symmetry.
- Scale: the certificate stores derivable `rep`, `seg` and `wit` (about 100-270 bytes per
  concrete state here); `dump.py` holds the dot file in memory.
- `tlc/mutants.py` repeats the certificate-level mutants of `ci/cert_mutants.py`; once PR 1
  lands both should import one module.
