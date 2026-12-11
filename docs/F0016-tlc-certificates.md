# F0016 - Checking TLC refinements with the Lean certificate checker

- Status: Draft, rev 5. Built; this text describes what is built, and "Not yet" lists what
  isn't. Fork RFD; not proposed upstream.
- F0018 M12 retired the checker of spock's own certificates (`spockcert`, `ci/certs.sh`,
  `ci/cert_mutants.py`), which this text names for comparison. Nothing here changes:
  `tlccert`, `spockworld` and the differential stay, and `spock check --certificate` still
  writes the version 3 file that the differential reads.
- Review (Fable, `research/tlc-certs/` in the project files): rev 1 3/5. It found no false
  pass, verified the wrappers against upstream and TLC's labels against `ENABLED`, and found
  that a fairness condition matching no label was dropped silently. Rev 2 applies its fixes
  1 to 4 and 6. Rev 2 3.5/5, then 4/5 with the differential, TLA+ mutants and `live_iff`;
  rev 3 (World-level completeness, fair mutants, Spock's ranking transported) 4.5/5.
  Rev 5 answers finding F3 of the adversarial review (`research/vrai-adversarial/`): the
  fairness conditions, their strengths and instance counts are derived from the specs' `Spec`
  formulas (`tlc/fairness.py`) instead of typed into the example files, `reference_cfg` is
  mandatory, and TLC checks that each abstract fairness action is a sub-action of `Next`
  where it is enabled.
- Author: Josh Vera
- Date: 2026-12-08, revised 2026-12-09
- Builds on: [F0014](F0014-effects-and-certificates.md) §2 (the `LiveOracle` check, the
  version-2 certificate layout, Spock's ranking), leslie-sim Part 6 (`LCert`, `LiveOracle`,
  `LGraph.check_iff`).
- Code: `formal/Cert/Cert/Explicit.lean`, `formal/Cert/Cert/ExplicitComplete.lean`, `formal/Cert/Cert/ExplicitBehaviour.lean`,
  `formal/Cert/TlcMain.lean` (exe `tlccert`), `formal/Cert/SpockWorld.lean` (exe
  `spockworld`), `tlc/` (fairness derivation, dump, emitter, mutants, differential, transport, examples, CI
  drivers), `.github/workflows/tlc-certificates.yml`.

## Purpose and scope

F0014's certificate checker is stated over an abstract `LiveOracle`: executable successor
enumeration, abstract step tests, fairness predicates, each with a soundness or completeness
obligation. F0014 instantiates it once, for Spock, through the Lean IR evaluator. This note
instantiates it a second time, for TLC, through state graphs that TLC dumps, and runs the
unchanged check (`LiveOracle.check`, `LGraph.check`) on refinements from tlaplus/Examples. The
claim it supports is narrow: `Explicit.lean` has nothing TLC-specific, so labelled state graphs
plus a state mapping, from TLC here, suffice for certificates that the unchanged check accepts
or rejects, within the restrictions below (fairness subscripts over all variables, no
constraints, symmetry or views). TLC
produces the graphs only; the ranking comes from a port of Spock's ranker, and TLC's own
liveness verdict is not an input (it is compared, below). It does not make TLC's verdicts
kernel-checked theorems about TLA+ specs: the dump is trusted.

The instance uses a fragment of the interface: `O = τ`, `obs_a = id`, every segment has two
states `[f(s), f(t)]`, every `wit` is 0, and every soundness or completeness obligation of the
oracle holds by definition. The Spock instance shares the first three (`obs_a = id`,
two-state segments); only its oracle obligations are nontrivial (they rest on the IR
evaluator). Neither instance exercises a smaller observation type or longer segments.

## What a pass means

`certify w F := w.oracle.check (F.lcert w) && w.oracle.nonvacuous (F.lcert w) (List.finRange _)`
(`Explicit.lean`), where `w` is built from the dump alone and `F` is the certificate file. The
second conjunct is the non-vacuity check `SpockCert.certify` runs (`Closure.lean`): the
concrete graph has an initial node, and its fairness is machine closed on the certificate
graph.

`certify_sound`: every path of the concrete graph (`Init ∧ □[Next]`, steps being edges,
self-loops being stutters) in which each concrete fairness instance holds, weakly or strongly
as declared, maps by the node map, up to stuttering, to a path of the abstract graph in which
each abstract fairness instance is weakly fair, and strongly fair where declared. It is
`LiveOracle.refines` applied to the oracle below, and depends on `propext`,
`Classical.choice` and `Quot.sound` only (printed in CI).

A pass is not vacuous. `certify_fair_extension`: every finite prefix of a path of the concrete
graph extends to a path in which each concrete fairness instance holds. `certify_nonvacuous`:
some path satisfies the fairness hypothesis and has the abstract path `certify_sound` promises.
`certify_closure_iff_reachable` and `certify_not_closed`: on a certificate that passes the
`LiveOracle` check and the reachability test, the machine-closure test fails exactly when a
finite path of the concrete graph has no fair extension; the dump's tests are exact
(`World.exact`), so this has no evaluator hypothesis. Before this check the `LiveOracle` check
alone passed the empty certificate for a dump with no initial node
(`ExplicitExamples.noInit_check`), about which `certify_sound` says nothing
(`noInit_vacuous`); `certify` now rejects every certificate for it (`certify_init`,
`noInit_never_passes`). The phantom of the Spock instance (a fair action that is enabled and is
no step of `next`) has no counterpart in a dump: a fairness instance is a set of labelled edges
of the concrete graph, so its steps are graph steps (`World.H_next`). The nearest dump, a graph
that never steps with a label no edge carries, has a fair path and no certificate
(`ExplicitExamples.phantom_never_passes`). On a dump the machine-closure conjunct
never fails: `mcB_of_check` proves the test passes for every `World` and every certificate
that passes the `LiveOracle` check, with or without an initial node, because a fairness
instance is labelled edges and so a subaction of `next` (`LGraph.machineClosed_of_subaction`).
So `certify w F` holds iff the `LiveOracle` check passes and the concrete graph has an initial
node (`certify_iff`): on a dump the non-vacuity check is "init is non-empty" plus a closure
conjunct that provably holds. The conjunct is kept because `certify` runs the same
`LiveOracle.nonvacuous` as `SpockCert.certify`, where it can fail. Consequently
`certify_not_closed` has contradictory hypotheses on a dump and `certify_closure_iff_reachable`
relates two statements that both hold; `tlccert` prints no "not machine closed" verdict. This
is a statement about the dump as read: the fairness instances in the dump's JSON are derived
from the formulas TLC checked ("How TLC produces the dump"), by scripts that Lean does not
check.

There is no `total` side condition: every oracle function is a total table lookup. But
`decodeWorld` checks no ranges: an out-of-range map entry reads as abstract node 0 and a
missing row as no steps, so a malformed World has a meaning. That is part of the trusted dump.

## The World (from the dump)

| `LiveOracle` field | TLC instance |
|---|---|
| `σ`, `τ`, `O` | `Nat`: concrete node, abstract node, abstract node |
| `concrete`, `abstract` | the dumped graphs: initial nodes; steps = distinct edge targets other than the source |
| `obs_c`, `obs_a` | the node map (concrete node to the abstract node its image prints as), the identity |
| `ι`, `A i` | per abstract fairness instance, edges `a → b`, `b ≠ a`, carrying its label |
| `enB i` | some such edge leaves the node |
| `κ`, `H k`, `HenB k` | the same for concrete fairness instances |
| `sf k`, `strong i` | `WF` or `SF` of the condition in the spec formula, read from SANY's semantic tree |

Every soundness and completeness field of `LiveOracle` holds by definition (`Explicit.lean`
proves `enabledB_iff`; the rest are `id`).

## How TLC produces the dump

Each example has two wrapper modules over an unmodified tlaplus/Examples spec, three or more
configs, and a JSON file naming them (`tlc/examples/*/`).

- The reference config (`reference_cfg`, mandatory) is the refinement as TLC checks it:
  `SPECIFICATION S`, `PROPERTY P`. The concrete wrapper `EXTENDS` the implementation and
  defines `Abs == INSTANCE <abstract wrapper> WITH <the example's own substitutions>`,
  `P == Abs!T`, and `ALIAS [a |-> Abs!AbsState]`. TLC prints the alias as each node's label:
  the image of the state under the refinement mapping. The abstract wrapper `EXTENDS` the
  abstract spec and defines `AbsState` as the record of its variables,
  `ALIAS [a |-> AbsState]`. A wrapper defines no fairness and no next-state relation, and a
  dump config gives constants and the ALIAS only.
- `tlc/fairness.py` derives both sides' fairness from the formulas TLC checks. It runs SANY
  (`tla2sany.xml.XMLExporter` of the pinned jar) on each wrapper, finds `S`, and `T` from
  `P`'s body (which must be an operator of an INSTANCE of the abstract wrapper), and unfolds
  each, through definitions without parameters and conjunctions, into initial predicates,
  one `[][Next]_v`, and fairness conditions `WF_v(A)` or `SF_v(A)`, possibly under
  `\A x \in D` (several bound variables and nested quantifiers allowed). Strength is the
  operator (`$WF`, `$SF`) in the semantic tree. It refuses, without a World: any other
  conjunct (`\EE`, `[]<>`, `\E`, a condition under a definition with parameters or through
  an INSTANCE with substitutions), an unbounded or tuple quantifier, a domain that depends on
  an outer bound variable, and a subscript, of the box or of a condition, that is not a tuple
  (of tuples, through definitions) of variables containing every variable of the module:
  `tlccert` reads `<A>_v` as a step that changes the node.
- For each side it writes the module TLC dumps, `<wrapper>_L`, which `EXTENDS` the wrapper:
  per condition k, `FairAct_k(x) == A`, `FairDom_k_j == D_j`,
  `Fair_k(x) == FairNextL /\ FairAct_k(x)`; `FairInitL`, `FairNextL`, `FairVarsL` (the spec's
  initial predicates, `Next`, and box subscript); `NextL`, the disjunction of
  `\E x \in FairDom_k_j : Fair_k(x)` for each k and `FairNextL`; and
  `SpecL == FairInitL /\ [][NextL]_FairVarsL`. Since every `Fair_k(x)` implies `FairNextL`,
  `NextL` and `Next` have the same steps, so the graph is the spec's; TLC labels each step
  of `Fair_k(x)` with `Fair_k(c1)` etc. (`-dump dot,actionlabels`), writing one edge per
  action and successor, so a step of several instances carries all their labels.
- The definitions that copy source text (`FairAct_k`, `FairDom_k_j`, `FairInitL`,
  `FairNextL`, `FairVarsL`) are not trusted to mean what the text meant where it stood: SANY
  parses the written module, the spec is derived again in it, and each copy's body must be
  the same semantic tree as the part of the spec it came from (locations ignored, bound
  variables matched, a LET compared with its body). A name that is `LOCAL` in the spec and
  another operator in the wrapper is refused this way. The rest of the written module is a
  fixed template over these names.
- Instance counts are computed, not declared: the written module has, per condition,
  `ASSUME PrintT(<<"fairness-domains", k, Cardinality(FairDom_k_j), ...>>)`, and the number
  of instances is the product TLC prints. The dump fails unless the condition's operator
  labels exactly that many instances on its side, and on a `Fair_*` label no condition
  claims.
- On the abstract side the written module also states
  `FairSubL == \A x \in D : ENABLED <<A>>_v => ENABLED <<Next /\ A>>_v` for every
  condition, and TLC checks it as an invariant of the abstract graph while dumping. The
  theorem's conclusion is fairness of `Next /\ A`; with `FairSubL` that is the spec's
  `WF_v(A)` or `SF_v(A)` on the abstract graph, because the two actions have the same steps
  there and the same enabledness at every reachable state.
- The example JSON still lists the conditions, as an expectation: `helpers` and `spec`, each
  entry `{"fairness": "\\A p \\in Proc : SF_vars(RdMiss(p) \\/ DoWr(p))", "instances": 2}`
  (the source text on one line, and the count). The derived lists must equal them, in order;
  the World is built from the derived lists only. So a change of a spec's fairness upstream,
  or of the derivation, fails the dump until the example is changed too.
- `tlc/dump.py` runs TLC on both written modules (one worker, no deadlock check), refuses
  configs with constraints, symmetry or a view, and checks the dot file against TLC's counts:
  as many nodes as distinct states, as many edges as generated successors (generated minus
  initial states), no unparsed edge line. It maps each concrete node to the abstract node
  whose label prints the same; it fails if two abstract nodes print alike, and gives an image
  that is no reachable abstract state a fresh abstract node with no steps, so the check
  rejects it.
- It runs TLC's own check under the reference config, records verdict and time, and requires
  the spec's state count to equal the written module's. `tlc/run.sh` requires that verdict
  to be "holds" for every example that gets a certificate and "violated" for every example
  expected to get none.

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
- TLC's label format: instance granularity comes from the printed parameter list
  (`Fair_Return(c1)`); a TLC that printed bare operator names would merge instances (the
  computed instance counts would catch it).
- Derived, no longer typed in (rev 5): which actions are fair on each side, weakly or
  strongly, under which quantifiers, how many instances each has, the `Fair_*` operators and
  `NextL`, the initial predicate and next-state relation of the dumped graphs, that every
  subscript is all variables, and that each abstract fairness action is a sub-action of
  `Next` where enabled. The derivation is `tlc/fairness.py`, SANY and TLC: trusted code, not
  checked by Lean. `certify_sound` still cannot tell an honest fairness list from a wrong
  one (the review's `TlcMislabel.lean`); what changed is that the list has one source, the
  formulas TLC checks, and no hand copy that can differ from it.
- Still written by hand per example, and trusted: the reference config (that `S` and `P`
  are the refinement meant), the `INSTANCE ... WITH` substitution (that it is the example's
  refinement mapping; TLC's own check uses the same one, so it does not catch a wrapper that
  states a different refinement), `AbsState` and the ALIAS (that the record lists every
  abstract variable; an omitted variable would merge abstract states, which the dump refuses
  only when two reachable abstract nodes then print alike), and the constants and overrides
  (`Ballot <-[Voting] MCBallot`, `NoVal = NoVal`) of the reference config. The review
  checked these by hand against upstream; none of it is checked mechanically, with one
  exception: that the three TLC runs of an example use the same constants.
  `fairness.check_constants` refuses a concrete dump config whose `CONSTANT` assignments
  and overrides are not exactly the reference config's, and an abstract dump config with
  an entry the reference config does not have (it declares fewer constants, so its entries
  must be a subset). Before, a dump config could replace an operator (`Flip <- Flip2`) and
  the World of the narrower spec was named after the spec TLC checked. Not detected: an
  override the abstract config leaves out.
- `fairness.py`'s reading of SANY's tree: that level at most 1 marks an initial predicate,
  that `$WF`, `$SF`, `$BoundedForall`, `$ConjList`, `$SquareAct` and `$Tuple` are the
  operators it takes them for, and that the fixed template around the checked copies is
  right. The negative tests below exercise each refusal; they are tests, not a proof.
- Fairness is proved of `A /\ Next`, not of `A`. On the concrete side that is a weaker
  assumption (sound). On the abstract side it is the spec's fairness given `FairSubL`, which
  TLC checks on the reachable abstract states; TLC's evaluation of `ENABLED` is trusted
  there. Without that check the pipeline is unsound against TLC: the fixture
  `tlc/negatives/base` with `Hi`'s `Next == T(1) \/ (x = 0 /\ T(0))` and `WF_x(T(v))` gets a
  certificate `tlccert` passes while TLC's own check of the refinement is violated (`T(0)`
  stays enabled at `x = 1`, where `Next /\ T(0)` is not; the last case of
  `tlc/fairness_negatives.py`, run by hand with `FairSubL` left out); with the check the dump
  is refused.
- An instance that labels no edge is refused (the labelled instances must be as many as the
  domains' elements). Under `--mutant` (`tla_mutants.py`) it is allowed and is then absent
  from the World: it is never enabled with `Next` at a reachable state, so its fairness
  holds vacuously.
- `dump.py`'s parsing, and `tlccert`'s decoding of the World (`decodeWorld`, and
  `SpockIR.Json`). The certificate's decoding and alignment are not trusted: a wrong alignment
  can only fail the check. `tlccert` runs `certify` as compiled code; no Lean theorem about a
  given file is produced.
- The TLC jar: CI checks its sha256, since the v1.8.0 release it comes from is rolling.
- Binding: as with `spockcert --ir`, `--world` binds a pass to a dump; CI makes both with the
  same scripts, so this catches an edited file, not a dumper fault.

## The two instances side by side

| | Spock (F0014, `Spock.lean`) | TLC (this note, `Explicit.lean`) |
|---|---|---|
| States `σ`, `τ`; observations `O` | IR values; `O = τ` | graph nodes (`Nat`); `O = τ` |
| Mapping `obs_c` | the `via` function, evaluated | the dumped node map |
| Segments | two states `[f(s), f(t)]` | two states `[f(s), f(t)]` |
| Oracle obligations (`inits_complete`, `nextB_sound`, `enB_complete`, ...) | by the evaluator's definitions, `partial` | by definition (table lookups) |
| `Exact` (completeness's hypotheses) | holds as far as the evaluator renders the IR | `World.exact`, proved |
| Extra side condition | `total` (no evaluator error), `certify_total` | none; `decodeWorld` unchecked |
| Fairness | `<a>` with a `changes` view | `<A>_vars` with `vars` all variables, of `A ∧ Next` |
| Ranking | `cert.rs` | `emit.py`, a port of `cert.rs` |
| Trusted | front end, IR evaluator, decoders | TLC's dump, SANY, `fairness.py`, `dump.py`, the wrappers' mapping and ALIAS, configs |
| Refused | constraints, symmetry, views | the same |

Both instances use the same fragment of the interface; neither exercises longer segments or an
observation type smaller than the abstract state. `World.exact` gives the TLC instance the
completeness corollary `TlcCert.live_iff` (`LiveOracle.live_iff`): on a certificate whose
safety part passes and whose nodes are reachable, a ranking for an instance exists exactly
when every lifted fair concrete behavior has that instance's progress property, as the
certificate's `q` and flags define it. That is per instance and given `F`. The World-level
statement is `TlcCert.certify_iff_refines` (`Cert/ExplicitComplete.lean`): some certificate
passes `certify` exactly when `World.Refines` holds: every initial node maps to an abstract
initial node, every step from a reachable node maps to an abstract step or a stutter, there is
an initial node, and on every concrete behavior (`Init ∧ □[Next]`) on which each helper is fair
as declared, the image behavior satisfies each spec instance's WF (SF where strong).
`certify_complete` builds the canonical certificate (`emit.py`'s shape, `q` = enabledness at
the image, levels by `LiveOracle.live_complete`, noncomputably); no well-formedness of the dump
is assumed. `World.Refines` is the behavioural notion, not a proxy for it:
`World.refines_iff_behavioural` (`Cert/ExplicitBehaviour.lean`) proves it equivalent to fair
stuttering refinement of the dumped graphs (`World.Behavioural`: an initial node exists, and
every concrete behavior fair in every helper has an abstract behavior, fair in every spec
instance, that equals its image up to stuttering, the conclusion of `certify_sound`), so
`certify_iff_behavioural`: some certificate passes exactly when the dumped refinement holds
under the given mapping. Since the abstract side never needs extra steps, this is TLA+'s
`Spec ⇒ Abs!Spec` read literally: `certify_iff_direct` says some certificate passes exactly
when the concrete graph has an initial node and the image of every helper-fair concrete
behavior is itself a fair abstract behavior. The initial-node rider is a deliberate deviation:
TLA+ implication holds vacuously for a spec with no behaviors, and `certify` rejects that.
Scope: completeness is for a given state-function mapping (`obs_a = id`, two-state segments),
on the finite dumped graphs, and asserts that a certificate exists (noncomputably); it says
nothing about refinements that need auxiliary variables or a smaller observation type, nor
about the general `LiveOracle` rule. The
converse direction takes fair behaviors through any reachable step from the certificate
machinery itself: the World with the same concrete side, the identity mapping and no spec
fairness refines trivially, so its certificate's fair extension serves. `emit.py`, which
computes a ranking in practice, stays unverified: when it refuses
a refinement that holds, that is a bug in `emit.py`, never a limit of the rule.

## Spock/TLC differential

Two checkers, one refinement problem. For seven refinements with a Spock port in
`spock/specs`, `tlc/differential.sh` (its own CI step) builds a second World from Spock's
certificate and compares it with TLC's (all rows below, and the transported rankings,
reproduced in CI run 48232221329 at 94f5f50, on Jog):

- `spockworld` (`formal/Cert/SpockWorld.lean`) reads a `spock check --certificate` file
  with `spockcert`'s loader (`Cert/SpockLoad.lean`) and writes the explicit World of this
  note: Spock's graph (`World.succL`, aligned as `spockcert` aligns it), each image `World.f`
  evaluated by the Lean IR evaluator, the abstract graph reachable from `absInits` under
  `absSucc`, and one label per fairness instance on the edges where `angleB` holds. It refuses
  if an instance is enabled (`enabledB`) at a state without a labelled step there.
- `tlc/differential.py` decides whether two Worlds are isomorphic: bijections of concrete
  states, abstract states and fairness instances (spec with spec, helper with helper, same
  strength) preserving initial states, `EGraph.next`, the map, and each instance's `<A>`
  steps. Colour refinement on the disjoint union, then individualisation with backtracking;
  the bijection found is checked edge by edge. Node ids, label names and edge multiplicity
  are not compared: `certify` does not read them.

| Spock model | TLC example | concrete / abstract states | spec / helper instances | result |
|---|---|---|---|---|
| `peterson` `two_procs` | Peterson => Lock | 42 / 12 | 0 / 0 | isomorphic |
| `ewd840` `ring_of_3` | EWD840 => SyncTD | 302 / 9 | 1 / 1 | isomorphic |
| `barriers` `six` | Barriers => Barrier | 29,279 / 64 | 0 / 0 | isomorphic (34-39 s) |
| `write_through_cache` `live` | LiveWTC => LiveIM | 5,196 / 288 | 2 / 5 | isomorphic |
| `scheduling_allocator` `refinement` | Scheduling => Simple | 1,690 / 400 | 6 / 7 | isomorphic |
| `paxos` `three_acceptors` | Paxos => Voting (ballots 0..1) | 3,921 / 599 | 0 / 0 | isomorphic |
| `voting` `three_ballots` | Voting => Consensus (ballots 0..2) | 6,752 / 3 | 0 / 0 | isomorphic |
| `write_through_cache` `live_weak` | `cache_weak` | 5,196 / 288 | 2 / 5 | isomorphic; no certificate from either |

Each Spock World also gets a certificate from `emit.py` that `tlccert` passes. The weakened
cache's World is the `live` certificate carried with the `live_weak` program (as
`ci/certs.sh` forges it, since `spock` writes no certificate for it); `emit.py` refuses it,
as it refuses TLC's. Sensitivity: 16 of 16 seeded changes to Spock Worlds (an edge dropped,
an image moved, an initial state added, an abstract edge added; on the cache and the
allocator also a helper's strength flipped and its label removed) make the comparison fail.
`voting` `three_acceptors` (ballots 0..1) uses symmetry, so Spock refuses its certificate;
the ballots 0..2 model has none and is compared instead (`voting_consensus_b2`, a TLC example
added for it). TwoPhase's port has no `refines`.

What this shows: two independent sources of the problem give the same certificate
obligations up to renaming, so one Lean checker checks certificates for one problem from both. On the TLC side
TLC computes everything from the TLA+ source. On the Spock side Spock's engine supplies the
states, and the Lean IR evaluator recomputes the steps, images, fairness labels and abstract
graph from the hand port; `spockworld` refuses unless the steps it computes are exactly the
certificate's edges, every initial state is a certificate node, and no evaluator call failed
(`World.total`). Spock's own ranking is checked too: `differential.py --bijection` writes the
isomorphism, `tlc/transport.py` replaces `q` and `levels` of `emit.py`'s certificate on TLC's
World with Spock's (`cert.rs`) carried through it, and `tlccert` passes all seven (four of them have no spec fairness, so their certificates
carry no ranking); on the
cache and the allocator Spock's levels differ from `emit.py`'s at 3,813 and 4,622
(instance, node) pairs (3,153 and 1,662 nodes). Three of the seven pairs have spec fairness,
so only those carry a ranking; on EWD840 the two rankings coincide, and on the cache and the
allocator they differ only in rank numbers (the helper chosen at each node is the same; CI
prints these counts):
`cert.rs` and `emit.py` are one algorithm, so this checks Spock's output and the transport, not
an independent ranker. The
same ranking with every rank set to 0 fails. It does not show that the ports are faithful
beyond these models and constants.

## Results

`tlc/run.sh` (`.github/workflows/tlc-certificates.yml`, table from run 48093683448 at e444e1f; the negatives and mutants below
from run 48098023350 at 675246a, with the same pipeline; TLC 2026.12.06 rev ee917f6, jar sha256 28db9aef…; tlaplus/Examples efba04f, tlapm
b161453, CommunityModules debd73d):

| refinement | concrete states / dumped edges | abstract states | fairness instances (spec / model) | TLC dump (s) | TLC's own check (s) | emit (s) | `tlccert` load / check (ms) | certificate (B/state) |
|---|---|---|---|---|---|---|---|---|
| TwoPhase ⇒ TCommit (3 RMs) | 288 / 1,145 | 34 | 0 / 0 | 0.58 + 0.42 | 0.50 | 0.02 | 1 / 0 | 100 |
| Paxos ⇒ Voting (3 acc., 2 values, ballots 0..1) | 3,921 / 23,562 | 599 | 0 / 0 | 1.77 + 1.45 | 3.21 | 0.09 | 14 / 5 | 113 |
| Paxos ⇒ Voting (ballots 0..2) | 185,369 / 1,361,379 | 6,752 | 0 / 0 | 19.87 + 1.96 | 70.21 | 3.84 | 955 / 300 | 134 |
| Voting ⇒ Consensus (ballots 0..1) | 599 / 3,123 | 3 | 0 / 0 | 0.95 + 0.58 | 1.34 | 0.03 | 2 / 0 | 134 |
| Peterson ⇒ Lock | 42 / 76 | 12 | 0 / 0 | 0.66 + 0.52 | 0.58 | 0.02 | 0 / 0 | 81 |
| Barriers ⇒ Barrier (N = 6) | 29,279 / 104,514 | 64 | 0 / 0 | 2.14 + 0.47 | 2.70 | 0.52 | 112 / 31 | 152 |
| EWD840 ⇒ SyncTerminationDetection (N = 3) | 302 / 2,271 | 9 | 1 / 1 | 0.69 + 0.47 | 0.68 | 0.03 | 2 / 1 | 166 |
| SchedulingAllocator ⇒ SimpleAllocator (3 clients, 2 resources) | 1,690 / 9,576 | 400 | 6 (3 strong) / 7 | 4.01 + 1.05 | 1.45 | 0.12 | 12 / 14 | 267 |
| LiveWriteThroughCache ⇒ LiveInternalMemory (2 procs, 1 addr, 2 values, QLen 1) | 5,196 / 36,576 | 288 | 2 / 5 (2 strong) | 1.86 + 0.62 | 1.95 | 0.29 | 38 / 22 | 226 |

- Rev 5 (derived fairness) was run locally, not yet in CI (4 cores; same jar and commits):
  the counts in the table are unchanged (states, edges, instances, strengths, and the
  Spock/TLC differential's eight rows), `tlc/run.sh` takes 311 s against 175 s before (78 s
  of it the fairness negatives, the rest five SANY runs per example), and the certificates
  of the allocator and EWD840 are one byte per state larger (267, 166) because an instance's
  name now carries its formula (`Fair_1(p1): \A p \in Proc : SF_vars(RdMiss(p) \/ DoWr(p))`).
  The timings in the table are the earlier CI run's. The derived Worlds of the four examples
  with fairness (allocator, cache, weakened cache, EWD840) are isomorphic (`differential.py`)
  to the Worlds rev 4 dumped from the hand-written labels: the hand-written lists were right.
- Fairness negatives (`tlc/fairness_negatives.py`, run by `tlc/run.sh`): 40 of 40 changed
  inputs are refused, each for the stated reason, and the unchanged fixture
  (`tlc/negatives/base`, `Lo => Hi`: two bound variables, a LET over several lines, a
  written-out subscript; 4 weak and 1 strong helper, 2 weak spec instances) dumps with those
  strengths (its certificate passes `tlccert`; run by hand, not by the script). The cases: the example JSON against the
  spec (strength flipped either way, on either side; a helper added, dropped; an instance
  count lowered; another action; no `reference_cfg`; two on the cache example); the spec
  against the JSON (WF and SF exchanged on either side, a condition added or dropped, a
  smaller domain, another action); subscripts (`SF_y` and `WF_<<x>>` with two variables,
  `[][Next]_x`, `SF_(x + y)`); formulas the derivation does not read (`[]<>`, a condition
  under a definition with parameters, under `\E`, an unbounded, a tuple and a dependent
  quantifier, fairness through an INSTANCE); a copied name that is `LOCAL` in the spec and
  another operator in the wrapper; a `Refines` that is not `I!T` of the abstract wrapper or
  is a conjunction; a reference config without PROPERTY; a dump config with its own
  SPECIFICATION; a dump config whose constants are not the reference config's (an operator
  overridden in the concrete or in the abstract one; on the cache example a constant with
  another value on either side and an override dropped); and the abstract action enabled
  outside `Next` (`FairSubL`).
- All nine pass with `--world` (a tenth positive example, `voting_consensus_b2`, Voting =>
  Consensus with ballots 0..2, 6,752 states, was added for the differential and passes too); TLC's own check of each refinement (with fairness) holds.
  "Dumped edges" counts TLC's labelled edges, self-loops included; certificate edges are the
  distinct non-self targets (491,535 for the large Paxos).
- Two refinements that fail, each with TLC's own check reporting the violation:
  - liveness: the cache with its strong helpers `SF_vars(RdMiss(p) \/ DoWr(p))` made weak.
    `emit.py` finds no ranking; the certificate it writes anyway (`--force`, a `none` level)
    fails `tlccert`, and so does the passing cache certificate with the weakened world.
  - safety: a buggy TwoPhase whose TM commits after two of three resource managers prepared
    (`TLC_TwoPhaseBug`). An image is no reachable TCommit state; `emit.py` reports the edge
    whose image is no abstract step, and the forced certificate fails `tlccert`.
- 51 of 51 seeded wrong certificates and worlds fail (`tlc/mutants.py` on five examples:
  representative, edge, initial state, node state, levels, `q`, helper index; concrete
  fairness dropped, strong helpers weakened, one image moved, a concrete edge added, every
  helper label removed). A loader error would count as escaped; none occurs. These mostly test
the loader and the check's bookkeeping: the review found that 84 of 525 single-point rank,
helper and `q` mutants still pass, as valid certificates should. The world and TLA+-level
negatives are the stronger evidence.
- TLA+-level mutants (`tlc/tla_mutants.py`, its own CI step): the pipeline's verdict equals
  TLC's on every valid mutant of the specs themselves, 71 of 71 (CI run 48232221329 at 94f5f50; the same 71, 38 and 33 locally at rev 5, where the fairness mutants are rendered from the derived spec and the pipeline derives each mutant's fairness itself): 38 where TLC's check holds
  (each certified, `tlccert` passes; 21 of them with spec fairness instances and a ranking)
  and 33 where it is violated (each refused, and the
  forced certificate fails). Code mutants flip one operator in the implementation module of
  seven examples (`=`/`#`, `\in`/`\notin`, `<`/`<=`, `>`/`>=`, `TRUE`/`FALSE`, `\cup`/`\cap`,
  each both ways; up to seven sites per module, sampled with a fixed seed; mutants that only
  unbound a variable are not generated). Fairness and constant mutants (28) on EWD840, the
  allocator and the live cache: each concrete condition dropped, and weakened (SF to WF) or
  strengthened (WF to SF); each abstract condition dropped, and weakened or strengthened;
  two sets of constants each (N = 2, 4; Resources = {r1}, {r1, r2, r3}; Val = {v1}, QLen = 2,
  up to 31,052 states). The 8 that drop or weaken a needed concrete condition are violated
  and refused; the other 20 hold and are certified, 18 with spec instances (abstract SF
  strengthening holds on all three, as TLC confirms). TLC rejects 4 further mutants with evaluation errors; only TLC's evaluation errors
  ("Attempted to ...", "The error occurred when TLC was evaluating", "unable to fingerprint",
  "not enumerable") are skipped. Any other dump failure, a timeout, or fewer than 65 valid
  mutants fails the step, so a broken setup cannot pass vacuously. A mutant that disables a
  fairness instance everywhere may label fewer instances than its domains have: the condition
  is then vacuous. No mutant changes the refinement mapping.
- Barriers' concrete state count (29,279) equals its Spock port's in F0014's corpus. The live
  cache's 5,196 matches the state count F0014 rev 2.6 quoted for a 21 MB certificate, which
  it did not attribute to a model; unverified.
- Cost, for the 185k-state Paxos (no fairness): dump + emit + load + check take about 27 s in
  CI (32 s locally) against 70 s (95 s) for TLC's own refinement check; `tlccert` loads in
  1.0 s and checks in 0.3 s. This is no replacement for TLC's check, which the pipeline
  also runs. A quadratic list lookup in the
  loader cost 113 s before it was fixed (F0014's `spockcert` loader has the same lookup).

## Not yet

- The dump is trusted. Removing it needs a Lean semantics of the TLA+ fragment (the
  counterpart of F0014's IR denotation), or a TLC-independent replay of the graph.
- Fairness subscripts other than all variables: refused by `fairness.py`. To support them the ALIAS
  could print each subscript, and the `angle` test compare those instead of node ids.
- Fairness the derivation does not read (under a definition with parameters, through an
  INSTANCE, `\E`, `[]<>` and `<>[]` written out, `\EE`): refused. Unfolding with parameters
  needs substitution in the semantic tree.
- The mapping, the ALIAS and the constants are still hand-written per example ("What is
  trusted"). A check that `AbsState` lists every variable of the abstract module, and that
  the constants of the three configs agree, would be mechanical.
- Refinements with constraints or symmetry (EWD998, MCPaxos's symmetry): refused, as in
  F0014. F0015's renaming certificates are the route for symmetry.
- Scale: the certificate stores derivable `rep`, `seg` and `wit` (about 100-270 bytes per
  concrete state here); `dump.py` holds the dot file in memory.
- `tlc/mutants.py` repeats the certificate-level mutants of `ci/cert_mutants.py`; once PR 1
  lands both should import one module. PR 1's head now has format v3 (states only, `rep`,
  `seg`, `wit` derived); `tlccert` reads v2.
- A checked counterexample for a failing liveness refinement (TLC's fair lasso replayed
  against the World), and a mechanical check of the concrete labels against
  `ENABLED <<A>>_vars` (the review did it by hand on the hand-written wrappers of rev 4: 0
  mismatches over the six fair wrappers; rev 5 checks the abstract side's, `FairSubL`).
