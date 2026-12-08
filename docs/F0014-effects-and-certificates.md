# F0014 - Effects, certificates and effect traces in Spock

- Status: Draft, rev 2.4: §1, §2 and §3 are built ("As built" in each); §2 now checks the
  `LCert` format (strong fairness on both sides, a ranking rule proved complete). Fork RFD; not proposed upstream. Rev 1 was reviewed by Fable at 3/5
  (`research/effects-certs/F0014-rev1-review.md`); rev 2 applies its diff, and §2 is built.
  Rev 2 re-review: §2 as built 4/5, the whole 3.5/5 (`F0014-rev2-review.md`); rev 2.1 applies
  its items 1 to 3 (binding to the source IR, totality over views inside `certify`, a pure
  World builder with refusals). Its items 4 and 5 (scale, the successor `LCert` format, §1 and
  §3 gaps) are the plan below.
- Author: Josh Vera
- Date: 2026-12-08
- Builds on: [F0013](F0013-composed-semantics.md) (Lean step layer), `docs/user-effects.md`
  rev 9 (branch `claude/project-thread-f65t4m`, commit 0208a03; the effects design this RFD
  implements), the whole-certificate checker (`formal/Cert`, from the project's
  `research/leslie-sim` Parts 4-5), the Lean IR evaluator (`formal/SpockIR`), Spock RFD0001,
  RFD0005 (refinement), RFD0006 (liveness), RFD0008 (trace validation).
- Code: `spock/` (Spock at joshvera/spock `test-generation` ced3c59, plus the changes below),
  `formal/Cert` (Lean 4.36, std only).

## Summary

Three additions to Spock, each matched by a Lean artifact that is already proved:

1. **User-defined effects.** `interface` declarations, handler structs with ordinary actions,
   and a per-model binding `type Net = Bag;`. Ops return `(Self, T)`; fallible ops return
   `(Self, Result<T, E>)`. The front end checks opacity, linearity and the commit rule, then
   monomorphises. The IR gains a return type per action (`Action::ret`) and an op-site
   marker on `Step::Bind`; the seen set does not change.
2. **Certificates.** For a model with `refines = [s via f]`, `spock check --certificate FILE`
   writes the reachability graph the search found, with a concrete state and an abstract
   representative per node, an abstract segment and fairness witnesses per edge, and per
   abstract fairness condition a ranking of helpful actions, together with the model's IR.
   `spockcert`, a compiled Lean program, runs `certify` on it: `CertOracle.check`,
   `checkIrrefl` and a `ProgressOracle.lexCheck` per fairness instance. `certify_sound`
   (kernel-checked) says what a pass means.
3. **Effect traces.** Log lines gain `ops: [{on, op, args, res}]`, and an action has three
   endings (well, disabled before its first op, failed). `spock trace` matches ops against
   the handler's outcomes, as `EffectReplay.checkLines` does.

The goal after this RFD is a raft-rs case study: a `Net`-style effect, a driver at the
effect boundary, a validated trace, and a Lean-checked certificate.

## 1. Effects

The surface, rules and Lean semantics are `docs/user-effects.md` rev 9; this section says
how Spock implements them.

### Syntax

```rust
interface Net {
    action send(self, to: Node, m: Msg) -> (Net, Result<(), NetErr>);
    action recv(self, at: Node) -> (Net, Msg);
}
struct Bag { flight: Seq<(Node, Msg)> }
impl Bag { action send(self, ..) -> (Bag, Result<(), NetErr>) { .. } .. }
struct State { tok: Map<Node, Bool>, net: Net }
model ring { type Net = Bag; }
```

- `interface I { action op(self, ..) -> R; .. }` is a new item. `R` is `I`, or `(I, T)`.
- A constructor op has no `self`: `action new(..) -> I;` (rev 9.1). Every handler implements
  it; only `init` may call it, and it is the only way to make a value of an interface type.
- `type I = H;` in a model binds `I` when `I` is an interface. The front end checks that `H`
  is a struct with an action of each op's name whose signature is the op's with `I` replaced
  by `H`, and then lowers the file with `I` replaced by `H` everywhere. A model that leaves
  an interface used by its state unbound is an error.

### Tuple-returning actions

Today an action must return a struct (`lower.rs`, "must return a state, a struct"). An action
may now return `(S, T)` where `S` is its own struct. In the IR such an action yields a tuple
value, `Step::Bind` binds the tuple, and `let (net, r) = self.net.send(..)` destructures it
with the existing tuple patterns. Only a `let` with a tuple pattern may call such an action.
`next`, `init` and every action that a model, `fairness`, `hidden`, `inputs` or a refinement
names must still return the state struct.

### Checks (front end)

Opacity and linearity are typing, done before substitution: each interface is an abstract
linear type with no fields, no equality and no constructor but its `new` op.

- **Opacity.** A value of interface type (a field `self.x`, or a local bound by
  `let (net, r) = ..`) is only the receiver of an op call or the value put back
  (`Self { .., x: v }`); no field read, comparison, or argument to a `fn`. A `fn` that takes the
  model's state may not read its interface-typed fields; whole-state equality in actions is
  rejected when the state has one. Invariants and properties are checked after substitution
  and may read handler state.
- **Linearity.** Along each path through the action, the handler value from an op on `x` is
  the receiver of the next op on `x`, and the last one is put back; no handler value is used
  twice or dropped, and none from before an op is put back after it. `..self` counts as a use
  of each interface field it copies.
- **Commit.** After the first op on a path: no `require`, no refutable `let`, no `one_of`
  over a set that may be empty (any `one_of` whose domain is not a non-empty literal or a
  type domain). Errors are results, matched by `match`.
- **Instances.** `self.xs[k]` for `xs: Map<K, I>` is an instance: ops run on `self.xs[k]`,
  and the result goes back with `xs.update(k, v)` before the next op on `xs[k]`. Rev 1 of
  this RFD implements fields only; per-key instances are next.

The model-checker half of the commit rule (rev 9: "each covering what the other cannot"): a
branch of an action that has performed an op and then yields nothing is a model error,
reported like a deadlock with the action and the op site. It also covers a `Bind` of an
ordinary guarded action after an op, which the syntactic list does not. The engine counts
yields per op-`Bind` continuation and reports a zero.

### IR changes

- `Action::ret: Ty`, validated at each `Yield` and each `Bind` local. Today the return type is
  implicit (`spock_ir/src/lib.rs`, "yields values of its `self`'s type").
- `Step::Bind { op: Option<OpSite> }`, `OpSite { interface, op, on }`, so that the dynamic
  commit check and trace `ops` know which binds are op calls after monomorphisation.
- Every consumer of `Step::Bind` (17 files besides the IR) either handles non-state binds,
  rejects programs with op sites with a message (GPU, SMT and probability to start), or is
  fixed here; one test each. Known type confusions with a tuple-yielding bind: write coverage
  aliases the bound local to the receiver (`spock_engine/src/writes.rs`), goal wrapping yields
  it at the state type (`requires.rs`, `writes.rs`), chain detection keys on the first
  argument (`compile.rs`).

### As built (rev 2.2)

Code: `spock_syntax` (`interface` items, `type I = H;` model entries), `spock_types/src/effects/`
(checks and substitution), `spock_types/src/lower.rs` (tuple-returning actions), `spock_ir`
(`Action::op`), `spock_engine/src/compile.rs` (the commit check). Example:
`spock/examples/effects/token_ring.spock`, one ring checked over `Bag`, `Fifo` and `Lossy`.
Tests: `spock_types/tests/effects.rs` (9), `spock_engine/tests/effects.rs` (3, both backends).

Where this differs from the design above:

- **Op sites live on the action, not the bind.** `Action::op: Option<OpSite>` marks a
  handler's action as the operation it implements, so every `Step::Bind` of it is a call of
  that operation. `Step::Bind` is unchanged, and so are its 17 consumers. A handler action
  that another handler action calls directly also counts as an operation; that is the
  conservative side for the commit check.
- **No `Action::ret`.** The bound local of a tuple-returning action has the tuple type, and
  `validate` checks it as before. Only `let` with a tuple pattern takes it apart.
- **The commit check.** A non-tail bind of an operation (not `new`) reads a count of emitted
  states before and after its continuation (`Inst::Emitted`, both backends), and fails with
  "A did I.op and then took no step" when they are equal. A state another worker's split
  makes counts. Under `enabled` the continuation stops at its first state, so the check fires
  only where the action would fail in `next` too.
- **`Result`.** Spock has no generic variants, so a result is a variant type the spec
  declares (`type Sent = | Delivered | Lost;`), matched with `match`.
- **Opacity in functions** covers the functions an action calls, by name, transitively; a
  function never called from an action (an invariant, a property, a refinement map) may read
  handler state. Whole-state equality is refused where one side is `self` of a struct with an
  interface field.
- **Refused for now.** Interfaces in a used module; interface types anywhere but a struct
  field (no `Map<K, Net>`: per-key instances are next); GPU and SMT checking of a program with
  operations; guard and write coverage goals for actions that do operations (skipped, so no
  goal stutters after an operation).

## 2. Certificates

### What a certificate proves

`formal/Cert/Cert/ProgressLex.lean` `CertOracle.refines_live`: if `check`, `checkIrrefl` and
the per-condition `lexCheck`s pass, every behavior of the concrete spec in which the helpful
actions are fair has an abstract behavior, with the same observations up to stuttering, in
which each abstract fairness condition holds. Instantiated for Spock:

| Cert field | Spock |
|---|---|
| `σ`, `τ`, `O` | `Val` (`formal/SpockIR`): states of the model, of the refined spec, and the spec's states as observations |
| `concrete` | the model: `init s := s ∈ initStates`, `next s s' := s' ∈ successors s ∧ s' ≠ s` by the Lean IR evaluator; models with constraints, symmetry or a view are refused |
| `abstract` | the refined spec `s`: its `init` and `next` actions, run by the same evaluator |
| `obs_c`, `obs_a` | `f` (the `via` function) and the identity |
| `ι` | the instances of `s`'s fairness conditions (action, binder values) |
| `A i` | `<a_i>`: `b ∈ run(a_i, a, args) ∧ view b ≠ view a`, by full enumeration |
| `C i` | `A i (f x) (f y)`: a concrete step whose image is an `A i` step |
| `Q i` | `enabled <a_i> (f x)`, by full enumeration (`enabledB`), not the evaluator's short-circuiting `enabled` |
| `κ`, `H k` | the model's own fairness instances, as `<b_k>` steps; `sf k := false` (a strongly fair model condition is used as weak, which is sound by `wf_of_sf`) |
| `W`, `S` | all of `ι`, none: a spec with a `strongly_fair` condition is refused |
| node `n` | a state of the search's graph; `rep n = f(st n)` |
| `seg n k` | `[f(x), f(y)]`, a stutter when equal (`segCheck` needs two entries) |
| `wit i n k` | `0` |
| ranking `i` | `depth = 1`; per node, `[(rank, k)]` in `Q i`, `[]` outside |

With these, `checkNode`'s fairness clause (`!enB i (rep n) || QB i (st n)`) holds by
definition, `segFair` holds with `wit = 0`, and `checkIrrefl` holds because `<a_i>` is never a
self-loop. The checks that carry information are: every initial state's image is an initial
state of `s`; every edge's image is a step of `s` or a stutter; and the ranking.

The rankings carry the liveness. For condition `i` and weakly fair helpers, Spock computes the
attractor of the `C i` edges inside the `Q i` region, layer by layer: layer `r + 1` is the
largest set `X` of unranked `Q i` nodes, with a helper `k`, such that `H k` is enabled at each
node of `X` and is not a self-loop there, every non-`C i` edge from `X` to a `Q i` node lands in
`X` or a lower layer, and every non-`C i` `H k` edge from `X` to a `Q i` node lands in a lower
layer. Nodes in layer `r` get level `[(r, some k)]`. If some `Q i` node is left unranked, there
is a fair behavior along which `Q i` holds forever and no `C i` step happens, which is exactly
a violation of the refinement's fairness. That holds when every model fairness is weak (a
bottom component of the unranked region is a fair cycle or a fair stutter); the engine has
already checked the refinement's fairness as liveness, so after a passing check a ranking
failure is an internal disagreement or needs a strongly fair helper, and Spock writes no
certificate and says which. With strongly fair model conditions the rule is incomplete
(`sf_needs_strong`): `write_through_cache`'s `live` model is such a case. Two-level rankings
and strong spec fairness are the next step.

### File format (version 1)

```json
{ "spec": "specs/ewd840.spock", "model": "ring_of_3",
  "program": <spock_ir::Program>,
  "certificate": {
    "version": 1, "refinement": 0,
    "nodes": [ { "state": V, "rep": V } ],
    "init": [ n ],
    "edges": [ [ { "to": n, "seg": [V, V], "wit": [w_i] } ] ],
    "fairness": [ { "fairness": j, "binders": [V], "strong": false,
                    "levels": [ [ [rank, helper] ] ] } ],
    "helpers": [ { "fairness": j, "binders": [V], "strong": false } ] } }
```

`V` is a `spock_ir::Value` in serde form; the decoder puts sets and maps in canonical order, so
structural equality (`DecidableEq Val`, proved in `Cert/Spock.lean`) is value equality. The
file carries the IR it was made from, so the certificate is bound to that IR. The model gains
`Model::refinements` (`spock_ir`): the mapping, the spec's `init`, `next`, state type and
fairness, as they were before RFD0005's lowering.

The `World` (specs, `ι`, `κ`) is built from the IR, never from the certificate: the fairness
instances are every combination of each condition's binders, evaluated in Lean, and the file's
rankings are matched to them by condition and binder values (a missing one fails at any `Q`
node). Edges of a node are sorted by target (the engine's graph); the loader matches each
successor the evaluator computes to the edge whose target state equals it, an untrusted step
that `check` re-tests (`st (tgt n k) = s'`). Extra edges are never looked at.

### What a pass means

`certify_sound` (`formal/Cert/Cert/Spock.lean`): if `certify w F = true`, every behavior of
`w.concrete` (`Init ∧ □[Next]`) in which each helper is weakly fair has a behavior of
`w.abstract` whose states equal the model's mapped by `f` up to stuttering, and in which each
spec fairness instance is weakly fair. Axioms: Lean's three.

### What is trusted

- The Lean IR evaluator renders Spock's semantics (`formal/SpockIR`, tested by the walk diff
  in `spockir.yml`, not proved). `Eval` is `partial`, so the Lean specs are defined by it.
- The Spock front end (source to IR, including RFD0005's lowering and, later,
  monomorphisation), the Lean IR and value decoders, and the definitions of `A`, `C`, `Q`, `H`
  as the reading of RFD0005's fairness.
- `World.ofProgram` (pure, in `Cert/Spock.lean`) builds the specs and fairness instances from
  the IR; `certify` refuses models with constraints, symmetry or a view, and requires `total`.
  A pass is about the program embedded in the file: `spockcert --ir IR.json` requires it to
  equal an IR made from the source on its own (`spock check --ir-json`), and prints the
  refinement's name and the IR's hash.
- `spockcert` aligns the certificate with the World (`File`, glue) and runs `certify` as
  compiled code. No
  Lean theorem about a given file is produced; the run is a compiled evaluation of `certify`,
  whose meaning `certify_sound` states. A kernel-checked run needs a non-`partial` evaluator.
- Evaluation errors read as "no successors" (or `default`) inside the specs, so `certify`
  includes `World.total`: every evaluator call the check depends on, at every node, returned a
  value, `changes` views included.

### Results (rev 2, built)

`ci/certs.sh` (`.github/workflows/certificates.yml`): 14 corpus refinements emit and pass,
from 9 to 29,279 states; the largest with fairness is `allocator_implementation` (17,701
states, 7 spec fairness instances, 43 helpers: load 9 s, check 28 s). Seeded wrong
certificates (another node's representative, a dropped or redirected edge, a dropped initial
state, swapped states, flattened ranks, an out-of-range helper, the spec's fairness stripped
from the embedded IR, an erroring `changes` view) all fail: 31 of 31 on four models. `increment_racy`,
whose refinement fails, gets no certificate. Of the corpus's 27 refinement models, 14 pass and the rest
get no certificate: constraints (3), symmetry or views (5), strong spec fairness (1), a strongly
fair helper (1), over a 60 s limit (2: `ewd998/four`, 9.7 M states; `paxos/three_ballots`,
185 k states, where the single-threaded predicate evaluation is the cost), and the failing
`increment_racy` (1).

### As built (rev 2.4): the `LCert` format

The checker is now `LiveOracle.check` of the leslie-sim Part 6 files (`Cert/Live.lean`,
`Cert/NodeCert.lean`, `Cert/LiveComplete.lean`, copied with only imports changed), which
replaces the `CertOracle` + `ProgressOracle` pair of rev 2.

- **Format version 2.** Each `fairness` entry adds `"q": [bool per node]` (the condition `Q`:
  the instance's action enabled at the node's image), and each level is `[rank, helper]` with
  `helper` null for a level without a helper; the file adds `"depth"`, the longest ranking.
  Rankings are lists, outermost level first.
- **What a pass means.** `certify_sound`: every behavior of the model in which each helper is
  weakly or strongly fair, as the model says (`fairness (sf k) (H k)`), maps by `f`, up to
  stuttering, to a behavior of the spec in which each spec instance is weakly fair, and
  strongly fair where the spec says so. Axioms: Lean's three. `C` steps are now the edges
  whose segment shows an `A i` step, and the lifted state's clock makes them irreflexive, so
  `checkIrrefl` is gone.
- **Ranking.** Spock builds the ranking the completeness proof builds (`LGraph.lvD`): per
  strongly connected component of the nodes to rank (over edges that aren't `C` steps), a
  helper enabled throughout and never taken inside; or, for a strong instance, `none` on a
  component without `Q`; or a strongly fair helper enabled somewhere and never taken inside,
  with the component ranked again where it is disabled. Ranks are positions in a reverse
  topological order of the components (Tarjan, iterative), which fall along every edge
  between components. `LGraph.check_iff` says a ranking exists exactly when no fair path
  violates the property, so a refusal here means the engine and the certificate disagree.
- **Results.** All 16 corpus refinements in `ci/certs.txt` pass, adding the two rev 2
  refused: `write_through_cache/live` (a strongly fair helper) and
  `scheduling_allocator/refinement` (strong spec fairness, 1,690 states, 6 spec instances,
  7 helpers). `allocator_implementation` loads in 11 s and checks in 21 s.
  Seeded wrong certificates: 55 of 55 caught on six models. "Flattened ranks" is no longer a mutant (with
  no helper step between two components, equal ranks are a correct ranking), replaced by
  "no levels at a ranked node" and "`Q` cleared where the action is enabled".
- **Still open.** Scale: the compiled check is single-threaded and re-evaluates instances per
  node; the kernel-checked path (`decide +kernel`) tops out near 10^4 to 10^5 nodes with
  binary tries, which this checker does not need. `segFair` is required of weak pairs too
  (leslie-sim's open item 1); segments are two states, so it holds trivially here.

## 3. Effect traces

A log line becomes `{action, args, ops: [{on, op, args, res}], state?}` (RFD0008 plus `ops`).
`on` names the instance (`net`, or `nets[k]`). `state` is compared on non-interface fields
only (rev 9.1): an effect-boundary driver cannot observe handler state.

Mechanism: the front end generates an enum `OpEvent` (one constructor per interface op:
instance, arguments, result) and, per action with ops, a replay action with an extra
`ops: Seq<OpEvent>` parameter. Each op site at path position `k` is followed by
`require ops.len() > k && ops[k] == Ev(on, args, res)`, and each yield by
`require ops.len() == n`. Actions do not recurse, so `k` is static per path. `spock trace`
then matches a line against the replay action with its existing frontier (RFD0008).
Hidden actions may not perform ops in this RFD. A missing `ops` is `[]`. Lines end well by
construction (errors are results); a driver's `DriverError::NotEnabled` on a first op writes no
line, and any other `DriverError` ends the log (rev 9, "end of log").

### As built (rev 2.3)

The engine records operations instead of generating replay actions, so no `require` follows an
operation and the commit rule needs no exemption (the rev 2 re-review's conflict).

- **Line format.** `"ops": [{"op": "Net.send", "args": [1, "Token"], "res": "Delivered"}]`.
  `op` is `Interface.op`, or `op` alone when one interface has it; `args` are the arguments
  after the handler; `res` is `T` of `-> (I, T)`. `args` and `res` may be left out or `null`
  (unknown), as everywhere in a trace. A line without `ops` says nothing of them; this
  replaces rev 2's "a missing `ops` is `[]`", to keep RFD0008's rule that what a line leaves
  out is unknown. `[]` says the step did none.
- **Engine.** At each non-tail bind of an operation the compiler adds `OpPush` (the handler
  action, the registers of its arguments, the bound result) at the start of the continuation
  and `OpPop` at its end; the machine keeps a stack of records, and every emitted state carries
  the records along its path (`Emitted::ops`), as `Note` does for chained log lines. A run
  truncates the stack to where it began, so an error or `enabled`'s early exit leaves none.
  Both backends run them (helpers in machine code).
- **Matching.** A line's operations match when the lists have equal length and each record's
  action, arguments and result component match the line's patterns, by word, as arguments do.
  A miss whose action and arguments match but whose operations don't reports
  `Why::Ops` with a few of the lists the spec's step does, as `Why::Arguments` does.
- **Not yet.** `on` (which instance) is not read: one field per interface for now. A line's
  `state` may still name an interface field; rev 9.1 says it should be compared on the other
  fields only. Logs mapped by a `log` action (RFD0008 slice 2) and multi-log checks don't read
  `ops` yet. `DriverError` handling (rev 9: `NotEnabled` on a first operation writes no line)
  is the driver's and is unchanged.
- **Tests.** `spock_engine/tests/effects.rs`, module `traces` (4): one log matches under
  `Bag`, `Fifo` and `Lossy`; a result the handler never gives diverges with `Why::Ops` under
  `Bag` and is explained by `Lossy`; other arguments, `[]`, and a missing `ops`; reader errors.

## Plan

1. (done) Spock imported; `formal/Cert`; certificate emission for refinements with weak
   fairness; `spockcert`; CI on 14 corpus models.
2. Effects front end: `interface`, constructors, binding, `Action::ret` and op sites, the
   typing checks and the dynamic commit check, the `Bind` consumer audit; the token ring with
   `Bag`, `Fifo` and `Lossy` networks.
3. Effect traces: `OpEvent` and replay actions, `ops` in lines, a driver trait per interface.
4. Two-level rankings (strongly fair helpers), strong spec fairness, an SCC-based ranking and
   chunked checking for scale; certificates for effect models (handler state is ordinary
   state); measure on the largest corpus refinement.
5. raft-rs case study. The handler boundary is raft-rs's `Storage` (the implementation is the
   handler: a storage engine, rev 9's cleanest first target), with the Raft logic as the
   workload driven through `RawNode` at the action boundary; per-node `Net` instances need
   per-key handlers. The first certificate covers safety plus whatever weak fairness the
   abstract spec has (possibly none, `ι = ∅`).
