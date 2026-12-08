# F0014 - Effects, certificates and effect traces in Spock

- Status: Draft, rev 1. Fork RFD; not proposed upstream.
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
   monomorphises: nothing after the front end sees an interface, so the IR, the JIT and the
   seen set do not change.
2. **Certificates.** For a model with `refines = [s via f]`, `spock check --certificate FILE`
   writes the reachability graph the search found, with a concrete state and an abstract
   representative per node, an abstract segment and fairness witnesses per edge, and per
   abstract fairness condition a lexicographic ranking of helpful actions. `spockcert`, a
   compiled Lean program, checks the file against the model's IR with
   `CertOracle.check`, `checkIrrefl` and `ProgressOracle.lexCheck`; a pass instantiates
   `CertOracle.refines_live`.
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

On the action bodies of structs that have an interface-typed field `x`:

- **Opacity.** `self.x` appears only as the receiver of an op call or as the value put back
  (`Self { .., x: v }`, `Self { .., x }`); `fn`s, guards, and expressions in actions never read
  it. Invariants and properties may.
- **Linearity.** Along each path through the action, the handler value from an op on `x` is
  the receiver of the next op on `x`, and the last one is put back; no handler value is used
  twice or dropped, and none from before an op is put back after it.
- **Commit.** After the first op on a path: no `require`, no refutable `let`, no `one_of`
  over a set that may be empty (any `one_of` whose domain is not a non-empty literal or a
  type domain). Errors are results, matched by `match`.
- **Instances.** `self.xs[k]` for `xs: Map<K, I>` is an instance: ops run on `self.xs[k]`,
  and the result goes back with `xs.update(k, v)` before the next op on `xs[k]`. Rev 1 of
  this RFD implements fields only; per-key instances are next.

The model-checker half of the commit rule: a branch of an action that has performed an op
(a `Step::Bind` of a handler action) and then yields nothing is a model error, reported like a
deadlock with the action and the op. Rev 1 implements the syntactic check only.

## 2. Certificates

### What a certificate proves

`formal/Cert/Cert/ProgressLex.lean` `CertOracle.refines_live`: if `check`, `checkIrrefl` and
the per-condition `lexCheck`s pass, every behavior of the concrete spec in which the helpful
actions are fair has an abstract behavior, with the same observations up to stuttering, in
which each abstract fairness condition holds. Instantiated for Spock:

| Cert field | Spock |
|---|---|
| `σ`, `τ`, `O` | `Val` (`formal/SpockIR`): states of the model, of the refined spec, and the spec's states as observations |
| `concrete` | the model: `init s := s ∈ initStates`, `next s s' := s' ∈ successors s ∧ s' ≠ s` by the Lean IR evaluator |
| `abstract` | the refined spec `s`: its `init` and `next` actions, run by the same evaluator |
| `obs_c`, `obs_a` | `f` (the `via` function) and the identity |
| `ι` | the instances of `s`'s fairness conditions (action, binder values) |
| `A i` | `<a_i>`: a step of the condition's action that changes what its `changes` names, from `f(x)` |
| `C i` | `A i (f x) (f y)`: a concrete step whose image is an `A i` step |
| `Q i` | `enabled <a_i> (f x)` |
| `κ`, `H k` | the model's own fairness instances, as `<b_k>` steps |
| node `n` | a state of the search's graph; `rep n = f(st n)` |
| `seg n k` | `[f(x), f(y)]`, or `[f(x)]` when `f(x) = f(y)` (a stutter) |
| `wit i n k` | `0` |
| ranking `i` | per node, `[(rank, some k)]` (weak helpers); see below |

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
a violation of the refinement's fairness, and Spock reports it before writing a certificate.
Strongly fair helpers (two-level rankings) and strong abstract fairness (`lexCheck` with
`strong = true`) are rev 2.

### File format (version 1)

```json
{ "version": 1, "spec": "...", "model": "...", "refines": 0,
  "nodes": [ { "state": V, "rep": V } ],
  "init": [ n ],
  "edges": [ [ { "to": n, "seg": [V], "wit": [w_i] } ] ],
  "fairness": [ { "action": a, "args": [V], "strong": false,
                  "levels": [ [ [rank, helper] ] ] } ],
  "helpers": [ { "action": b, "args": [V], "strong": false } ] }
```

`V` is a `spock_ir::Value` in serde form (`formal/SpockIR/SpockIR/ValueJson.lean`). Edges of a
node are listed in the engine's order; the checker addresses edges by position in its own
`succ` list, so its loader matches each successor it computes to the edge whose target state
equals it (an untrusted step: `check` tests `st (tgt n k) = s'`). A successor with no
matching edge, or an edge the evaluator does not produce, fails the check.

### What is trusted

- The Lean IR evaluator renders Spock's semantics (`formal/SpockIR`, tested by the walk diff
  in `spockir.yml`, not proved). `Eval` is `partial`, so the Lean specs are defined by it.
- `check` runs as compiled code (`lake exe spockcert`), so the Lean compiler is trusted, as by
  `native_decide`. The soundness theorems are kernel-checked; their application to a given
  file is not. A kernel-checked run (`decide +kernel` on an embedded certificate) needs a
  non-`partial` evaluator.
- Evaluation errors (`undefined`, `limit`, `unsupported`) fail the check rather than reading
  as "no successors".
- Models with `symmetry` or `view` are out of scope: the engine's graph is a quotient there.

## 3. Effect traces

A log line becomes `{action, args, ops: [{on, op, args, res}], state?}` (RFD0008 plus `ops`).
`on` names the instance (`net`, or `nets[k]`). `spock trace` matches a line by running the
action with each op replaced by: run the handler's action, keep the outcomes whose result
equals `res` (and whose arguments equal the logged ones), and consume the entry. A line whose
action ends with ops left over, or with an op whose entry is missing, does not match. Lines
end well by construction (errors are results); a driver's `DriverError::NotEnabled` on a first
op writes no line, and any other `DriverError` ends the log (rev 9 "end of log").

## Plan

1. (this PR) Spock imported; `formal/Cert`; certificate emission for refinement models with
   weak fairness; `spockcert`; CI on a few corpus models.
2. Effects front end: `interface`, binding, tuple returns, the four checks; the token ring
   with `Bag`, `Fifo` and `Lossy` networks as examples.
3. Effect traces: `ops` in lines, matching in `spock trace`, a driver trait per interface.
4. Two-level rankings and strong fairness; certificates for effect models (handler state is
   ordinary state, so nothing new).
5. raft-rs case study.
