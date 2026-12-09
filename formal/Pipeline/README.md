# Pipeline: verified verdicts on Typed TLA models

A model is a Typed TLA term (`Model`: assumptions, init action, next action over `self`,
invariants, deadlock flag). `Safe M` says, in Typed TLA's semantics (`eval`, `evalAction`,
`Reachable`): the assumptions hold, an initial state exists, nothing reachable errs, every
invariant holds on every reachable state, and (if `deadlock`) every reachable state has a successor.

Trusted: Lean's kernel and Typed TLA's semantics. Then, for a verdict about a hand translation
(`TokenRing.lean`, `Paxos.lean`, `LostUpdate.lean`), that translation; and for a verdict about a
`.spock` file (`Surface/`, below), spock's parser, the exporter `tools/spock/ast_dump.rs`, the
decoder, and `elabModel` (for a model with effects, `elabFx`) as the definition of the file's meaning. A declared symmetry is checked, not trusted.


- `Rep.lean`: `rep_sound`, the one safety theorem, over a representation relation. Its instances
  are `checkTree` (identity), `checkIR` (encoding) and `checkIRSym` (encoding up to a renaming).
- `Check.lean`: `checkTree M t`, a closure check of a state tree; `checkTree_sound : … → Safe M`.
  Needs no search-tree invariant.
- `Verify.lean`: the search runs inside the term, so there is no certificate. `verifyK` (structural
  BFS) is for `decide +kernel`; `verifyN` (`Std.TreeSet`) is for `native_decide`.
- `Replay.lean`: refutations. `refuteB_sound : refuteB M fuel = true → ¬ Safe M` (invariant
  violation, error or deadlock on a replayed trace).
- `Live.lean`: liveness under `WF(next)`, on `TypedTLA.Temporal`. `Stab M P` is `◇□P`, `LeadsTo M P Q`
  is `P ~> Q`. `stab_rep` and `leadsTo_rep` are the generic theorems; `stab_sound : checkStab M P t rk
  = true → Safe M ∧ Stab M P` and `leadsTo_sound : checkLeads M P Q t u rk = true → Safe M ∧ LeadsTo M
  P Q` hold for any trees and any rank. `verifyStabK`/`verifyStabN` and `verifyLeadsK`/`verifyLeadsN`
  compute the trees and the rank in the term. Sound only: completeness is not proved, so a
  rejection means nothing.
- `Fair.lean`, `Closure.lean`, `Refine.lean`, `Scc.lean`, `RefineVerify.lean`: refinement under
  per-action weak and strong fairness, and machine closure of the model's fairness, each proved
  once. See "Refinement under fairness" below.
- `FreeVars.lean`, `Fx.lean`, `FxLink.lean`, `FxModel.lean`, `FxCommit.lean`, `FxVerify.lean`:
  models with effects. The workload keeps its operations, the handler is apart, and a verdict
  about the handler-substituted model is linked to `formal/Composed`'s handler substitution.
  See "Models with effects" below.
- `Search.lean`: untrusted search, used by `verifyN` and `scripts/counts.lean`.
- `Tree.lean`: the state tree and breadth-first search, generic in the element type and its order;
  used at `Val` (`verifyK`) and at `SpockIR.Val` (`verifyIR`).
- `IR/`: the lowering to the Lean mirror of `spock_ir` (`formal/SpockIR`), proved once for all
  models. See below.
- `Layout.lean`: records as right-nested pairs (`tup`, `fld`), shared by the hand translations
  and `elabModel`.
- `Surface/`: models from `.spock` files, not hand translations. See below.
- `SymModel.lean`, `IR/Sym.lean`, `IR/CheckSym.lean`: symmetry reduction, proved once. See below.

## Verdicts through the IR (`IR/`)

`verifyIR M` lowers `M` to an IR program, searches the IR's states inside the term, and checks
closure on a tree ordered by `SpockIR.Val.cmp`, with the plain (short-circuit) evaluator.

| File | Content |
|---|---|
| `Values.lean` | `enc : Val → SpockIR.Val` (an atom keeps its index; its IR type is its block, `blockOf a = a / 16`); `Canon`; `cmp_enc : Canon a → Canon b → SpockIR.Val.cmp (enc a) (enc b) = Val.cmp a b`; `enc_inj : Canon a → Canon b → enc a = enc b → a = b` |
| `Inv.lean`, `Ops.lean` | inversion of `evalF` per IR construct; the IR's set, map and range operations on encodings |
| `Lower.lean` | `lowerE`, `lowerA : Nat → Scope → … → Option …`; `Scope`, `EnvRel`, `EnvRel.put_fresh` |
| `SimE.lean` | `sim_e : lowerE N σ e = some x → SimE N σ e x`, where `SimE` says: if `evalF` returns `w` under a related frame, then `eval` returns a canonical `v` with `enc v = w` |
| `SimA.lean` | `sim_a : lowerA N σ a = some st → EnvRel N σ ρ env → collect (outs (stepD (semAt n c fuel) env st)) = .ok l → Listed (evalAction ρ a) l`. `Listed r l`: no error; every Typed TLA successor is canonical and its `enc` is in `l`; every member of `l` is the `enc` of a successor |
| `Model.lean` | `lowerModel M N : Option Program`; `lowerModel_lowers : lowerModel M N = some P → Lowers M (ctxOf P)` |
| `Check.lean` | `checkIR_sound : Lowers M c → checkIR c t = true → Safe M`, an instance of `rep_sound` with `R s x := Canon s ∧ enc s = x`; `verifyIR_sound : verifyIR M frame fuel = true → Safe M` |

`lowerE` covers every Typed TLA expression constructor except the six bit-vector ones (`bvLit`,
`bvArith`, `bvDivRem`, `bvBitwise`, `bvNot`, `bvCmp`), which it rejects, as it rejects an unbound
variable and a binder depth above the frame size `N` (default 32). `lowerA` covers every action
constructor. Typed TLA's `tagRank` is renumbered to the IR's so that the two orders agree.

Strict lowerings, where the IR accepts what Typed TLA rejects: `mem x c` becomes
`subset (set [x]) c`; map index and update check `keys m` first; `seqLen` and `seqIdx` check
`concat s (seq [])` first. `mem_nonstrict_unsound` proves that lowering `mem` to the IR's `mem`
cannot satisfy `SimE` (the IR's `mem` answers on a map; Typed TLA's errs).

An IR error or a rejected lowering makes `verifyIR` false, which proves nothing. Typed TLA's
integers are unbounded and the IR's are checked i64, so `verifyIR` can be false where `verifyK`
is true; the converse is `verifyIR_sound`.

Not implemented: the pointwise diff of the hand terms against Spock's own IR dump.

## Verdicts on orbit representatives (`SymModel.lean`, `IR/Sym.lean`, `IR/CheckSym.lean`)

`verifyIRSym S` lowers `S`, searches under the evaluator under a symmetry (`SpockIR.evalS`, the
engine's exhaustive rule) keeping the least renaming of each state, and checks closure up to
renaming on the tree of representatives. There is no symmetry certificate and no proof per model.

- `SymModel`: a `Model` whose parts may name constants, the constants (closed expressions), and
  the permuted atom blocks. `SymModel.closed` is the Typed TLA model: every part under
  `letIn`/`letAct` of the constants. Verdicts are statements about `S.closed`. The symmetry is not
  part of the statement.
- `lowerSym S N : Option Ctx` evaluates each constant once into the context's constants and lowers
  every part under `let c = const k`. `lowerSym_lowers : lowerSym S N = some c → Lowers S.closed c`
  reuses `sim_e` and `sim_a` unchanged (`binds` handles the prefix of constants).
- A renaming is a table (`SpockIR.Renaming.ofTable`). A table that is not a permutation renames
  nothing, by construction. `tableOk c tbl` checks that the table lists permuted types only and
  that its renaming fixes every constant; `tableOk_sound` gives `Renaming.Ok`.
- `checkIRSym_sound : Lowers M c → checkIRSym c tbls t = true → Safe M`, an instance of
  `rep_sound` with `R s x := Canon s ∧ WF x ∧ ∃ g, g.Ok c ∧ enc s = x.rename g`. `R` is not
  functional: the search's choice of representative is not trusted.
- `verifyIRSym_sound : verifyIRSym S tbls frame fuel = true → Safe S.closed`.

At a representative `x` the proof composes three facts, none about a particular model:
`SpockIR.successors_rename` and `predicate_rename` (equivariance of `evalS`, and its agreement
with the plain evaluator) carry the checked answer to `x.rename g = enc s`; `Lowers` carries it
to Typed TLA at `s`. Typed TLA therefore has no exhaustive mode and no equivariance theorem.

`evalS` refuses a literal atom of a permuted type, so a symmetric model names such atoms only
through constants (`Paxos.symModel`: `Acceptor`, `Value`, `Quorums`). It errs where a loop over
atoms has a failing element, even one the plain evaluator never reaches; such a model is rejected
(`symCx_rejected`). A rejection proves nothing: rerun with `verifyIR` on `S.closed`.

Not implemented: violations found on representatives (a trace un-renamed by the hints; use
`refuteB` on `S.closed`, which searches without reduction); `Stab` and leads-to under symmetry;
the exact orbit count as a theorem; a Typed TLA route without the IR (`verifySym`); `choose` over
a domain of permuted atoms (refused by `evalS` unless its witness is unique).

## Refinement under fairness (`Fair.lean`, `Closure.lean`, `Refine.lean`, `Scc.lean`, `RefineVerify.lean`)

Implemented (plan M6a). A `Model` carries `fairness : List Fair`, each `Fair` an action and
whether it is strong. `M.FairBehavior σ` is `Init`, `□[Next]` and `WF` or `SF` of each. The
verdict is

    def Refines (M A : Model) (f : Expr) : Prop :=
      ∀ σ, M.FairBehavior σ →
        ∃ τ, (∀ k, eval (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ

so `τ` is `σ` under the mapping, steps may map to stutters, and `A`'s fairness is part of the
conclusion. A passing check proves more, so that `Refines` is not vacuous:

    def MachineClosed (M : Model) : Prop :=
      ∀ σ0, M.Init (σ0 0) → NextOrStutter M.Next σ0 → ∀ n,
        ∃ σ, (∀ k, k ≤ n → σ k = σ0 k) ∧ M.FairBehavior σ

    def ClosedRefines (M A : Model) (f : Expr) : Prop :=
      Safe M ∧ MachineClosed M ∧ Refines M A f

`checkRefine_sound : checkRefine M A f t h = true → ClosedRefines M A f` for any tree `t` and
any hints `h`; `verifyRefineK_sound` and `verifyRefineN_sound` are the same with the search
and the hints computed in the term, for `decide +kernel` and `native_decide`. There is no
certificate. `ClosedRefines.nonvacuous` gives a fair behaviour of `M` and its image, a fair
behaviour of `A`; `fairBehavior_through` puts every reachable state on a fair behaviour.

| File | Content |
|---|---|
| `Fair.lean` | `FairOn`, `ExitRep`, `fair_exit`: a fair behaviour cannot stay in a region. The one liveness argument, over a representation relation as `rep_sound` is |
| `Closure.lean` | `SubAction`, `fair_from`, `fair_extends`: machine closure from the sub-action condition, for any state space |
| `Refine.lean` | `Refines`, `MachineClosed`, `ClosedRefines`, `refines_rep` (safety half by simulation, one `ExitRep` per fairness condition of `A`), `checkRefine`, `checkRefine_sound`, `phantomB_sound` |
| `Scc.lean` | untrusted: Tarjan's components and the ranks, structural so that the kernel runs them |
| `RefineVerify.lean` | `verifyRefineK`, `verifyRefineN` and their soundness |

**Safety half.** The mapping evaluates at every state of the tree, initial states map to
initial states of `A`, and every step maps to a step of `A` or to a stutter.

**Liveness half, and the strong-fairness criterion.** `A`'s condition `b` fails on the image
only if the behaviour, from some point on, stays in a region (`b` enabled at the image, for
weak `b`; anywhere, for strong `b`), takes no step whose image is a step of `b`, and (strong
`b`) visits states whose image enables `b` infinitely often. `fair_exit` excludes that from a
rank per state, a non-empty list of naturals. A prefix of a rank is a class; the last position
of the prefix, modulo the number of `M`'s conditions plus one, tags the class `dead` or with one
of `M`'s conditions. `checkRefine` checks at each state of the region and each of its steps
inside the region:

- no position of the rank rises below an equal prefix;
- a step of the action a class is tagged with leaves that class;
- the whole rank is tagged `dead` and the state is not one that must recur, or it is tagged
  with a condition enabled at the state;
- every proper prefix is tagged with a *strong* condition that is not enabled at the state.

A class tagged with a weak condition enables it throughout and never takes it, which `WF`
forbids. A class tagged with a strong condition never takes it, so `SF` forces it to be
disabled from some point on, which is the sub-class one position deeper. This is Streett
emptiness (components, then components again without the states that enable an untaken strong
action), flattened so that it is checked state by state. A rank alone, with every condition
treated as weak, is unsound for `SF`: `flip_refines` (`WF(toggle)`, `SF(fire)`) needs the nesting, and
the same model with `WF(fire)` is rejected (`Proofs/Refine.lean`).

**Machine closure.** `checkRefine` checks the sub-action condition at every state of the tree
(`subB`): each fairness action of `M` that is enabled there has a state-changing step among
the successors by `next`. It holds when every fairness action is a sub-action of `next`.
`fair_from` proves the rule once, for weak and strong conditions and any state space, finite
or not, by a scheduler: the conditions wait in a queue, the first enabled one steps and moves
to the back, and otherwise the behaviour stutters. An enabled condition that does not step
moves forward, so one enabled infinitely often steps infinitely often. `fair_extends` appends
that behaviour to any finite prefix. `formal/Cert` has the rule for certificate graphs
(`LGraph.machineClosed_of_subaction`, `certify_of_subParts`); it is restated here because the
two developments define fairness separately (`LeslieSim.fairness`, `TypedTLA.WeakFair`).

The condition is sufficient, not necessary. `ci/vacuous/phantom.spock`: `stuck` declares
fairness of an action that is no step of its `next`; it has no fair behaviour
(`phantomStuck_vacuous`, by `phantomB_sound`), refines everything (`refines_of_no_fairBehavior`)
and is rejected (`phantomStuck_rejected`). `avoids` is machine closed without the condition; the
certificates' exact test (`LGraph.mcB`) passes it, and `checkRefine` does not.

Sound only. A rejection proves nothing; the negative theorems state `verifyRefine… = false`
together with what does hold (for example the safety half).

Not implemented: refinement through the IR (`verifyIR`'s route) and on orbit representatives;
completeness; an exact machine-closure test.

## Verdicts about `.spock` files (`Surface/`)

Implemented (plan M5). `tools/spock/ast_dump.rs` writes the syntax tree `spock_syntax::parse`
returns, as JSON. `elabModel file model : Except String Model` turns one model of that tree
into a Typed TLA `Model`. A verdict is `OfElab file model P := ∃ M, elabModel file model = .ok M
∧ P M`, with the tree in the statement: the checker runs `elabModel` inside the closed term, so
the kernel (or the compiler) computes the model.

| File | Content |
|---|---|
| `Ast.lean` | `spock_syntax::ast`, constructor for constructor, without spans |
| `Decode.lean` | `decodeFile : Json → Except String File` |
| `Elab.lean` | `elabModel`, `elabFull` (the model, its `eventually(always(p))` properties, and the settings it ignored), `elabPred`, `elabRefine` |
| `SeqLayout.lean` | the layout of a sequence and its operations |
| `Verify.lean` | `OfElab`, `ElabSafe`, `ElabStab`, `OfElabRefine`, `ElabRefines`; `checkElab_sound`, `elabSafeK`, `elabSafeN`, `elabUnsafeK`, `elabStabN`, `elabRefinesK`, `elabRefinesN` |
| `Gen/*.lean` | the trees of `token_ring.spock`, `paxos.spock`, `lost_update.spock` the 37 other files of the refinement theorems and the 2 of `ci/effects` as Lean terms, written by `pipeline lean`; CI fails if they are not what the exporter gives |
| `Diff.lean` | the pointwise diff of `elabModel` against spock's IR |
| `RefineDiff.lean` | the same for `elabRefine`: mapping, abstract model and both sides' fairness |
| `Cli.lean`, `Main.lean` | the `pipeline` executable: `census`, `diff`, `count`, `lean`, `refine`, `refdiff` |

spock has no resolved or typed tree: `spock_types` goes from the parser's tree to `spock_ir`
in one pass. So `ast_dump` exports the parser's tree and `elabModel` resolves names and infers
the types it needs itself (which field a name is, set or map, the constructors of a variant).
Spock's resolver, type checker and lowering are therefore not trusted; `elabModel` does not
type-check, and is meant for files spock accepts.

What `elabModel` does: records are right-nested pairs; constructor `i` of an `n`-constructor
variant is `inr^i (inl payload)`, the last `inr^(n-1) payload` (`Option` is `None | Some`);
atoms are `atomLit` by index; calls are inlined, a parameter `p` of `f` bound as `f.p`;
constants are inlined; the ranges in the state's declared type become the first invariant;
`let x = one_of(maps(D, R))` is one `oneOf` per element of the closed set `D`; `len` of a set
or map over an enumerable type is a sum of membership tests; `min` and `max` are `choose`.
Names of files the file `use`s resolve in the trees passed as `deps` (types `m::T`, their
constructors, functions and constants); `match` in an action, or-patterns and binders over a
variant's constructors are elaborated. `fairness` becomes `Model.fairness`: `weakly_fair` and
`strongly_fair` of an action, a closure, or `all x: D { .. }` (one condition per element).

Added for the refinements of `ci/certs.txt` (each is a trusted clause, tested by the diff):

- **Sequences.** Typed TLA has sequence values but no expression for a sequence of one
  element, so no non-empty sequence can be written in it. A `Seq<T>` of `n` elements is
  therefore the pair of `n` and the map from `0, .., n - 1` to the elements
  (`SeqLayout.lean`): literals, `push`, `head`, `tail`, `len`, `is_empty`, `elements`, `slice`,
  `++`, indexing, and comprehensions over ranges, types and sequence literals. Each errs where
  spock's does. Typed TLA's own `seqEmpty`, `head`, `tail`, `seqAppend`, `seqLen` and `seqIdx`
  are not used.
- **Recursive functions** are unrolled `recDepth` (64) times from an expression that errs: a
  verdict about the model excludes a deeper call. Each unrolling's body is elaborated once
  and shared, so two recursive calls in a body do not double the work. A recursive action is
  rejected.
- **Patterns** in `require let` (the step is disabled where the pattern does not match), in
  `let`, and in binders; constructor, tuple and literal patterns nest.
- **Comprehensions with several binders** and `flatten` of sets over a type that cannot be
  enumerated: the outer binders range over a type whose values are written out, and the
  result is a union. Binders over `Set<T>` for `T` of at most 8 values range over the subsets,
  written out. `<=` on sets is inclusion. `sum` over a closed set is written out.
- **A used file's struct**: its fields, and its functions without arguments that return
  `Bool` or `Int`, elaborated with the types and constants the `use` gives that file.
- **Effects**: `type Net = Bag;` binds the interface `Net` to the struct `Bag`; a `let` whose
  value is a call of an action is that action's steps, each going on with the rest of the
  block.
- The ranges inside a variant or a sequence in the state's type are part of the declared-types
  invariant.

It rejects, with a message, everything else: `subsets`, bit vectors, `random`, a binder over a
set of values that are not scalars, and the settings `constraints`, `step_properties`,
`terminal`, `inductive`, `hidden` and `log`. `elabModel` accepts and ignores `refines`,
`symmetry`, `expect`, and `properties` other than `eventually(always(p))` under
`weakly_fair(next)`: `Elabd.ignored` lists them.

**Refinement.** `elabRefine file deps name k` elaborates the model, the `k`-th entry of its
`refines` (its mapping `f`, and the abstract state's model with the `given` constants), and
returns `{model, spec, map}`. `ElabRefines file deps name k := ∃ r, elabRefine … = .ok r ∧
ClosedRefines r.model r.spec r.map`, the trees of the file and of every file it uses in the
statement. `pipeline refdiff` tests `elabRefine` against the IR's refinement entry: the
mapping's value, the abstract initial states, the abstract successors of each image, and the
successors by each fairness action of both sides, at every reachable state (at most
`--max-states`).

**The diff.** `elabModel` is a definition and is tested, not proved. `pipeline diff` runs the
IR that spock's own front end lowers the same file to (`tools/spock/ir_dump.rs`) with the
reference evaluator `SpockIR.Ctx`, breadth-first from its initial states, and at each state
`x`, with `back x` the state in `elabModel`'s layout, compares: the successor sets (as sets,
under `back`) and whether the step errs; the value of every `fn f(self) -> Bool` of the state
on both sides, the invariants among them; the declared-types invariant against the IR's
types. It compares the same at typed states drawn at random, reachable or not, and once per
model the initial states, the assumptions, the invariants' names and the deadlock setting.
`ci/elabdiff.py` runs it on every model `elabModel` accepts and on source mutants.

Measured on the in-tree `spock/` (150 files, 255 models):

- Census: `elabModel` accepts 122 models (50 with nothing ignored), in 78 files (43, 24 and 33
  before M6a). Each file is elaborated with the trees of the files it uses. Most frequent
  first rejections: `step_properties` 32, `constraints` 30, `terminal` 15, a binder over a
  type or value that is not a set of scalars 14, `subsets` 11, no `init` 7, a call of another
  file's function or a builtin 7, `random` 5.
- Diff: 122 of 122 accepted models agree (20,366 reachable states at most 300 a model, 24,400
  sampled states, 178,034 comparisons, none inconclusive; 57 s). With the 7 models of
  `ci/fair` and `ci/vacuous`, 129 of 129.
- Refinement (`ci/elabdiff.py refines`, `ci/refines_expected.txt`): `elabRefine` accepts and
  `pipeline refine` proves every line of `ci/certs.txt` (19 corpus models, 23 entries, and
  `gate` `fair`) and all 4 of `ci/certs_sym.txt`. The 29 agree with the IR's refinement entry
  at every compared state (39,479 comparisons, none inconclusive; 53 s). The two refused
  `gate` models and the two `phantom` models that fail the sub-action condition print what
  the file expects.
- Mutants: 216 one-token mutants of the functions and actions of six specs (`token_ring`,
  `paxos`, `lost_update`, and `write_through_cache`, `scheduling_allocator`, `increment_seq`
  for sequences). spock rejects 30. Of the other 186 the diff kills 174, 104 of which leave
  the state and transition counts unchanged. The 12 survivors are listed in
  `ci/elab_mutants_expected.txt`: 5 change an assumption without changing its value for the
  model's constants, 3 are equivalent, 3 change a temporal property and 1 the refinement
  mapping, which `elabModel` ignores. Of the sequence specs' mutants (75 valid) 4 survive,
  all among those. 250 s.
- Seeded bugs in `elabModel` (run by hand, not in CI): exclusive ranges taken as inclusive,
  `>` as `>=`, a struct update reading the wrong field, `Some` built as `None` are each
  reported; "a match takes its last matching arm" is not, since no match in the three specs
  has overlapping arms. Not repeated for the sequence clauses.
- `elabModel`'s state and transition counts equal `spock check`'s: token ring `six`
  46,656 / 248,832; Paxos 25 / 82, 3,921 / 23,467 and 185,369 / 1,350,916.

Not implemented: the diff against the engine itself (it goes through `SpockIR.Ctx`, which
`ci/walkdiff.py` compares with the engine at the pinned `SPOCK_REV`, while this diff uses the
in-tree `spock/`, whose syntax tree is newer); verdicts through the IR (`verifyIR`) or under
symmetry for elaborated models; a type check in `elabModel`; refinement on orbit
representatives.

## Models with effects (`Fx*.lean`, `Surface/Elab.lean` `elabFx`)

Implemented (plan M11), for a state with one field of a bound interface.

`elabModel` inlines a bound interface's handler, so its verdict is about that handler alone.
`elabFx file model : Except String FxModel` gives the effect form:

| Part | Content |
|---|---|
| `FAct` (`Fx.lean`) | a Typed TLA action with `op n arg x k`: perform operation `n` on `arg`, bind the result to `x`, go on with `k` |
| `FxModel.init`, `next`, `fairness` | the workload, as `FAct`s over its own state; the interface's field holds a placeholder (`pre`) |
| `FxModel.ops` | the model's handler: per operation `"Iface.op"` a Typed TLA action over the handler's state (`#h`) and the argument (`#a`), returning the pair of next state and result |
| `FxModel.invs`, `hinvs` | invariants of the workload's state; the declared types of the handler's state |

Two readings, and the theorem that they agree:

- `FxModel.subst : Model` substitutes the handler (`FAct.inline`). Its state is the pair of the
  workload's state and the handler's. The existing checkers run on it.
- `FAct.den` reads the workload as a `Composed.Prog FxOp Val Unit Unit`, operations
  uninterpreted. `FxModel.emodel` is the `Composed.EModel`; `F.Behavior h t₀` are its
  behaviours bound to a handler `h` over any state type, by `EModel.step`. `hdOf F.ops` is the
  model's handler as a `Composed.Handler`.
- `inline_sim` (`FxLink.lean`): if `F.wfB` (decided: each handler action reads only `#h` and
  `#a`, and the workload's expressions and binders avoid the names the substitution adds),
  the evaluation of the substituted action and the runs of the workload under
  `Prog.handle (hdOf F.ops)` have the same successors and the same errors.
  `FxModel.behavior_iff`: the behaviours of `F.subst` are exactly `F.Behavior (hdOf F.ops) pre`.

Verdicts (`FxVerify.lean`, `Surface/Verify.lean`):

```lean
structure FxSafe (F : FxModel) : Prop where
  wf : F.wfB = true
  safe : Safe F.subst
  committed : F.Committed

structure FxRefines (F : FxModel) (A : Model) (f : Expr) : Prop where
  wf : F.wfB = true
  refines : ClosedRefines F.subst A (fxMap f)
  committed : F.Committed

abbrev ElabSafeFx (file : File) (name : String) : Prop := ∃ F, elabFx file name = .ok F ∧ FxSafe F
def ElabRefinesFx file deps name k : Prop :=
  ∃ r, elabRefineFx file deps name k = .ok r ∧ FxRefines r.model r.spec r.map
```

The link (`FxModel.lean`, `FxVerify.lean`). `F.Conforms R h t₀ := Prog.HSim R h (hdOf F.ops) ∧
R t₀ pre`: the model's handler simulates `h` on good outcomes through `R`.

```lean
theorem FxSafe.transfers (hF : FxSafe F) (hc : F.Conforms R h t₀) (hb : F.Behavior h t₀ b) :
    ∀ k, ∀ φ ∈ F.invs, eval (Model.env (b k).1) φ = .ok (.bool true)

theorem FxRefines.transfers (hF : FxRefines F A f) (hc : F.Conforms R h t₀)
    (hb : F.Behavior h t₀ b) (n : Nat) :
    ∃ α, A.FairBehavior α ∧ ∀ k, k ≤ n → eval (Model.env (b k).1) f = .ok (α k)
```

Both use `Composed.EModel.step_sim` (`formal/Composed/Composed/EffectSubst.lean`) and
`behavior_iff`. `FxModel.errFree_subst` adds freedom from errors under `Prog.ESimW`.
`FxSafe.nonvacuous`: the model's handler conforms to itself and has a behaviour.
`notConformsB_sound`: if `FxSafe F` and the workload of `F` over the handler `H` has a replayed
trace to a state where an invariant of `F` is false, then `¬ F.Conforms R (hdOf H) pre` for
every `R`.

The commit rule (`FxCommit.lean`). `Strands h A ρ w`: a run of `A` under `h` from `w` performs
an operation and then has no run that finishes. `F.Committed`: `next` does not strand under the
model's handler at any reachable state of `F.subst`. `FAct.strands` decides it per state
(`strands_iff`); `strandedB_sound` refutes it on a replayed trace. spock's rule is syntactic
(`require` after an operation); this one is per handler and per reachable state.

Not proved, and not claimed:

- The link is to `formal/Composed`. It does not go through `formal/Discipline`, whose theorems
  are about `EModel.ofIR` of a well-typed, syntactically committed IR; `elabFx`'s output is
  tested against spock's IR (the diff below), not shown to be that translation.
- Liveness under another handler. `FxRefines.transfers` is the safety part.
  `FxModel.refines_subst_fair` gives the whole refinement from a fair behaviour of `F.subst`
  with the same workload states; `Composed`'s `fair_subst` (with `Reflects`) is not connected.
- Deadlock freedom and `Committed` under another handler.
- Errors under `HSim` alone: a handler that always fails conforms.
- Invariants or mappings that read the handler's state: `elabFx` rejects them.
- A field of handlers per key (`Map<K, I>`), or two interface fields: `elabFx` rejects them.
- Conformance of one corpus handler to another.

CI (`ci/elabdiff.py effects`, `ci/effects_expected.txt`): for every model of
`spock/examples/effects` and `ci/effects`, `pipeline fxcheck` gives the expected verdict,
`pipeline fxrefine` the expected outcome, and `pipeline fxdiff` / `fxrefdiff` compare the
effect form with its handler substituted against spock's IR of the same model (initial states,
successor sets at reachable and sampled typed states, invariants, the refinement's mapping,
spec and fairness). The diff's reading of an effect-form state is the pair re-assembled into
the state's record.

| Model | `fxcheck` | Diff |
|---|---|---|
| `token_ring.spock` `bag`, `fifo`, `lossy` | safe, 6 states | 621 comparisons each, 0 mismatched |
| `token_ring.spock` `live` | safe, 6 states; refinement 0 refines | 621; refinement 27 |
| `keyed_log.spock` `mem`, `tail` | rejected: one handler per key | (`elabModel` accepts both) |
| `ci/effects/ring_mutants.spock` `dup` | unsafe, 15 states | 648 |
| `ring_mutants.spock` `dup_refines`, `sink` | safe; refinement not shown | 648, 609; refinement 48, 11 |
| `ci/effects/ring_strict.spock` `strict_bag`, `strict_lossy` | safe; stranded at 3 of 6 states | no IR: spock refuses the file |

## Theorems

| Theorem | Model | States | Checked by | Time |
|---|---|---|---|---|
| `tokenRing33`, `tokenRing44` | token ring 3x3, 4x4 | 27, 256 | kernel | 57 s for `Proofs/Kernel` (45 s before the liveness proofs; 4 shared CPUs) |
| `tokenRingStab33` (`◇□unique_token`), `tokenRingLeads33` (`c[0] = c[2] ~> c[0] ≠ c[2]`) | token ring 3x3 | 27 | kernel | |
| `paxosOne` | Paxos one_acceptor | 25 | kernel | |
| `lostUpdateOne`, `lostUpdateTwo` (refuted) | lost update | 3, violation at depth 5 | kernel | |
| `tokenRing55`, `tokenRing66` | token ring 5x5, 6x6 | 3,125, 46,656 | `native_decide` | 27 s for `Proofs/Native` (5 s without `tokenRingStab66`) |
| `tokenRingStab55`, `tokenRingStab66` (`◇□unique_token`; 6x6 is spock's `six` with its property `stab`) | token ring 5x5, 6x6 | 3,125, 46,656 | `native_decide` | |
| `paxosThree` | Paxos three_acceptors | 3,921 | `native_decide` | |
| `paxosThreeBallots` (`Proofs/Big`, not in default build) | Paxos three_ballots | 185,369 | `native_decide` | 1m20s |
| `tokenRing33IR`, `paxosOneIR`, `lostUpdateOneIR`; `lostUpdateTwo_ir` (`verifyIR` false) | through the IR | 27, 25, 3 | kernel | 60 s for `Proofs/IR` |
| `memOnMap_rejected`, `lenOfSet_rejected`, `chooseEmpty_rejected` | models whose Typed TLA run errs: `verifyIR` false | | kernel | |
| `tokenRing44IR`, `tokenRing55IR`, `paxosThreeIR` | through the IR | 256, 3,125, 3,921 | `native_decide` | ~5 s for `Proofs/IRNative` |
| `Elab.paxosOneAcceptor`, `Elab.lostUpdateOneProc` : `ElabSafe file model`; `Elab.lostUpdateTwoProcs` : `OfElab file "two_procs" (¬ Safe ·)` | `paxos.spock` `one_acceptor`, `lost_update.spock` | 25, 3, violation | kernel | 10 s for `Proofs/Elab` |
| `Elab.tokenRingSix` : `ElabSafe`; `Elab.tokenRingSixStab` : `ElabStab Gen.tokenRing "six" "stab"`; `Elab.paxosThreeAcceptors` : `ElabSafe` | `token_ring.spock` `six`, `paxos.spock` `three_acceptors` | 46,656, 3,921 | `native_decide` | 27 s for `Proofs/ElabNative` |
| `Elab.paxosThreeBallots` (`Proofs/Big`) | `paxos.spock` `three_ballots` | 185,369 | `native_decide` | |
| `paxosOneSym` (spock's `one_acceptor` with its `symmetry = [Acceptor, Value]`), `lostUpdateOneSym`; `lostUpdateTwoSym_rejected`, `lostUpdateTwoSym_unsafe` | on representatives | 25 of 25, 3 of 3 | kernel | 110 s for `Proofs/Sym` |
| `lostBound3` (lost update, three processes, `x ≤ 3`) | on representatives, 6 renamings | 22 of 84 | kernel | |
| `symCx_rejected` (with `symCx_unsafe`, `symCx_exhaustive`), `hintOutside_rejected`, `constNotFixed_rejected`, `namedAtom_rejected`; `junkHint_identity`, `junkHint_harmless` | negative tests under symmetry | | kernel | |
| `paxosThreeSym` (`three_acceptors` with `symmetry = [Acceptor, Value]`) | on representatives, 12 renamings | 443 of 3,921 | `native_decide` | 3.6 s; 10 s for `Proofs/SymNative` |
| `paxosLopsided_rejected` (quorums `{a1,a2}`, `{a1,a3}`) | a constant the group moves | | `native_decide` | |
| `paxosThreeBallotsSym` (`Proofs/Big`, not in default build) | on representatives, 12 renamings | 17,153 of 185,369 | `native_decide` | 2m40s, and as long again for the count |
| `flip_refines`, `flip_refines_strong` : `Safe M ∧ Refines M A f`; 4 negative examples (`fire` weakly fair, `toggle`'s fairness dropped, wrong mapping, and the safety half of the first passing) | a 4-state model that needs `SF`, against `WF(finish)` and `SF(finish)` | 4 | kernel | 3 s for `Proofs/Refine` |
| `ElabRefine.incrementLockedAbstract`, `ElabRefine.incrementLockedRacy`, `ElabRefine.petersonLock`, `ElabRefine.paxosOneAcceptorVoting` : `ElabRefines file deps model k`; 3 negative examples (mappings exchanged, spec with `WF(next)`, undeclared entry) | `increment_locked.spock` `two_threads` (both entries), `peterson.spock` `two_procs`, `paxos.spock` `one_acceptor` | 9, 9, 42, 25 | kernel | 42 s for `Proofs/ElabRefine` |
| `ElabRefine.incrementSeqAbstract`, `ElabRefine.incrementSeqRacy`, `ElabRefine.lockHsLock`, `ElabRefine.lockHsPeterson`, `ElabRefine.effectsTokenRingLive` (`WF` to `WF`), `ElabRefine.gateFair` (weak and strong on both sides) | `increment_seq.spock` `seq_threads` (both entries), `lock_hs.spock` `two_procs` (both), `examples/effects/token_ring.spock` `live`, `ci/fair/gate.spock` `fair` | 9, 9, 28, 28, 6, 12 | kernel | |
| `ElabFx.tokenRingBag`, `ElabFx.tokenRingFifo`, `ElabFx.tokenRingLossy`, `ElabFx.tokenRingLiveSafe` : `ElabSafeFx file model`; `ElabFx.tokenRingLive` : `ElabRefinesFx file deps "live" 0`; `ElabFx.tokenRingBag_transfers` (the link on `bag`) | `examples/effects/token_ring.spock` in the effect form, each with its own handler | 6 each | kernel | 19 s for `Proofs/ElabFx` |
| `ElabFx.dupUnsafe` : `OfElabFx file "dup" (¬ Safe ·.subst)`, `ElabFx.dupNotConforming` (`Dup` conforms to `Bag` under no relation); `dup_refines` not verified; `sink` safe, refining without the spec's fairness, not verified with it; `ElabFx.strictBag` : `ElabSafeFx`, `ElabFx.strictLossyStrands` : `OfElabFx file "strict_lossy" (fun F => Safe F.subst ∧ ¬ F.Committed)` | negative tests for effects: `ci/effects/ring_mutants.spock`, `ci/effects/ring_strict.spock` | 15, 15, 2, 6, 6 | kernel | |
| `ElabRefine.phantomToggles`; `ElabRefine.phantomStuck_vacuous` (`Refines` holds: no fair behaviour), `ElabRefine.phantomStuck_rejected`; `gate` `starved` and `held`, `phantom` `avoids` not shown | `ci/vacuous/phantom.spock`, `ci/fair/gate.spock` | 2, 1, 12, 12, 2 | kernel | |
| `ElabRefine.ewd840Sync` (`WF` to `WF`), `ElabRefine.pcrProductStages` (4 `WF` to 4 `WF`), `ElabRefine.pcrStagesClean` | `ewd840.spock` `ring_of_3`, `pcr_product.spock` `five`, `pcr_stages.spock` `five` | 302, 305, 83 | `native_decide` | 43 s for `Proofs/ElabRefineNative` |
| `ElabRefine.writeThroughCacheInternal`, `ElabRefine.writeThroughCacheLive` and `ElabRefine.writeThroughCacheLiveEach` (3 `WF` and 2 `SF` of the model; the corpus' strong-fairness refinement), `ElabRefine.schedulingAllocatorSimple`, `ElabRefine.allocatorImplementationScheduling` (43 conditions), `ElabRefine.tlcmcReachability`, `ElabRefine.voteProofConsensus`, `ElabRefine.parReachReachable` | `write_through_cache.spock` `two_procs` and `live` (both entries), `scheduling_allocator.spock` `refinement`, `allocator_implementation.spock` `three_clients`, `tlcmc.spock` `graph_7`, `vote_proof.spock` `three_acceptors`, `par_reach.spock` `mc` | 5,196 (three times), 1,690, 17,701, 2,590, 6,962, 393 | `native_decide` | |
| `ElabRefine.paxosThreeAcceptorsVoting`, `ElabRefine.votingThreeBallotsConsensus`, `ElabRefine.voucherIssueLifeCycle`, `ElabRefine.barriersSixBarrier` | `paxos.spock` `three_acceptors`, `voting.spock` `three_ballots`, `voucher_transaction.spock` `issue`, `barriers.spock` `six` | 3,921, 6,752, 4,199, 29,279 | `native_decide` | |
| `ElabRefine.votingThreeAcceptorsConsensus`, `ElabRefine.germanControlCmp`, `ElabRefine.germanDataControl` (`ci/certs_sym.txt`, without reduction) | `voting.spock` `three_acceptors`, `german_control.spock` and `german_data.spock` `two_nodes` | 599, 1,461, 3,390 | `native_decide` | |
| `ElabRefine.ewd840Unfair_rejected` (with `ewd840Unfair_safe`), `ElabRefine.pcrProductDropped_rejected`, `ElabRefine.pcrProductStrong`, `ElabRefine.paxosIdentity_rejected`, `ElabRefine.paxosSpecStronger_rejected`, `ElabRefine.writeThroughCacheWeak_rejected` (its two `SF` weakened), `ElabRefine.writeThroughCacheDropped_rejected`, `ElabRefine.ewd840Phantom_rejected` (a fairness action outside `next`) | negative tests: fairness dropped or weakened, wrong mapping, a spec liveness the model violates, a model that is not machine closed by the sub-action rule | | `native_decide` | |

`spock check` reports 443 distinct states and 2,682 generated for `three_acceptors` with
`symmetry = [Acceptor, Value]` added to the model, and 17,153 distinct for `three_ballots`;
`scripts/counts.lean` checks the first two numbers and `Proofs/Big` the third.
The kernel does not finish Paxos with two acceptors through the IR, with or without symmetry
(over 9 GB); those runs are compiled.

`Proofs/IR` and `Proofs/IRNative` also check `verifyIR M = verifyK M` (token ring 3x3, Paxos
one_acceptor, lost update with one and two transactions) and `verifyIR M = verifyN M` (Paxos
three_acceptors).

Negative tests in `Proofs/Kernel`: a token ring where node 0 may create a token at any time is safe
but its `◇□unique_token` is rejected; `◇□(c[0] = 0)` and `unique_token ~> ¬unique_token` are rejected.

`native_decide` trusts the Lean compiler and adds one axiom per theorem
(`<thm>._native.native_decide.ax_1_1`). `scripts/axioms.lean` fails on any other axiom.
`precompileModules = true` makes the compiled verdicts run natively, not interpreted.

`lake env lean --run scripts/counts.lean` checks that the hand translations and the elaborated
models produce `spock check`'s distinct and generated counts, without symmetry and on representatives. Matching counts are weak evidence:
they missed 9 of 13 invariant mutants of the hand translations, and miss 104 of the 174 source
mutants the diff kills.

Plan: `docs/F0018-verified-pipeline-plan.md`.
