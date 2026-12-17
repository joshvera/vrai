# Pipeline: verified verdicts on Typed TLA models

A model is a Typed TLA term (`Model`: assumptions, init action, next action over `self`,
invariants, deadlock flag, evaluation mode). `Safe M` says, in Typed TLA's semantics (`M.ev`,
`M.evA`, `Reachable`): the assumptions hold, an initial state exists, nothing reachable errs, every
invariant holds on every reachable state, and (if `deadlock`) every reachable state has a successor.

**The mode** (plan M9). `Model.cfg : TypedTLA.Cfg` is the integer mode (`math`, or `checked64`:
a literal or an arithmetic result outside `i64` is an error, as in spock's engine) and the
depth of recursive functions. `M.ev` and `M.evA` are `TypedTLA.evalM` and `evalActionM` under
it, and every statement here is in terms of them. At the default mode (`math`, depth 0) they
are `eval` and `evalAction`: `evalM_default : evalM {} .empty ρ e = eval ρ e`,
`Model.ev_default`, `Model.evA_default`, `safe_default`. The hand translations use the default;
The typed translator (`Surface/Tr`) uses `checked64` at depth `SpockIR.maxDepth`.

Trusted: Lean's kernel and Typed TLA's semantics. Then, for a verdict about a hand translation
(`TokenRing.lean`, `Paxos.lean`, `LostUpdate.lean`), that translation; and for a verdict about a
`.spock` file (`Surface/`, below), spock's parser, its source-graph exporter (`spock_types`'
`ast_dump` example), the decoder, and the typed translator (`formal/Surface`'s `check`, then
`Surface/Tr`; for a model with effects, `trFx`) as the definition of the file's meaning. Each
model the translator gives is well typed by construction (`trModel_typed`). A declared symmetry is checked, not trusted.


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
- `View.lean`: a `View X` is a state space as the checks see it: an order on `X`, and the
  initial states, the successors and the successors by each fairness action as lists.
  `View.Sound` relates it to a transition system through `enc` and a validity predicate. The
  liveness and refinement checks are written once, on views (`View.stab_sound`,
  `View.leads_sound`, `View.closedRefines`), and used at `Val` (`Model.view`, `enc` the
  identity) and at `SpockIR.Val` (`IR.view`). See "Liveness and refinement through the IR".
- `Fair.lean`, `Closure.lean`, `Refine.lean`, `Scc.lean`, `RefineVerify.lean`: refinement under
  per-action weak and strong fairness, and machine closure of the model's fairness, each proved
  once. See "Refinement under fairness" below.
- `Temp.lean`, `Props.lean`: a model's temporal properties (S3b of F0019) under the model's
  own weak and strong fairness. See "Temporal properties" below.
- `Lasso.lean`, `LiveRefute.lean`, `FindLasso.lean`: violated liveness verdicts. A fair lasso,
  found in the term and checked on `M.evA`, gives `¬ Stab`, `¬ LeadsTo` or `¬ Refines`. See
  "Liveness violations" below.
- `FreeVars.lean`, `Fx.lean`, `FxLink.lean`, `FxModel.lean`, `FxCommit.lean`, `FxVerify.lean`:
  models with effects. The workload keeps its operations, the handler is apart, and a verdict
  about the handler-substituted model is linked to `formal/Composed`'s handler substitution.
  See "Models with effects" below.
- `FxLive.lean`: liveness across handlers (S4c of F0019). What a liveness verdict about a
  model with effects gives for a driver, under another handler, that serves the model's
  fairness actions. See "Liveness across handlers" below.
- `Search.lean`: untrusted search, used by `verifyN` and `scripts/counts.lean`.
- `Tree.lean`: the state tree and breadth-first search, generic in the element type and its order;
  used at `Val` (`verifyK`) and at `SpockIR.Val` (`verifyIR`).
- `IR/`: the lowering to the Lean mirror of `spock_ir` (`formal/SpockIR`), proved once for all
  models. See below.
- `Layout.lean`: records as right-nested pairs (`tup`, `fld`), shared by the hand translations
  and the surface encoding (`Surface/Encode.lean`).
- `Surface/`: models from `.spock` files, not hand translations. See below.
- `Lowering/`: F0020 spike, unproved. `Lift.lean` reads spock's own IR as a Typed TLA model in
  the typed translator's layout; `Compare.lean` normalises both and compares them part by part
  (`pipeline lowercheck`, `ci/lowercheck.py`). See `docs/F0020-lowering-validation.md`.
- `SymModel.lean`, `IR/Sym.lean`, `IR/CheckSym.lean`: symmetry reduction, proved once. See below.
- `IR/SymParts.lean`, `IR/LiveSym.lean`, `IR/RefineSym.lean`, `IR/RefineSymVerify.lean`,
  `IR/ViolationSym.lean`: liveness, refinement and violations on representatives. See below.

## Verdicts through the IR (`IR/`)

`verifyIR M` lowers `M` to an IR program, searches the IR's states inside the term, and checks
closure on a tree ordered by `SpockIR.Val.cmp`, with the plain (short-circuit) evaluator.

| File | Content |
|---|---|
| `Values.lean` | `enc : Val → SpockIR.Val` (an atom keeps its index; its IR type is its block, `blockOf a = a / 16`); `Canon`; `cmp_enc : Canon a → Canon b → SpockIR.Val.cmp (enc a) (enc b) = Val.cmp a b`; `enc_inj : Canon a → Canon b → enc a = enc b → a = b` |
| `Inv.lean`, `Ops.lean` | inversion of `evalF` per IR construct; the IR's set, map and range operations on encodings |
| `Lower.lean` | `lowerE`, `lowerA : Nat → RecTable → … → Option …`; `Scope`, `FnScope`, `RecTable` (the model's recursive functions, one IR function each), `EnvRel`, `EnvRel.put_fresh` |
| `SimE.lean` | `sim_e : lowerE N T φ σ e = some x → SimE cfg T φ N σ e x`, where `SimE` says: if `evalF` returns `w` under a related frame (`Rel`: the variables, and for each function in scope that an IR call's answer is the Typed TLA function's), then `evalM cfg` returns a canonical `v` with `enc v = w` |
| `SimInt.lean` | `sim_int`: under `checked64`, an integer expression (`IntExpr`: variables, literals, `+ - * / %`) has the same answer on both sides from some budget on, the same integer or an error on both. `same_chk`: the two range checks are the same check |
| `SimA.lean` | `sim_a : lowerA N T σ a = some st → Rel … → collect (outs (stepD (semAt n c fuel) env st)) = .ok l → Listed (evalActionM cfg ρ a) l`. `Listed r l`: no error; every Typed TLA successor is canonical and its `enc` is in `l`; every member of `l` is the `enc` of a successor |
| `Model.lean` | `lowerModel M N : Option Program` (the table `tableOf M`, the functions `lowerFns`); `lowerModel_lowers : lowerModel M N = some P → Lowers M (ctxOf P)` |
| `Check.lean` | `checkIR_sound : Lowers M c → checkIR c t = true → Safe M`, an instance of `rep_sound` with `R s x := Canon s ∧ enc s = x`; `verifyIR_sound : verifyIR M frame fuel = true → Safe M` |

`lowerE` covers every Typed TLA expression constructor except the six bit-vector ones (`bvLit`,
`bvArith`, `bvDivRem`, `bvBitwise`, `bvNot`, `bvCmp`), which it rejects, as it rejects an unbound
variable and a binder depth above the frame size `N` (default 32). `lowerA` covers every action
constructor. Typed TLA's `tagRank` is renumbered to the IR's so that the two orders agree.

**Recursion.** `letRec f x body e` becomes an IR function (its parameter in local 0, the
functions in scope by their indices) and `call f a` an IR call. The IR bounds the depth of
calls by `maxDepth` (100,000) and reports a deeper call as a limit, which is no answer. So
`lowerModel` accepts a model with recursive functions only when `maxDepth ≤ M.cfg.fuel`: an IR
answer at call budget `k` is then the Typed TLA answer at depth `k`, and the model's own depth
is at least that (`fnRel_unfold`, `sim_letRec`). `Proofs/Mode.lean` has `gaussIR` (a recursive
function through the IR, with no unrolling) and the rejections at smaller depths. The symmetry
route (`lowerSym`) lowers with an empty table, so it rejects recursion.

Strict lowerings, where the IR accepts what Typed TLA rejects: `mem x c` becomes
`subset (set [x]) c`; map index and update check `keys m` first; `seqLen` and `seqIdx` check
`concat s (seq [])` first. `mem_nonstrict_unsound` proves that lowering `mem` to the IR's `mem`
cannot satisfy `SimE` (the IR's `mem` answers on a map; Typed TLA's errs).

An IR error or a rejected lowering makes `verifyIR` false, which proves nothing. In `math`
mode Typed TLA's integers are unbounded and the IR's are checked i64, so `verifyIR` can be
false where `verifyK` is true; the converse is `verifyIR_sound`. In `checked64` mode the two
agree on integer expressions in both directions (`sim_int`). The two-directional statement is
not extended to the other constructors (the strict lowerings above make the IR err where
Typed TLA errs, which is tested, not proved), and no IR-route theorem turns an IR error into
`¬ Safe M`; refutations go through `refuteB` on the Typed TLA side.

One difference is left in `%`: the Lean IR mirror computes `i64::MIN % -1 = 0`, and so does
`checked64`; F0019 records that the engine reports an overflow there.

Not implemented: the pointwise diff of the hand terms against Spock's own IR dump.

### Liveness and refinement through the IR (`View.lean`, `IR/Live.lean`, `IR/Refine.lean`)

Implemented (plan M8). The three verdicts beyond safety run on the lowered program's states:

    verifyStabIR_sound   : verifyStabIR M P frame fuel cap = true → Safe M ∧ Stab M P
    verifyLeadsIR_sound  : verifyLeadsIR M P Q frame fuel cap = true → Safe M ∧ LeadsTo M P Q
    verifyRefineIR_sound : verifyRefineIR M A f frame fuel cap = true → ClosedRefines M A f

The statements are those of `verifyStabK`, `verifyLeadsK` and `verifyRefineK`. Each lowers the
model with the predicates or the mapping (`lowerModel M N fns`: the fairness actions become
the program's `model.fair` entries, the expressions its functions), searches the IR states
with `searchIR`, and runs the same check as the Typed TLA route, on `IR.view c`. `A` is lowered
separately, and the mapping is a function of `M`'s program whose value is looked up among
`A`'s states.

The checks are not copied. `View.stab_sound`, `View.leads_sound` and `View.closedRefines` are
proved once from `stab_rep`, `leadsTo_rep`, `fair_exit` and `refines_rep`, for any `View` that
is `Sound` with respect to `enc : S → X` and a predicate `C` on `S`:

- `cmp` decides equality on `X`, and `enc` is injective on `C`. This is where a state-changing
  step of `M` is one of the view (`enc_inj`), which enabledness and the sub-action condition need.
- each oracle (initial states, successors, successors by a fairness action) is `ActSound`:
  where it answers, every successor is in `C` and its `enc` is listed, and every listed value
  is the `enc` of a successor. These are `sim_a`'s clauses (`Listed`).
- a predicate is `PredSound`: where it answers, it answers as `eval` does.

`Model.view_sound` is the instance with `enc := id` and `C := True`; `IR.view_sound` is the one
with `C := Canon`, from `Lowers`.

`lowerWithin` refuses a model one of whose terms has more than `cap` nodes as a tree (default
`lowerCap`, 2^20). The lowering visits a term as a tree. Five corpus models were refused for
that reason while `elab` unrolled a recursive function or a fold with shared subterms; since
plan M9 a recursive function is a `letRec`, lowered to one IR function, and all 19 corpus
models go through (table below).

Not implemented: sharing in the lowering; the bit-vector constructors. The verdicts on orbit
representatives ("Liveness, refinement and violations on representatives") are checks of
their own beside `View`, not an instance of it.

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

Not implemented: the exact orbit count as a theorem; a Typed TLA route without the IR
(`verifySym`); `choose` over a domain of permuted atoms (refused by `evalS` unless its witness is
unique).

## Liveness, refinement and violations on representatives (`IR/SymParts.lean`, `IR/LiveSym.lean`, `IR/RefineSym.lean`, `IR/RefineSymVerify.lean`, `IR/ViolationSym.lean`)

The same relation `RepSym c` carries `Stab`, leads-to, `ClosedRefines` and a violation. Each
part beside the model (a predicate, the mapping, a fairness action, the spec) is lowered into a
context of its own with the model's constants and symmetry (`Alike`), so one renaming is `Ok`
in all of them and `Orb c g s x` (`s` canonical, `enc s = x.rename g`) transports each answer
read at a representative `x` to the state `s`.

- **Steps are classified before renaming.** A successor `y ≠ x` of a representative `x` is a
  move, also when `y` is in `x`'s orbit: the quotient's self-loop is a real step of the model.
  The rank is read at the tree node that a hint renames `y` to, and `orbitAll` reads the
  region and the rank under every renaming tried, so a rank is used only where it is
  orbit-invariant. A model with a cycle `s → π s`, `π s ≠ s`, outside `P` has no such rank and
  is rejected (`passCycle_rejected`, `passFlagCycle_rejected`); so is a rank that tells orbit
  members apart (`namedRank_rejected`). A rejection is inconclusive: rerun without symmetry.
  There is no annotated quotient.
- `checkStabSym_sound : Lowers M c → LowersVal M.cfg φ cP → Alike c cP → checkStabSym c cP tbls t rk =
  true → Safe M ∧ Stab M φ` and `checkLeadsSym_sound : … → Safe M ∧ LeadsTo M φ ψ`, instances of
  `stab_rep` and `leadsTo_rep`. `verifyStabSym_sound : verifyStabSym S P tbls frame fuel = true →
  Safe S.closed ∧ Stab S.closed (bindE S.consts P)`, and `verifyLeadsSym_sound` alike, compute
  the ranks in the term.
- `checkRefineSym_sound : LowersRef M A f R → checkRefineSym M.fairness A.fairness R tbls t h =
  true → ClosedRefines M A f`: `refines_rep` with `fair_exit` per spec condition, and machine
  closure by the sub-action rule, all at representatives. `SymRefine` is a model, a spec and a
  mapping over one list of constants; `verifyRefineSym_sound : verifyRefineSym S tbls frame fuel
  = true → ClosedRefines S.sm.closed S.sa.closed S.f`. The fairness helpers (`enabledIn`,
  `levelB`, `leaveB`, `subB`) are `Refine.lean`'s, on lists over a `StateEq`. They repeat
  `View.enabledIn`, `View.levelB`, `View.leaveB` and `View.subB`: the relation `RepSym` is not
  a function, which `View.Sound` takes (follow-up in the plan's "M7 status").
- `findViolationSym S` searches on representatives, keeping for each its parent and the
  renaming composed from the hints, and un-renames the path into a concrete trace of `S.closed`.
  The trace is untrusted: `refuteSymB` hands it to `refutesB` (`Replay.lean`), so
  `refuteSymB_sound : refuteSymB S tbls frame fuel = true → ¬ Safe S.closed` is `refutesB_sound`
  and there is no new replay theorem (`lostUpdateTwoSym_violation`: 8 representatives of 13, a
  trace of 5 states). An error that only `evalS` raises gives no trace (`symCx_inconclusive`).

## Refinement under fairness (`Fair.lean`, `Closure.lean`, `MachineClosure.lean`, `Refine.lean`, `Scc.lean`, `RefineVerify.lean`)

Implemented (plan M6a). A `Model` carries `fairness : List Fair`, each `Fair` an action and
whether it is strong. `M.FairBehavior σ` is `Init`, `□[Next]` and `WF` or `SF` of each. The
verdict is

    def Refines (M A : Model) (f : Expr) : Prop :=
      ∀ σ, M.FairBehavior σ →
        ∃ τ, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ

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
| `Fair.lean` | `FairOn`, `ExitRep`, `fair_exit`: a fair behaviour cannot stay in a region. The one liveness argument, over a representation relation as `rep_sound` is. `ExitRep.single`: the criterion with one level and one helper |
| `Closure.lean` | `SubAction`, `fair_from`, `fair_extends`: machine closure from the sub-action condition, for any state space |
| `MachineClosure.lean` | `MachineClosed`, `fairBehavior_through`, and the exact test: `closureGraph`, `closedB`, `closedB_sound`, `closedB_complete`, `closedB_iff` |
| `Refine.lean` | `Refines`, `ClosedRefines`, `refines_rep` (safety half by simulation, one `ExitRep` per fairness condition of `A`), `checkRefine`, `checkRefine_sound`, `phantomB_sound` |
| `Scc.lean` | untrusted: Tarjan's components and the ranks, structural so that the kernel runs them |
| `RefineVerify.lean` | `verifyRefineK`, `verifyRefineN` and their soundness |
| `Constrained.lean` | `ConstrainedRefines`: `ClosedRefines` of the constrained system (`InitC`, `NextC`, `Fair.onC`), equal to it on a plain model (`constrainedRefines_iff_closedRefines`); `machineClosedC_of_steps`; `engineBehavior_fairC` for the engine's reading of fairness. `SimOut`: the steps into excluded states are simulated. `LeadsToFC`: `P ~> Q` on the fair behaviours of the constrained system, under the model's own fairness conditions |
| `ProofCert.lean` | `SafeCertC`, `RefCertC`, `LiveCertC`: what a deductive proof supplies, with `SafeCertC.safeC`, `LiveCertC.constrainedRefines`, `RefCertC.simOut` and `SafeCertC.leadsToFC`. No checker concludes `ConstrainedRefines`; `Proofs/Ewd998/Live.lean` is a proof that does |
| `SymEval.lean` | evaluation at a symbolic state: each evaluator case as a total function with `simp` rules at its answers (`sym_eval`), and `kernel_rfl`. Covers the constructors `ewd998` and `async_termination_detection` use |
| `Proofs/Ewd998/` | `ewd998Four : ElabSafeC Gen.ewd998 "four"` by `SafeCertC`, with no enumeration of the 219 million states (F0017 M2a, `Four.lean`). `ewd998FourRefines : ElabRefinesC Gen.ewd998 deps "four"` and `ewd998FourLeadsTo : ElabLeadsToFC Gen.ewd998 "four" "liveness"` by `LiveCertC` and `SafeCertC.leadsToFC`, with the ranking the model declares (F0017 ML-L, `Live.lean`). `Model.lean` and `Shallow.lean` are generated (`scripts/proofcert_model.lean`, `scripts/proofcert_ewd998.py`) |
| `Proofs/ConstrainedRefine.lean` | negative test: a model whose constraint prunes its fair action has no fair behaviour in the engine's reading, and is rejected by `ConstrainedRefines` (`pruned_rejected`) |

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

**Machine closure** (`MachineClosure.lean`). `checkRefine` first checks the sub-action
condition at every state of the tree (`subB`): each fairness action of `M` that is enabled
there has a state-changing step among the successors by `next`. It holds when every fairness
action is a sub-action of `next`. `fair_from` proves the rule once, for weak and strong
conditions and any state space, finite or not, by a scheduler: the conditions wait in a queue,
the first enabled one steps and moves to the back, and otherwise the behaviour stutters. An
enabled condition that does not step moves forward, so one enabled infinitely often steps
infinitely often. `fair_extends` appends that behaviour to any finite prefix.

The condition is sufficient, not necessary. Where it fails, `checkRefine` runs the exact test
(plan M9): `closedB M S ix` is `formal/Cert`'s `LGraph.mcB` (every node reaches the largest
fair core; exact on a graph, `LGraph.mcB_iff`) on `closureGraph M S ix`, whose nodes are the
tree's states, whose edges are the steps of `next`, and whose helpers are `M`'s fairness
conditions. `closedB_sound : (∀ s, Reachable M.Init M.Next s → s ∈ S) → closedB M S ix = true →
MachineClosed M` maps a fair path of the graph to a behaviour and `Cert`'s fairness on
positions (`FairT`) to `WeakFair` and `StrongFair` (`holds_of_fairT`). The index `ix` is a
hint: an edge to a state it misnames becomes a stutter, which is sound.

`ci/vacuous/phantom.spock`: `stuck` declares fairness of an action that is no step of its
`next`; it has no fair behaviour (`phantomStuck_vacuous`, by `phantomB_sound`), refines
everything (`refines_of_no_fairBehavior`) and is rejected by both tests
(`phantomStuck_rejected`). `avoids` declares a strongly fair action that is no step of `next`
and can stay where it is disabled: the sub-action condition fails, the exact test passes, and
`phantomAvoids : ElabRefines Gen.phantom tickDeps "avoids" 0` is proved in the kernel.

The machine-closure test is exact: `closedB_iff : closedB M S ix = true ↔ MachineClosed M`
when `S` lists exactly the reachable states and `ix` is its index (`IndexOf`).
`closedB_complete` is the new direction: a fair behaviour's suffix is a fair path of the graph
(`closureGraph_fairFrom`, `fairT_of_holds`). Neither that the search's list holds only
reachable states nor that `hints`' index is that list's index (`IndexOf`) is proved, so for
`verifyRefine…` these hypotheses are not discharged in Lean: a `verifyRefine… = false` still
proves nothing by itself.

The rest of `checkRefine` and `checkStab` are sound only. A rejection there proves nothing;
the negative theorems state `verifyRefine… = false` together with what does hold (for example
the safety half).

Refinement through the IR is `verifyRefineIR` ("Liveness and refinement through the IR").

Refinement on orbit representatives is `verifyRefineSym` ("Liveness, refinement and violations
on representatives").

Both of those show machine closure by the sub-action condition alone; the exact test runs on
Typed TLA values (`checkRefine`).

Not implemented: completeness of `checkStab` and of the refinement part of `checkRefine`.

## Liveness violations (`Lasso.lean`, `LiveRefute.lean`, `FindLasso.lean`)

A rejected `verifyStab…` or `verifyRefine…` proves nothing. A violated liveness verdict is a
theorem of its own, as `replay_refutes` is for safety: the witness is a `Lasso`, a stem and a
non-empty cycle of states, and `Lasso.run` is the behaviour that walks the stem and then the
cycle for ever.

- **Fairness on a run is a finite condition** (`Lasso.lean`, any state type).
  `Lasso.infOften_iff` and `Lasso.evAlways_iff`: on a run, "infinitely often" is "at some step
  of the cycle" and "from some point on" is "at every step of the cycle". So
  `Lasso.holds_iff : a.Holds l.run ↔ a.OnCycle l.cycEdges`, for `WF` (a state of the cycle
  does not enable the action, or a step of the cycle is a step of it) and `SF` (no state
  enables it, or a step is one), and `Lasso.fairBehavior_iff` for `FairBehavior`. Both
  directions are needed: a refuted refinement has a run that is fair for the model and whose
  image is not fair for the spec. These are the cycle conditions of
  `TypedTLA/FairCycle.lean` (`CycleSatisfiesFairness`; a cycle of one state is its
  `FairStutterState`). Its `fairCycleWitness_sound` proves that a fair run exists and does not
  say which, so the run is explicit here.
- **The checks** (`LiveRefute.lean`). `fairLassoB M l` decides `M.FairBehavior l.run`
  (`fairLassoB_iff`): the first state is initial, every edge, the cycle's closing edge
  included, is a step of `next` or a stutter, and each fairness condition of `M` holds on the
  cycle.
  - `refuteStab_sound : refuteStab M P l = true → ¬ Stab M P`. The lasso is fair for `M`,
    satisfies `WF(next)` (which `Stab` assumes) and `P` is not `true` at a state of the cycle.
  - `refuteLeads_sound : refuteLeads M P Q l = true → ¬ LeadsTo M P Q`. As above, with a point
    where `P` is `true` and from which `Q` is not `true`.
  - `refuteRefine_sound : refuteRefine M A f l = true → ¬ Refines M A f`. The lasso is fair
    for `M`, and the mapping errs at one of its states or `fairLassoB A` fails on its image:
    the image's first state is not initial, an edge maps to neither a step of `A` nor a
    stutter, or a fairness condition of `A` fails on the image of the cycle. `Refines` asks
    for some `τ` with `M.ev f (σ k) = τ k`; `f` is a function, so `τ` is the image.
  - `refuteStab_run`, `refuteLeads_run` and `refuteRefine_run` state the witness: the fair
    behaviour and what fails on it.
- **The search** (`FindLasso.lean`, untrusted). On the graph of the model's states that the
  refinement hints use (`View.stateGraph`, `graphOf`, `obGraph` in `RefineVerify.lean`): the states
  the query allows, a strongly connected set that is a fair cycle through a state it must
  visit (`Scc.level`'s components and tags; under a failing strong condition the search goes on
  among the states that do not enable it), a closed walk through one witness per fairness
  condition, and a shortest stem. `refuteStabK`/`N`, `refuteLeadsK`/`N` and
  `refuteRefineK`/`N` run the search and the check in one closed term.

`refuteStab` and `refuteLeads` ask for the model's own fairness conditions and `WF(next)`.
`Stab` and `LeadsTo` assume only `WF(next)`, so for a model with other fairness conditions
this asks for more than the negated verdict needs: such a refutation also holds of the
verdict under the model's fairness, and a lasso that is fair for `next` alone is rejected.

Sound only. A lasso that is not accepted, or a search that finds none, proves nothing.

Negative tests (`Proofs/Lasso`): stuttering for ever where `unique_token` fails is a
behaviour of the mutant ring and is not accepted, since `WF(next)` fails on it; the flip
model's toggling lasso is not accepted under `SF(fire)`; a cycle without its last state, or
with a state added that does not step back, is not accepted; no lasso is found against the
verdicts that hold.

Not implemented: lassos through the IR or on orbit representatives; `eventually(p)` and the
other temporal forms `elabFull` does not give; printing a lasso as spock prints a
counterexample; completeness of the search.

## Verdicts about `.spock` files (`Surface/`)

Implemented (plan M5; front end replaced Dec 11, F0019 S4e). spock's exporter writes a file's
source graph (the parser's trees of it and of the files it uses) as JSON. A `Frontend`
(`Meaning.lean`) is what a front end makes of each model; the typed translator gives one,
`Tr.Frontend.tr` (`formal/Surface`'s `check` types the graph and resolves its names, then
`Tr/*` translates each part as a term with its typing derivation). A verdict is
`OfElab fe model P := ∃ r, fe.meaning model = .ok r ∧ P r.model`; a theorem names the graph as a
JSON string (`Surface/GenG`) read by `Tr.Frontend.ofJson`, and is proved by `native_decide`.

The rest of this section was written for `elab`, the earlier front end (`Elab.lean`, deleted):
it read the parser's tree alone and inferred types itself. The encoding it describes is the
translator's, which was compared with `elab` on every corpus model up to bound names before
`elab` was removed; the names `elabModel`, `elabRefine`, `elabFx` stand for the `Frontend`'s
`meaning`, `refined` and `fxMeaning`.

| File | Content |
|---|---|
| `Ast.lean` | `spock_syntax::ast`, constructor for constructor, without spans |
| `Decode.lean` | `decodeFile : Json → Except String File` |
| `Meaning.lean` | `Meaning`, `FxMeaning`, `Refined`, `Reading`, `Frontend`: what a front end gives |
| `Tr/*.lean` | the typed translator: `trModel` (with `trModel_typed`), `trFull`, `trRefine`, `trFx`, `Tr/Sym`, `Frontend.tr` |
| `Limits.lean`, `Entries.lean`, `Encode.lean` | the mode and binder bounds, a model's entries, the encoding's term builders |
| `Handles.lean` | the handle discipline of the effect form (F0019 S3c) |
| `SeqOps.lean` | the operations on sequences, in Typed TLA's sequence constructors |
| `Verify.lean` | `OfElab`, `ElabSafe`, `ElabStab`, `ElabProps`, `OfElabRefine`, `ElabRefines`, `ElabRefinesC` (`ConstrainedRefines` and `SimOut` of a model with constraints), `ElabLeadsToFC` (a `leads_to` property under the model's fairness and constraints); `checkElabProps_sound`, `checkElab_sound`, `elabSafeK`, `elabSafeN`, `elabUnsafeK`, `elabStabN`, `elabRefinesK`, `elabRefinesN` |
| `GenG/*.lean` | the source graphs of the files the theorems name, as JSON strings, written by `pipeline leangraph`; CI fails if they are not what the exporter gives |
| `Diff.lean` | the pointwise diff of a front end's model against spock's IR, temporal properties included |
| `RefineDiff.lean` | the same for a refinement: mapping, abstract model and both sides' fairness |
| `Cli.lean`, `Main.lean` | the `pipeline` executable: `census`, `diff`, `count`, `verdict`, `refine`, `refdiff`, `props`, `trcensus`, `trirdiff`, `leangraph` |

spock has no resolved or typed tree: `spock_types` goes from the parser's tree to `spock_ir`
in one pass. So `ast_dump` exports the parser's tree and `elabModel` resolves names and infers
the types it needs itself (which field a name is, set or map, the constructors of a variant).
Spock's resolver, type checker and lowering are therefore not trusted; `elabModel` does not
type-check, and is meant for files spock accepts.

What `elabModel` does: records are right-nested pairs; constructor `i` of an `n`-constructor
variant is `inr^i (inl payload)`, the last `inr^(n-1) payload` (`Option` is `None | Some`);
atoms are `atomLit` by index; calls are inlined, a parameter `p` of `f` bound as `f.p`;
constants are inlined; the ranges in the state's declared type become the first invariant;
`let x = one_of(maps(D, R))` is one `oneOf` per element of the closed set `D`; `min` and `max`
are `choose`.
Names of files the file `use`s resolve in the trees passed as `deps` (types `m::T`, their
constructors, functions and constants); `match` in an action, or-patterns and binders over a
variant's constructors are elaborated. `fairness` becomes `Model.fairness`: `weakly_fair` and
`strongly_fair` of an action, a closure, or `all x: D { .. }` (one condition per element).

Added for the refinements of `ci/refines_expected.txt` (each is a trusted clause, tested by the diff):

- **Sequences** (plan M9; before it, a pair of a length and a map). A `Seq<T>` is a Typed TLA
  sequence value. Typed TLA has `seqSingle e` (a sequence of one element) and
  `seqSlice s lo hi` beside `seqEmpty`, `head`, `tail`, `seqAppend`, `seqLen` and `seqIdx`, and
  `SeqOps.lean` writes literals, `push`, `head`, `tail`, `len`, `is_empty`, `elements`, `slice`,
  `++`, indexing, and comprehensions over ranges, types and sequence literals with them. Each
  errs where spock's does. Both new constructors have typing rules, cases in `type_soundness`
  and `wd_adequacy`, IR lowerings (`seq [x]`, the builtin `slice`) and cases in `sim_e`.
- **Recursive functions** (plan M9; before it, unrolled 64 times). `fn f(a, b) = body` called
  as `f(x, y)` is `letRec f p (body with a, b read from p) (call f (x, y))`, the arguments
  packed in a tuple, and an inner call is `call f (..)`. The depth is `recDepth`, which is
  `SpockIR.maxDepth` (100,000; an `example … := rfl` in `Diff.lean` pins the equality): a call
  deeper than that errs, where spock reports a limit. A recursive action is rejected.
- **Integers** are `checked64` (plan M9): an overflow is an error of the model, as spock
  reports it. `ci/overflow/overflow.spock`: spock reports `integer overflow` on `doubling`
  and `overflowDoubling : OfElab Gen.overflow "doubling" (¬ Safe ·)` is proved; `bounded` is
  `ok` and `overflowBounded` proves it safe.
- **Patterns** in `require let` (the step is disabled where the pattern does not match), in
  `let`, and in binders; constructor, tuple and literal patterns nest.
- **Set operations of the core** (F0019, Dec 11; before it, recursive functions over the set,
  which erred on a set of more than `recDepth` elements, where spock holds 2^24). `len` of a
  set or map, `subsets`, `flatten` and `maps(D, R)` are Typed TLA's `setCard`, `powerset`,
  `bigUnion` and `setMaps` (`TypedTLA/Eval.lean`), which spend no recursion depth. Each has a
  typing rule, cases in `type_soundness` and `wd_adequacy`, a membership theorem
  (`mem_flattenSets`, `mem_powersetVals`, `mem_mapsVals`), an IR lowering (the builtins `len`
  on a value checked to be a set, `subsets`, `unionAll`, `maps`) and a case in `sim_e`.
- **Comprehensions with several binders**: an outer binder over a type whose values can be
  written out is unrolled, and the result is a union; over any other set it is the
  `bigUnion` of a comprehension. Binders over `Set<T>` for `T` of at most 8 values range over
  the subsets, written out. `<=` on sets is inclusion. `sum` over a closed set is written out
  as a left fold from 0 in the order of the set's values, with spock's partial sums.
- **A used file's struct**: its fields, and its functions without arguments that return
  `Bool` or `Int`, elaborated with the types and constants the `use` gives that file.
- **Effects**: `type Net = Bag;` binds the interface `Net` to the struct `Bag`; a `let` whose
  value is a call of an action is that action's steps, each going on with the rest of the
  block.
- The ranges inside a variant or a sequence in the state's type are part of the declared-types
  invariant.

It rejects, with a message, everything else: `subsets`, bit vectors, `random`, a binder over a
set of values that are not scalars, and the settings `constraints`, `step_properties`,
`terminal`, `hidden` and `log`. `elabModel` accepts and ignores `refines`, `symmetry`,
`expect`, `inductive` and `rankings` (read by `spock prove` only): `Elabd.ignored` lists them. `properties` are elaborated one by one
(`elabTemp`); one that is not modelled (past, branching and probabilistic operators, `within`)
is listed with its reason in `Elabd.propErrs`, and `ignored` then names `properties`.

### Temporal properties (`Temp.lean`, `Props.lean`, F0019 S3b)

`Temp` is spock's `Temporal` without past, branching and probability: predicates of a state
and of a step (closures `|s| p`, `|s, next| p`, or `Owner::f`), `!`, `&&`, `||`, `==>`,
`always`, `eventually`, `leads_to`, and `all`/`exists` over a closed domain. `Temp.Sat` is its
meaning on a behaviour. A step predicate is `[A]_state` where the nearest temporal operator
above it (negations pushed down) is `always` and `<<A>>_state` where it is `eventually`, as
in spock (RFD0006); `Sat` carries the polarity, flipped by `!` and by the left of `==>` and of
`leads_to`. `Temp.Holds M φ`: every fair behaviour of `M` (`Model.FairBehavior`: `init`, then
`next` steps or stutters, under every weak and strong condition of `M.fairness`) satisfies `φ`.

The checker (`checkProp`) splits `φ` at its top-level `&&` and `all` (each domain evaluated)
into goals of eight shapes: `□p`, `□[A]`, `p ~> q`, `□◇q`, `□◇<<A>>`, `◇□p`, and, at the start,
`p ⇒ ◇q` (or `◇q`) and `p ⇒ □q`. The two safety shapes are checked at every reachable state
(`coversB`: the state set is closed under `init` and `next`), and `p ⇒ □q` on the states
reachable from the initial states where `p` holds (`invFromB`, a closed search). The five
liveness shapes are each an `Exit`: no fair behaviour stays, from a seed on, in a region along
some steps while visiting `recur` infinitely often. `exitB` checks an `ExitRep` (`Fair.lean`'s
`fair_exit`) on the region, with ranks from `Scc.lean` that it does not trust. Other shapes (a
liveness `||`, `exists` over liveness, `◇` of a conjunction under `□`, ...) are not checked: the
checker answers `false`.

    checkProp_sound   : checkProp M t fuel φ = true → φ.Holds M
    verifyPropN_sound : verifyPropN M φ = true → φ.Holds M

`Surface.ElabProps file deps name` states, of `elabFull`'s model and properties: every property
is modelled and holds, the model is `SafeC`, it has no state or step constraints, and its
fairness is machine closed (the sub-action rule `subOn`, else `closedB`, exact), so the fair
behaviours are not vacuous. Both the sub-action rule and the liveness regions are linear in the
states (`token_ring` `six`, 46,656 states: 13 s compiled; `closedB`'s backward sweeps and
`Tree.search` from sorted seeds were quadratic). `checkElabProps_sound` proves it from the
check; `Proofs/ElabPropsNative.lean` proves it of `hour_clock`'s `live` (a step predicate under
`always(eventually(..))`, and `all n in 1..=12`), `scheduling_allocator`'s `three_clients`
(`leads_to` under `all c, r`, seven weakly fair actions) and `token_ring`'s `six`. `pipeline
props AST MODEL` prints each property's verdict. CI (`ci/elabdiff.py props`,
`ci/props_expected.txt`) runs it on the 83 corpus models that take under 30 s and checks each
against `spock check`: 55 properties proved, 6 not shown (spock reports all 6 violated), no
disagreement.

Not done: models with state or step constraints (spock checks liveness on the constrained
graph, and whether a fairness action is enabled there is not pinned down); violated
properties of the new shapes (a rejection proves nothing; `LiveRefute` covers `Stab` and
`LeadsTo` under `WF(next)` only); completeness of the checker.

The diff (`Diff.lean`) decodes spock's `Temporal` and pairs it with `elabTemp`'s formula:
the same operators in the same places (conjunctions and disjunctions flattened), the same set
of values under each binder, and then, for each valuation, every state predicate at every
compared state and every step predicate at every compared step. Properties spock synthesizes
for `refines` are left to `RefineDiff`. This is what kills the temporal mutants of
`ci/elab_mutants_expected.txt` that `elab` used to ignore.

**Symmetry** (`Surface/ElabSym.lean`). `elabRefineSym file deps name k : E SymRefine` and
`elabModelSym file name : E SymModel` read the model's `symmetry`: type `i` of the setting gets
the atom block `i + 1` (`symBlocks`; other types stay in block 0), in the model and in the
spec. `hoist` then turns every maximal literal that holds an atom of a permuted block (a type's
domain, the quorums) into a constant, one per value, because `evalS` refuses such a literal.
`ElabRefinesSym file deps name k := ∃ S, elabRefineSym file deps name k = .ok S ∧
S.model.plain = true ∧ S.spec.plain = true ∧ ClosedRefines S.sm.closed S.sa.closed S.f` and
`ElabSafeSym` are the statements; `elabRefinesSym` and `elabSafeSym` prove them from the check.
`hoist` keeps the model's mode (`Model.cfg`), and a model or spec with a constraint, a step
property or a terminal predicate (M10, `Model.plain`) is rejected, as by `ElabRefines`. They differ from `ElabRefines` and `ElabSafe` in the
numbering of atoms and the constants' names. Like `elab`, `hoist` is a definition: the evidence
that it changes nothing is `scripts/counts.lean` (spock's counts of representatives) and that a
constant the symmetry moves fails `tableOk`. `elabModelSym` takes no used files, as `elabModel`.

**Refinement.** `elabRefine file deps name k` elaborates the model, the `k`-th entry of its
`refines` (its mapping `f`, and the abstract state's model with the `given` constants), and
returns `{model, spec, map}`. `ElabRefines file deps name k := ∃ r, elabRefine … = .ok r ∧
ClosedRefines r.model r.spec r.map ∧ ImagesOk r.model r.spec r.map`, the trees of the file
and of every file it uses in the statement. `ImagesOk` (F0019 S4b): the spec's `init` does not
err, nor its `next` at the image of any reachable state, whichever branch a step matches;
spock checks the same once per distinct image (`Refinement::images`). `elabRefine` accepts a
model with constraints (the spec must be `Model.plain`): `ElabRefines` requires `plain` of the
model and is about the model without them, `ElabRefinesC` is `ConstrainedRefines` and `SimOut`
of the constrained system (without `ImagesOk`), and `pipeline refine` rejects a model with
constraints, as before. `pipeline refdiff` tests `elabRefine` against the IR's refinement entry: the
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
  sampled states, 178,034 comparisons, none inconclusive; 57 s; the same numbers before and
  after M9's sequences, recursion and `checked64`). With the 8 models of `ci/fair`,
  `ci/vacuous` and `ci/overflow` whose trees are exported, 130 of 130; the diff of `doubling`
  includes the state whose step overflows, where both sides err.
- Refinement (`ci/elabdiff.py refines`, `ci/refines_expected.txt`): `elabRefine` accepts and
  `pipeline refine` proves every `refines` line of `ci/refines_expected.txt`: 19 corpus models, 23 entries,
  `gate` `fair`, and the 4 models that declare a symmetry. The 29 agree with the IR's refinement entry
  at every compared state (39,479 comparisons, none inconclusive; 53 s). The two refused
  `gate` models and `phantom`'s `stuck` (not machine closed) print what the file expects;
  `phantom`'s `avoids` refines, by the exact machine-closure test.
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
the plain IR route for elaborated models; a type check in `elabModel`; `Stab` on representatives
for an elaborated model (`verifyStabSym` is not wired to `elabFull`'s `stabs`).

## Models with effects (`Fx*.lean`, `Surface/Tr/Fx.lean` `trFx`)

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
  It has the effect form's mode (`FxModel.cfg`, which `elabFx` sets to `elabCfg` as
  `elabModel` does: checked 64-bit integers and spock's recursion depth, M9), and every
  statement below is under that mode.
- `FAct.den` reads the workload as a `Composed.Prog FxOp Val Unit Unit`, operations
  uninterpreted. `FxModel.emodel` is the `Composed.EModel`; `F.Behavior h t₀` are its
  behaviours bound to a handler `h` over any state type, by `EModel.step`. `hdOf F.cfg F.ops` is the
  model's handler as a `Composed.Handler`.
- `inline_sim` (`FxLink.lean`): if `F.wfB` (decided: each handler action reads only `#h` and
  `#a`, and the workload's expressions and binders avoid the names the substitution adds),
  the evaluation of the substituted action and the runs of the workload under
  `Prog.handle (hdOf F.cfg F.ops)` have the same successors and the same errors.
  `FxModel.behavior_iff`: the behaviours of `F.subst` are exactly `F.Behavior (hdOf F.cfg F.ops) pre`.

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

The link (`FxModel.lean`, `FxVerify.lean`). `F.Conforms R h t₀ := Prog.HSim R h (hdOf F.cfg F.ops) ∧
R t₀ pre`: the model's handler simulates `h` on good outcomes through `R`.

```lean
theorem FxSafe.transfers (hF : FxSafe F) (hc : F.Conforms R h t₀) (hb : F.Behavior h t₀ b) :
    ∀ k, ∀ φ ∈ F.invs, evalM F.cfg .empty (Model.env (b k).1) φ = .ok (.bool true)

theorem FxRefines.transfers (hF : FxRefines F A f) (hc : F.Conforms R h t₀)
    (hb : F.Behavior h t₀ b) (n : Nat) :
    ∃ α, A.FairBehavior α ∧ ∀ k, k ≤ n → evalM F.cfg .empty (Model.env (b k).1) f = .ok (α k)
```

Both use `Composed.EModel.step_sim` (`formal/Composed/Composed/EffectSubst.lean`) and
`behavior_iff`. `FxModel.errFree_subst` adds freedom from errors under `Prog.ESimW`.
`FxSafe.nonvacuous`: the model's handler conforms to itself and has a behaviour.
`notConformsB_sound`: if `FxSafe F` and the workload of `F` over the handler `H` has a replayed
trace to a state where an invariant of `F` is false, then `¬ F.Conforms R (hdOf F.cfg H) pre` for
every `R`.

The commit rule (`FxCommit.lean`). `Strands h A ρ w`: a run of `A` under `h` from `w` performs
an operation and then has no run that finishes. `F.Committed`: `next` does not strand under the
model's handler at any reachable state of `F.subst`. `FAct.strands` decides it per state
(`strands_iff`); `strandedB_sound` refutes it on a replayed trace. spock's rule is syntactic
(`require` after an operation); this one is per handler and per reachable state.

The handle discipline (`Surface/Handles.lean`, F0019 S3c). The effect form reads the
workload over one ambient handle; that is the source's own meaning only if the source uses its
handle linearly (in spock the handle is a value, so a copy keeps the old handler state).
`elabFx` runs `Handles.check` on every action of the state the model reaches and refuses the
model otherwise, so every `ElabSafeFx`/`ElabRefinesFx` theorem has the discipline as a
hypothesis. One live handle: the carrier field, a local an operation or `let` bound it to, or
what `init` made. It is only an operation's receiver (an operation the interface declares;
`elabFx` takes the operations from the interface, not from spock's IR), renamed by `let`, or
put back into the state the action yields; a used name is used up; every path yields a state
that holds the live handle; a state that holds it is read only through its other fields and
its functions, and those functions do not read the carrier or use `self` as a value; only
`init` makes a handle. It follows `formal/Discipline`'s `WT` (opacity, linearity) for one
handle; it is not proved equal to it. The commit rule stays `F.Committed`, per reachable state.

CI (`ci/elabdiff.py discipline`, `ci/discipline_expected.txt`): spock's 135 effect test models
(`spock_types/tests/{effect,typed}_cases`) through `pipeline fxcensus`. Before the check the
effect form accepted 40 models spock refuses and `pipeline fxcheck` proved 31 of them safe. It
now refuses 31 of the 40 (25 of them proved safe before: an operation on a used handle, a
dropped handle, a copied handle or state, a second `new`, a function comparing `self`; and the
undeclared operations and the handle in a tuple). It accepts 9 that spock refuses: 5 commit
cases (decided per state), an action of the state yielding the state and two values, and 3
that name an interface type where no handle moves. No model spock accepts is newly refused.

Not proved, and not claimed:

- That `Handles.check` is `formal/Discipline`'s `WT` on a translation of the source.
- The link is to `formal/Composed`. It does not go through `formal/Discipline`, whose theorems
  are about `EModel.ofIR` of a well-typed, syntactically committed IR; `elabFx`'s output is
  tested against spock's IR (the diff below), not shown to be that translation.
- Liveness under another handler without `Served` ("Liveness across handlers" below); it is
  false (`tokenRingLive_needs_served`).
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

### Liveness across handlers (`FxLive.lean`, F0019 S4c)

Implemented. Purpose: a liveness verdict is about `F.subst`, the model with its own handler;
this states what it gives for a behaviour `b` of the workload under another handler `h`.
Scope: handlers without steps of their own, no constraints, no symmetry.

`FxModel.emodel` has a label `fair i` per fairness action (`FxModel.lean`), and

```lean
theorem FxModel.fair_iff (hw : F.wfB = true) (hf : F.fwfB = true) (i : Nat) (b : Behavior (Val × Val)) :
    (F.emodel.WF (hdOf F.cfg F.ops) id (.fair i) b ↔
        WeakFair (F.subst.Act (F.fairSubst i)) fun k => pairOf (b k)) ∧
      (F.emodel.SF (hdOf F.cfg F.ops) id (.fair i) b ↔
        StrongFair (F.subst.Act (F.fairSubst i)) fun k => pairOf (b k))
```

`F.fwfB` is the link's syntactic check on the fairness actions; `F.wfB` does not include it.

The assumption on the driver, relative to what the model's handler can do (`Q := ModelCan`,
so nothing is asked of `h` beyond `Conforms`):

```lean
def FxModel.Can (F) (R : τ → Val → Prop) (i : Nat) : Val × τ → Prop :=
  F.emodel.ModelCan R (hdOf F.cfg F.ops) id (.fair i)

def FxModel.Served (F) (R) (h : Handler FxOp τ Unit) (v : Val × τ → V) (b) : Prop :=
  ∀ i p, F.fairness[i]? = some p →
    if p.1 = true then F.emodel.SServed h v (F.Can R i) (.fair i) b
    else F.emodel.Served h v (F.Can R i) (.fair i) b

def FxModel.Sees (R : τ → Val → Prop) (v : Val × τ → V) : Prop :=
  ∀ (w w' : Val × τ) (c : Val), R w.2 c → R w'.2 c → w'.1 = w.1 → v w' = v w
```

`Served` reads: if from some point on (weak; infinitely often, strong) the model's handler
could take `fair i`, changing its world, from a world related to the driver's, then the
driver takes a step of `fair i` that its view `v` sees. `Sees R v` makes such a step one the
model cannot match by a stutter; `Prod.fst` qualifies for every `R` (`sees_fst`), and `id`
when `R` determines the model's handler state (`sees_id`).

```lean
structure FxFair (F : FxModel) : Prop where
  fwf : F.fwfB = true
  sub : F.subst.FairSub     -- at reachable states, each step of a fairness action is a `next` step

theorem FxRefines.transfers_fair (hF : FxRefines F A f) (hL : FxFair F) (hc : F.Conforms R h t₀)
    (hv : FxModel.Sees R v) (hb : F.Behavior h t₀ b) (hS : F.Served R h v b) :
    ∃ (α : Behavior Val) (g : Nat → Nat), A.FairBehavior α ∧ StutterMap g ∧
      ∀ n, evalM F.cfg .empty (Model.env (b (g n)).1) f = .ok (α n)

structure FxProps (F : FxModel) : Prop where
  wf : F.wfB = true
  fair : FxFair F
  guarded : ∀ φ ∈ F.props, φ.guarded = true
  holds : ∀ φ ∈ F.props, (φ.fx true).Holds F.subst

theorem FxProps.transfers (hF : FxProps F) (hc : F.Conforms R h t₀) (hv : FxModel.Sees R v)
    (hb : F.Behavior h t₀ b) (hS : F.Served R h v b) : ∀ φ ∈ F.props, φ.SatOn F b
-- φ.SatOn F b := φ.Sat F.subst (fun k => (b k).1) (fun _ => none) true 0
```

How:

- `FxModel.served_subst`: a served behaviour has a fair behaviour of `F.subst` with the same
  workload states up to stuttering (`Leslie.StutterExpands`). It is the instance without
  hidden steps of `Composed`'s `EModel.hidden_served_subst_seg`, whose hypothesis on the views
  was weakened for it (views of two types; a step the driver's view sees is seen by the
  model's). The model's view is the whole world, so that fairness of `fair i` is the fairness
  condition of `F.subst` (`fair_iff`).
- `Temp.sat_stutter`, `Temp.sat_stutterRefines`: `Temp.Sat` does not tell a behaviour from a
  stuttering expansion of it, for a formula whose step predicates all stand under a temporal
  operator (`Temp.guarded`). A step predicate at the top of a formula is not invariant.
- `Temp.fx`, `fx_sat`: a property of the workload's state as a property of `F.subst`'s pairs.
  A step predicate is guarded by a change of the workload's state, so a step of the handler
  alone is a stutter of the property on both sides.
- `verifyFxFairK`, `verifyFxPropsK`/`N` decide `FxFair` and `FxProps` (`checkPropIn` on the
  lifted property); `Surface.ElabRefinesFxFair`, `Surface.ElabPropsFx` state them of a file.
  `elabFx` fills `FxModel.props` from the model's `properties`.

Why `FairSub`: the matched behaviour takes the model's `fair i` where the driver took a step
of `fair i`, and a simulation matches each run on its own, so that step is a `next` step
only if the fairness action is a sub-action of `next`. It is decided per reachable state.

Evidence (`Proofs/ElabFx.lean`, `decide +kernel`, Lean's three axioms):

| Theorem | Statement |
|---|---|
| `tokenRingLive_transfers_fair` | `token_ring.spock` `live`: under every handler conforming to `Lossy`, every behaviour that serves `deliver` maps, up to stuttering, onto a fair behaviour of `ring_spec::main` |
| `tokenRingLive_needs_served` | the negative: under `Lossy` itself, the behaviour that sends the token and then never delivers is not served and maps onto no fair behaviour of the spec (`starvesB_sound`) |
| `tokenRingLive_arrives`, `tokenRingLive_arrives_transfers` | `FxProps` of `live` with the property "no holder leads to one holder", and that property for every served behaviour under a conforming handler; not shown of `lossy`, which lacks the fairness |

Not done:

- No corpus model with effects declares a temporal property: `tokenRingLive_arrives` builds
  its property in Lean from the model's invariant. `ElabPropsFx` is proved of no file, and
  `pipeline` has no command for it. `fxdiff` does not compare `FxModel.props`.
- `Served` is assumed. Nothing here establishes it of a driver, and no finite log refutes it.
- Handlers with hidden steps (`hidden_served_substH` applies when `FxModel` has them),
  liveness under constraints, liveness on symmetry representatives.
- `FxFair` is not part of `FxRefines`; a model whose fairness action is not a sub-action of
  `next` gets the safety part only.

## Non-vacuity checks (`Proofs/Nonvacuity*.lean`)

A positive verdict is vacuous if the model has nothing to check: one reachable state, an
invariant that no state falsifies, a refinement mapping with one value, or a fairness condition
that is never enabled. `Proofs/Nonvacuity.lean` decides, for each of the 45 positive verdicts on
elaborated corpus models (`nonvacSafe`, `nonvacRefine`):

* more than one reachable state (under the constraints);
* every invariant, step property and the terminal predicate is false at some state near the
  reachable set (a one-point mutant or a field crossover of a reachable state, typed or not);
* every fairness action of the model takes a state-changing step at some reachable state;
* for a refinement, the mapping takes at least two values on the reachable states, and every
  fairness condition of the spec is enabled at some image.

The checks are compiled (`native_decide`, 23 s); `scripts/axioms.lean` reads every theorem in
`Pipeline.Proofs.Nonvacuity` from the environment and fails on fewer than 50. Two clauses fail
where noted, and are pinned instead: `allocator_implementation` `three_clients` has 9 of its 43
weak-fairness conditions never enabled (`allocatorDeadFairness`), and `phantom` `avoids`' one
fairness action is never a step of `next`, by design (`phantomAvoids_untaken`).

Negative controls, verdicts that hold but say less than their names suggest:

* The hand-written token ring (`tokenRing33` ... `tokenRing66`, and the IR variants): `init` is
  every typed state and `some_token` holds of every map (`someToken3_tautology`), so `Safe` says
  only that `next` keeps the counters in range. A ring whose `next` jumps to any configuration
  is `Safe` too (`havoc33_safe`, and `havocSix_safe` for the elaborated `six`) and fails the
  liveness check (`havoc33_notStab`). The liveness theorems are the content.
* `token_ring.spock` `lossy`: a lost send is a self-loop after substitution, so the model has
  `bag`'s states and state-changing steps (`lossy_eq_bag`). `tokenRingLossy` and the `live`
  refinement over `Lossy` exercise no loss.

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
| `gaussIR` : `Safe (gauss SpockIR.maxDepth)` (`verifyIR`, and `verifyIR = verifyK`); `gaussFour`; `gaussShallow_unsafe` (depth 3 errs); `verifyIR` false at depths 3 and 4 | a counter whose invariant calls a recursive function (`Proofs/Mode`) | 4 | kernel | 20 s for `Proofs/Mode` |
| `wideMath` : `Safe (wide .math)`; `wideChecked_unsafe` : `¬ Safe (wide .checked64)`; `overflowDoubling` : `OfElab Gen.overflow "doubling" (¬ Safe ·)`; `overflowBounded` : `ElabSafe Gen.overflow "bounded"` | a counter doubled past `i64`, by hand and from `ci/overflow/overflow.spock` (spock: `integer overflow`, and `ok`) | | kernel | |
| `overflowBelowLeast`, `overflowPartialSums`, `overflowSetSizes` : `ElabSafe Gen.overflow` of `"below_least"`, `"partial_sums"`, `"set_sizes"` | `0..n` at the least 64-bit integer, a sum whose partial sums fit only in the order of the values, and `len`, `subsets`, `flatten`, `maps` as operations of the core (spock: `ok` on each) | | kernel | |
| `Elab.paxosThreeBallots` (`Proofs/Big`) | `paxos.spock` `three_ballots` | 185,369 | `native_decide` | |
| `paxosOneSym` (spock's `one_acceptor` with its `symmetry = [Acceptor, Value]`), `lostUpdateOneSym`; `lostUpdateTwoSym_rejected`, `lostUpdateTwoSym_unsafe` | on representatives | 25 of 25, 3 of 3 | kernel | 110 s for `Proofs/Sym` |
| `lostBound3` (lost update, three processes, `x ≤ 3`) | on representatives, 6 renamings | 22 of 84 | kernel | |
| `symCx_rejected` (with `symCx_unsafe`, `symCx_exhaustive`), `hintOutside_rejected`, `constNotFixed_rejected`, `namedAtom_rejected`; `junkHint_identity`, `junkHint_harmless` | negative tests under symmetry | | kernel | |
| `paxosThreeSym` (`three_acceptors` with `symmetry = [Acceptor, Value]`) | on representatives, 12 renamings | 443 of 3,921 | `native_decide` | 3.6 s; 10 s for `Proofs/SymNative` |
| `paxosLopsided_rejected` (quorums `{a1,a2}`, `{a1,a3}`) | a constant the group moves | | `native_decide` | |
| `paxosThreeBallotsSym` (`Proofs/Big`, not in default build) | on representatives, 12 renamings | 17,153 of 185,369 | `native_decide` | 2m40s, and as long again for the count |
| `lostLive3_stab` (`◇□ all done`), `lostLive3_leads`; `lostLive3_false_rejected`, `passCycle_rejected` (a cycle `s → π s` outside `P`), `namedRank_rejected` (a rank that is not orbit-invariant); `pass_held` | lost update with 3 processes and `WF(next)`; a token passed between 2 processes | 22 of 84 | kernel | |
| `lostFlag3` : `ClosedRefines`; `lostFlagUnfair_rejected`, `lostFlagWrongMap_rejected`, `lostFlagNoStep_rejected`; `passFlag_fair`, `passFlagCycle_rejected` | refinement on representatives, weak fairness on both sides | 22 of 84; 2 | kernel | |
| `lostUpdateTwoSym_violation`, `lostUpdateTwoSym_unsafe`, `lostUpdateThreeSym_unsafe` (`findViolationSym`, then `replay`); `symCx_inconclusive` | lost update, 2 and 3 processes | 8 of 13 searched, trace of 5 | kernel | in `Proofs/Sym` |
| `ElabRefineSym.paxosOneAcceptorVoting` : `ElabRefinesSym`; `ElabRefineSym.paxosOneAcceptorSafe` : `ElabSafeSym`; `ElabRefineSym.paxosIdentity_rejected` | `paxos.spock` `one_acceptor` with its declared symmetry | 25 of 25 | kernel | 134 s for `Proofs/ElabRefineSym` |
| `ElabRefineSymNative.votingThreeAcceptorsConsensus`, `.germanControlCmp`, `.germanDataControl` : `ElabRefinesSym`; `.votingThreeAcceptorsSafe`; `.germanDataIdentity_rejected`, `.votingSpecStronger_rejected` | `voting.spock` `three_acceptors`, `german_control.spock` and `german_data.spock` `two_nodes`, each with its declared symmetry | 77 of 599, 735 of 1,461, 852 of 3,390 (spock's counts) | `native_decide` | 15 s for `Proofs/ElabRefineSymNative` |
| `flip_refines`, `flip_refines_strong` : `Safe M ∧ Refines M A f`; 4 negative examples (`fire` weakly fair, `toggle`'s fairness dropped, wrong mapping, and the safety half of the first passing) | a 4-state model that needs `SF`, against `WF(finish)` and `SF(finish)` | 4 | kernel | 3 s for `Proofs/Refine` |
| `ElabRefine.incrementLockedAbstract`, `ElabRefine.incrementLockedRacy`, `ElabRefine.petersonLock`, `ElabRefine.paxosOneAcceptorVoting` : `ElabRefines file deps model k`; 3 negative examples (mappings exchanged, spec with `WF(next)`, undeclared entry) | `increment_locked.spock` `two_threads` (both entries), `peterson.spock` `two_procs`, `paxos.spock` `one_acceptor` | 9, 9, 42, 25 | kernel | 42 s for `Proofs/ElabRefine` |
| `ElabRefine.incrementSeqAbstract`, `ElabRefine.incrementSeqRacy`, `ElabRefine.lockHsLock`, `ElabRefine.lockHsPeterson`, `ElabRefine.effectsTokenRingLive` (`WF` to `WF`), `ElabRefine.gateFair` (weak and strong on both sides) | `increment_seq.spock` `seq_threads` (both entries), `lock_hs.spock` `two_procs` (both), `examples/effects/token_ring.spock` `live`, `ci/fair/gate.spock` `fair` | 9, 9, 28, 28, 6, 12 | kernel | |
| `ElabFx.tokenRingBag`, `ElabFx.tokenRingFifo`, `ElabFx.tokenRingLossy`, `ElabFx.tokenRingLiveSafe` : `ElabSafeFx file model`; `ElabFx.tokenRingLive` : `ElabRefinesFx file deps "live" 0`; `ElabFx.tokenRingBag_transfers` (the link on `bag`) | `examples/effects/token_ring.spock` in the effect form, each with its own handler | 6 each | kernel | 19 s for `Proofs/ElabFx` |
| `ElabFx.dupUnsafe` : `OfElabFx file "dup" (¬ Safe ·.subst)`, `ElabFx.dupNotConforming` (`Dup` conforms to `Bag` under no relation); `dup_refines` not verified; `sink` safe, refining without the spec's fairness, not verified with it; `ElabFx.strictBag` : `ElabSafeFx`, `ElabFx.strictLossyStrands` : `OfElabFx file "strict_lossy" (fun F => Safe F.subst ∧ ¬ F.Committed)` | negative tests for effects: `ci/effects/ring_mutants.spock`, `ci/effects/ring_strict.spock` | 15, 15, 2, 6, 6 | kernel | |
| `ElabRefine.phantomToggles`; `ElabRefine.phantomStuck_vacuous` (`Refines` holds: no fair behaviour), `ElabRefine.phantomStuck_rejected`; `ElabRefine.phantomAvoids` (machine closed by the exact test, not by the sub-action condition); `gate` `starved` and `held` not shown | `ci/vacuous/phantom.spock`, `ci/fair/gate.spock` | 2, 1, 12, 12, 2 | kernel | |
| `ElabRefine.ewd840Sync` (`WF` to `WF`), `ElabRefine.pcrProductStages` (4 `WF` to 4 `WF`), `ElabRefine.pcrStagesClean` | `ewd840.spock` `ring_of_3`, `pcr_product.spock` `five`, `pcr_stages.spock` `five` | 302, 305, 83 | `native_decide` | 43 s for `Proofs/ElabRefineNative` |
| `ElabRefine.writeThroughCacheInternal`, `ElabRefine.writeThroughCacheLive` and `ElabRefine.writeThroughCacheLiveEach` (3 `WF` and 2 `SF` of the model; the corpus' strong-fairness refinement), `ElabRefine.schedulingAllocatorSimple`, `ElabRefine.allocatorImplementationScheduling` (43 conditions), `ElabRefine.tlcmcReachability`, `ElabRefine.voteProofConsensus`, `ElabRefine.parReachReachable` | `write_through_cache.spock` `two_procs` and `live` (both entries), `scheduling_allocator.spock` `refinement`, `allocator_implementation.spock` `three_clients`, `tlcmc.spock` `graph_7`, `vote_proof.spock` `three_acceptors`, `par_reach.spock` `mc` | 5,196 (three times), 1,690, 17,701, 2,590, 6,962, 393 | `native_decide` | |
| `ElabRefine.paxosThreeAcceptorsVoting`, `ElabRefine.votingThreeBallotsConsensus`, `ElabRefine.voucherIssueLifeCycle`, `ElabRefine.barriersSixBarrier` | `paxos.spock` `three_acceptors`, `voting.spock` `three_ballots`, `voucher_transaction.spock` `issue`, `barriers.spock` `six` | 3,921, 6,752, 4,199, 29,279 | `native_decide` | |
| `ElabRefine.votingThreeAcceptorsConsensus`, `ElabRefine.germanControlCmp`, `ElabRefine.germanDataControl` (models with a symmetry, without reduction) | `voting.spock` `three_acceptors`, `german_control.spock` and `german_data.spock` `two_nodes` | 599, 1,461, 3,390 | `native_decide` | |
| `ElabRefine.ewd840Unfair_rejected` (with `ewd840Unfair_safe`), `ElabRefine.pcrProductDropped_rejected`, `ElabRefine.pcrProductStrong`, `ElabRefine.paxosIdentity_rejected`, `ElabRefine.paxosSpecStronger_rejected`, `ElabRefine.writeThroughCacheWeak_rejected` (its two `SF` weakened), `ElabRefine.writeThroughCacheDropped_rejected`, `ElabRefine.ewd840Phantom_rejected` (a fairness action outside `next`) | negative tests: fairness dropped or weakened, wrong mapping, a spec liveness the model violates, a model that is not machine closed by the sub-action rule | | `native_decide` | |
| `tokenRingStab33IR`, `tokenRingLeads33IR` : the statements of `tokenRingStab33`, `tokenRingLeads33`; `flipRefinesIR`, `flipRefinesStrongIR` : `ClosedRefines`; 6 negative theorems (`tokenRingMutantStab_ir`, `tokenRingFalseStab_ir`, `tokenRingFalseLeads_ir`, `flipWeak_rejected_ir`, `flipDropped_rejected_ir`, `flipWrongMap_rejected_ir`) | liveness and refinement through the IR: token ring 3x3, the 4-state model that needs `SF` | 27, 4 | kernel | 73 s for `Proofs/IRLive` |
| `tokenRingStab55IR`; `Elab.tokenRingSixStabIR` : `ElabStab Gen.tokenRing "six" "stab"` | `◇□unique_token` through the IR | 3,125, 46,656 | `native_decide` | 114 s for `Proofs/IRLiveNative` |
| `ElabRefine.incrementLockedAbstractIR`, `…RacyIR`, `petersonLockIR`, `lockHsLockIR`, `lockHsPetersonIR`, `incrementSeqAbstractIR`, `incrementSeqRacyIR`, `effectsTokenRingLiveIR`, `gateFairIR`, `paxosOneAcceptorVotingIR` : `ElabRefines`, as their namesakes without `IR` | refinement through the IR, from the syntax tree | 9, 9, 42, 28, 28, 9, 9, 6, 12, 25 | kernel | 199 s for `Proofs/ElabRefineIR`, about 6 GB |
| `ElabRefine.incrementLockedWrongMap_rejectedIR`, `gateStarved_rejectedIR`, `gateHeld_rejectedIR`, `effectsTokenRingUnfair_rejectedIR`, `phantom_ir` | negative tests through the IR: wrong mapping, fairness weakened, fairness dropped (twice), a fairness action outside `next` | | kernel | |
| `ElabRefine.ewd840SyncIR`, `parReachReachableIR`, `pcrProductStagesIR`, `pcrStagesCleanIR`, `paxosThreeAcceptorsVotingIR`, `votingThreeBallotsConsensusIR`, `voteProofConsensusIR` (frames of 1,024 locals), `voucherIssueLifeCycleIR`, `barriersSixBarrierIR`, `votingThreeAcceptorsConsensusIR`, `germanControlCmpIR`, `germanDataControlIR` : `ElabRefinesAgree file deps model k frame fuel` (both routes answer the same, and `ClosedRefines` holds) | refinement through the IR and on Typed TLA values in one run | 302, 393, 305, 83, 3,921, 6,752, 6,962, 4,199, 29,279, 599, 1,461, 3,390 | `native_decide` | 145 s for `Proofs/ElabRefineIRNative` |
| `ElabRefine.tlcmcReachabilityIR`, `schedulingAllocatorSimpleIR`, `allocatorImplementationSchedulingIR`, `writeThroughCacheInternalIR`, `writeThroughCacheLiveIR`, `writeThroughCacheLiveEachIR`, `voteProofConsensusIR32` (the default frame) : `ElabRefinesAgree` | the models the lowering refused while recursion was unrolled (`…_tooLarge`, `voteProof_frame` before plan M9), through the IR | 2,590, 1,690, 17,701, 5,196, 5,196, 5,196, 6,962 | `native_decide` | |
| `ElabRefine.ewd840Unfair_rejectedIR`, `pcrProductDropped_rejectedIR`, `paxosIdentity_rejectedIR`, `paxosSpecStronger_rejectedIR`, `ewd840Phantom_rejectedIR` | negative tests through the IR | | `native_decide` | |
| `tokenRingMutant_notStab` : `¬ Stab tokenRingMutant unique_token`; `tokenRing33_notStabZero` (`◇□(c[0] = 0)`); `tokenRing33_notLeads` (`unique_token ~> ¬unique_token`); 4 negative examples | token ring 3x3 and its mutant; lasso: cycle of 9 states | 27 | kernel | 24 s for `Proofs/Lasso` |
| `flip_weakFire_notRefines` (the lasso written out), `flip_noToggle_notRefines`, `flip_wrongMap_notRefines` : `¬ Refines M A f`; 5 negative examples | the flip model's three mutants | 4 | kernel | |
| `tokenRingMutant55_notStab`, `tokenRing55_notLeads` | token ring 5x5 and its mutant | 3,125 | `native_decide` | 10 s for `Proofs/LassoNative` |
| `ElabLasso.tokenRingBumped_notStab` : `ElabNotStab Gen.tokenRingBump "bumped" "stab"`; `ElabLasso.tokenRingThree_stab` : `ElabStab` (the control) | `ci/live/token_ring_bump.spock` `bumped`, `three`; spock reports `stab` violated with a lasso of 9 states | 27 | kernel | 26 s for `Proofs/ElabLasso` |
| `ElabLasso.gateStarved_notRefines`, `ElabLasso.gateHeld_notRefines` : `ElabNotRefines file deps model k` | `ci/fair/gate.spock` `starved` (`take` weakly fair), `held` (`unlock` not fair) | 12, 12 | kernel | |
| `ElabLasso.ewd840Unfair_notRefines`, `ElabLasso.pcrProductDropped_notRefines`, `ElabLasso.writeThroughCacheWeak_notRefines` (its two `SF` weakened), `ElabLasso.writeThroughCacheDropped_notRefines`, `ElabLasso.paxosSpecStronger_notRefines` : `OfElabRefine … (¬ Refines (mutant) …)`; 3 negative examples | the fairness mutants `Proofs/ElabRefineNative` shows rejected, refuted | 302, 305, 5,196, 5,196, 3,921 | `native_decide` | 64 s for `Proofs/ElabLassoNative` |

`spock check` reports 443 distinct states and 2,682 generated for `three_acceptors` with
`symmetry = [Acceptor, Value]` added to the model, and 17,153 distinct for `three_ballots`;
`scripts/counts.lean` checks the first two numbers and `Proofs/Big` the third.
The kernel does not finish Paxos with two acceptors through the IR, with or without symmetry
(over 9 GB); those runs are compiled.

`Proofs/IR` and `Proofs/IRNative` also check `verifyIR M = verifyK M` (token ring 3x3, Paxos
one_acceptor, lost update with one and two transactions) and `verifyIR M = verifyN M` (Paxos
three_acceptors). For liveness and refinement: `verifyStabIR = verifyStabK` (token ring 3x3),
`verifyRefineIR = verifyRefineK` (the 4-state model, `increment_locked`, the effect token ring,
`gate` `fair`), and `verifyRefineIR = verifyRefineN` on the 12 models of `Proofs/ElabRefineIRNative`,
as the first conjunct of `ElabRefinesAgree`.

Of the 19 corpus models of `ci/refines_expected.txt` (23 refinements, some models having two specs), 14
(17 refinements) are proved through the IR, with `gate` `fair` and the 4 that declare a symmetry.
The lowering's size bound refuses 5 models (6 refinements): `tlcmc` `graph_7`,
`scheduling_allocator` `refinement`, `allocator_implementation` `three_clients`, and
`write_through_cache` `two_procs` and `live`. The corpus' one refinement under strong fairness
is among the refused, so strong fairness through the IR is shown on `gate` `fair` and the
4-state model only.

Negative tests in `Proofs/Kernel`: a token ring where node 0 may create a token at any time is safe
but its `◇□unique_token` is rejected; `◇□(c[0] = 0)` and `unique_token ~> ¬unique_token` are rejected.
`Proofs/Lasso` refutes all three.

`native_decide` trusts the Lean compiler and adds one axiom per theorem
(`<thm>._native.native_decide.ax_1_1`). `scripts/axioms.lean` fails on any other axiom; `scripts/axioms_nightly.lean` does the same for
`Proofs.Big`, the generated `Proofs/Gen` modules and `Proofs.Nightly` (the IR-route duplicates:
`IRLive`, `IRLiveNative`, `ElabRefineIRNative`), which only `pipeline.yml` builds.
`precompileModules = true` makes the compiled verdicts run natively, not interpreted.

`lake env lean --run scripts/counts.lean SPOCK_COUNTS.jsonl` checks that the hand translations
and the elaborated models produce `spock check`'s distinct and generated counts, without
symmetry and on representatives. spock's counts come from the in-tree binary in the same CI
run (`ci/counts_spock.py`), not from the file. Matching counts are weak evidence: they missed
9 of 13 invariant mutants of the hand translations, and miss 104 of the 174 source mutants the
diff kills.

`pipeline verdict AST MODEL` gives the safety verdict of an elaborated model: `safe` when
`checkTreeC` passes on the searched states (`SafeC` by `checkTreeC_sound`), with their count,
the transitions generated and the depth; `unsafe` when `refuteCB` replays a run to a failing
state (`¬ SafeC` by `refuteCB_sound`) or an initial check fails. A stateful model with no
initial state inside the constraints gets `empty_init` (exit 150) after those initial checks.
Assumptions-only models get `no_states`. An inconclusive search gives `unknown`. `ci/elabdiff.py verdicts`
(`.github/workflows/verdicts.yml`) compares it with `spock check --json`, plain and with
`--reduce`, on every corpus model `elabModel` accepts. The search behind the counts is
untrusted; the verdicts are not.

Plan: `docs/F0018-verified-pipeline-plan.md`.
