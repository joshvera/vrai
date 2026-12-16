# F0013 - Composed semantics in Lean: a monadic step layer under a temporal layer

- Feature Name: `composed_semantics`
- Status: Draft (fork: joshvera/spock `test-generation`). A fork RFD, not proposed upstream.
- Author: Josh Vera
- Start Date: 2026-12-08
- Builds on: [RFD0001](RFD0001-language-and-ir.md), [RFD0006](RFD0006-liveness.md),
  [RFD0009](RFD0009-contracts-symbolic-and-proofs.md), `formal/TypedTLA`
- Code: `formal/Composed` (this repository)

## Summary

A Lean definition of the language Spock models are written in: a step layer and a temporal
layer, with a proved bridge between them.

- **Step layer.** An action is a program `Act σ ε α` with three constructors: an atomic step,
  sequencing, and a loop. State access, failure, guards and nondeterministic choice over a
  list or over any predicate are atomic steps. User effects (`Net`, `Disk`, `Clock`) are
  handlers that desugar to them. Two inductive predicates are its semantics: `Run` (a finite
  run ends in an outcome) and `Halts` (termination). The weakest preconditions `wlp`, `wp`
  and `wpA` are defined from them, and theorems say they can be computed from the syntax.
  The executable `eval` is defined on the syntax, and `eval_lists` relates it to `Run` and
  `Halts`. Nothing yet connects `eval` to the Rust engine; translation validation is to.
- **Bridge.** `toTransition x s s'` holds when some run of `x` from `s` ends well in `s'`. A
  Hoare triple about the program is a fact about that relation.
- **Temporal layer.** `Next` is the union of the actions' relations. Behaviours, `□`, `◇`,
  `~>`, `WF` and `SF` are Typed TLA's (`formal/TypedTLA/Temporal.lean`), and Lentil's
  operators (Veil's temporal layer) are related to them.

The same core models three existing semantics, each by a theorem: Typed TLA's `evalAction`
(exact), Velvet's demonic `NonDetT` (sound; exact for partial correctness and for loop-free
programs) and Veil's `VeilM` (exact). The proofs in `formal/Composed` use transcriptions
cited by file, line and commit. The packages in `formal/Interop` import the pinned upstream
libraries and relate their definitions to those transcriptions. See Embeddings.

Why: Spock targets arbitrary implementation languages through drivers, so the model language is
the stable base. Its meaning should be one definition with executable, relational and
proof-theoretic readings that are proved to agree, not three definitions kept equal by hand
(today: `Actions.lean`, the Rust engine, and `spock_smt`'s hand-written obligations).

## Scope

`formal/Composed` has zero Mathlib, declares no axiom, has a path dependency on `formal/TypedTLA`,
and uses Lean 4.37.0. CI builds it and fails on a `sorry` anywhere in the package. It checks axioms
only for the theorems listed under `#print axioms` in `Composed.lean`, and fails if one of
those depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Every theorem
this note names under "proved" is built by CI; the ones in that list are also axiom-checked.
It contains:

- `Act.lean`: the step language with loops and choice, `Run`, `Halts`, the weakest
  preconditions with their rules, and `eval`.
- `System.lean`: specs, `Next`, `ErrFree`, `Deadlocked`, the inductive-invariant rule.
- `TypedTLA.lean`, `Velvet.lean`, `Veil.lean`: the embeddings.
- `Lentil.lean`, `Stutter.lean`: Lentil's operators against Typed TLA's, and how blocked and
  divergent steps meet stuttering.
- `LentilTLA.lean`: TLA's `[A]_v`, `⟨A⟩_v`, `WF_v` and `SF_v` written in Lentil, a
  stutter-closed spec, and refinement.
- `Examples/Net.lean`: a user effect, a safety property by per-action triples, and a leads-to
  property under weak fairness.

Next, in order:

1. Done: `Lawful.lean` and `SemWP.lean`. `Act.Equiv` (same `Run`, same `Halts`) is a
   congruence for `bind` and `loop`; the monad laws and `loop k a ≈ k a >>= again k` hold up
   to it; `Sem σ ε α` is the quotient, a `LawfulMonad` on which the loop's fixpoint equation
   (`loop_unfold`) is an equation. Every `wpD` reading lifts (`wpD_mk`, …), and `Equiv` is
   exactly `wpD`-extensionality for all `D` (`equiv_iff_wpD`); total correctness alone is not
   injective (`wp_not_injective`). Instances: `Std.Do.WPMonad` at the post shape of
   `EStateM ε σ` reading `wp = wpD False` (`wp_apply_mk`, `triple_iff`), the same on the
   synonym `Partial σ ε` reading `wlp` (`Partial.wp_apply`), and
   `Std.WP.WPMonad (Sem σ ε) (σ → Prop) (ε → σ → Prop)` reading `wp` (`stdWP_wp_iff`). The
   `Std.WP` lattice is core's `EStateM` one, not Velvet's (`Unit → Prop` errors, `wp E` =
   `wpD E`); it matches Velvet's `E = False` mode only. `Examples/LawfulCounter*.lean` run
   `mvcgen` and `vcgen` on a program with state, failure and choice. Loops are not `ForIn`,
   so the VC generators stop at `Sem.loop`; use `Sem.wlp_loop_inv` and `Sem.wpD_loop_var`.
   `eval` does not descend to `Sem` (a choice over a predicate is equivalent to a list with
   the same members), so translation validation stays on `Act`. Open: leastness of the loop
   on `Sem`, a refinement preorder with `Equiv` as its kernel, `Conjunctive`/`Frame`
   instances for `Std.WP`.
2. Done. The three Interop packages build on Lean 4.37.0. They check the transcriptions
   against Velvet `7bf27574`, Veil `b14c7a61` with Loom `1251ec43`, and Lentil `08229d58`.
   Both the standalone Lentil package and Veil use the same Lentil revision.
3. Translation validation of the Rust engine: diff `eval` on a model against `spock check`'s
   successor sets (milestone from the composable-algebras review: >=40/195 corpus models fit,
   kill if <20 by day 5).

## Step layer

```lean
inductive Dom (τ : Type) | list (xs : List τ) | pred (p : τ → Prop)
inductive Out (σ ε α : Type) | ok (a : α) (s : σ) | err (e : ε) (s : σ)

inductive Act (σ ε : Type) : Type → Type 1
  | step (f : σ → Dom (Out σ ε α)) : Act σ ε α                -- atomic: any outcome in f s
  | bind (x : Act σ ε α) (f : α → Act σ ε β) : Act σ ε β
  | loop (k : α → Act σ ε (α ⊕ β)) (a : α) : Act σ ε β          -- .inl a': again; .inr b: done
```

`pure`, `get`, `set`, `modify` and `fail` are deterministic steps. `pick d` chooses any
candidate of `d : Dom α`: an element of a list, or a value that satisfies a predicate (Velvet's
`pickSuchThat`). `assume c` is `pick` over `[()]` or `[]`. `loop` is Kleisli iteration (the
interaction trees' `iter`); `while`, `break` and `return` desugar to it.

The semantics is two inductive predicates, one rule per constructor (two for `bind`):

```lean
Run   : Act σ ε α → σ → Out σ ε α → Prop     -- some finite run of x from s ends in o
Halts : Act σ ε α → σ → Prop                 -- x terminates from s: no run is infinite
```

A loop is its unfolding in both: `Run (loop k a) s o` iff `Run (bind (k a) (again k)) s o`.
There are two outcomes, and three ways not to return are kept apart without a third:

- **Error.** `fail e` has the outcome `err e s`, which keeps the state it was raised in.
  Reaching it is a safety violation, as an error is in Typed TLA and an `assert` is in Veil.
- **Blocked.** A choice with no candidate (a disabled guard, the miracle) has no outcome and
  halts. It needs no rule.
- **Divergence.** `Diverges x s := ¬ Halts x s`. `Halts` is inductive (well-founded), not "some
  fuel suffices": with a choice over an infinite type the two differ. "Some run is infinite"
  is the reading of `Diverges`, not a theorem: infinite runs are not defined.

### Readings

| Reading | Definition | `fail e` | blocked | divergence |
|---|---|---|---|---|
| `wlp x Q E s` | `∀ o, Run x s o → post Q E o` | `E e` | true | true |
| `wpD D x Q E s` | `(D ∨ Halts x s) ∧ wlp x Q E s` | `E e` | true | `D` |
| `wp x Q E s` | `wpD False x Q E s` | `E e` | true | false |
| `wpA x Q E s` | `∃ o, Run x s o ∧ post Q E o` | `E e` | false | false |
| `eval n x s` | list of `Option (Out σ ε α)`, loop fuel `n` | listed | lists nothing | `none` |

`wpD` is the demonic precondition with a postcondition `D` for divergence. `wpD True` is `wlp`
(`wpD_true`), `wp` is `wpD False`, which is `Halts x s ∧ wlp x Q E s` (`wp_iff`), and
classically the first conjunct is `Diverges x s → D` (`wpD_iff`). Its rules are proved once,
for any `D`. Loom's partial and total algebras of `DivM` and Velvet's `div_pre` are this
parameter, so both embeddings are stated with it.

In `eval`, `none` marks a search that gave up. It stands for divergence, and also for a loop
that needs more fuel than `n` and for any choice over a predicate, which is never enumerated.

Proved (`Act.lean`); none of the proof rules mentions fuel:

- `wlp_bind`, `wpD_bind`, `wpA_bind`, and the rules for each atomic step.
- `wpD_loop`: the fixpoint equation of a loop.
- `wlp_loop_inv`: one invariant per loop, for partial correctness. `wpD_loop_var`: the same
  with a measure in `Nat` on the loop variable and the state; at `D = False`, total
  correctness. Both rules are sound. Neither is claimed complete, and `wpD_loop_var` is not:
  `Velvet.loop_var_incomplete` is a loop that halts and has no such measure.
- `diverges_loop`: a loop diverges from a recurrent set.
- `wlp_iff_not_wpA`: demonic and angelic preconditions are dual.
- `eval_lists`: for any fuel, every `some o` in `eval n x s` is an outcome of `Run`; if the
  list has no `none`, then `x` halts and the list is exactly the outcomes of `Run`
  (`eval_sound`, `halts_of_eval`, `eval_exact`). So `wp_iff_eval`: after such a search, `wp` is
  a check of the listed outcomes. This is the statement translation validation needs.
- `eval_mono`: more fuel never loses an outcome. `eval_complete`: every outcome of a program
  whose atomic steps are all lists (`Listed`) is found with some fuel.
  `eval_incomplete_pred`: `Listed` is needed; a choice over a predicate has an outcome that
  no amount of fuel finds.

Where `eval` applies. `wp_iff_eval` needs a list without `none`, and `eval_complete` needs
`Listed`. The image of a Typed TLA action is `Listed` (`listed_ofAction`). The images of
Velvet and Veil programs are not: `pickCont` becomes `pickOrFail p` or `pick (.pred p)`, where
`eval` returns `none`. `Finite.lean` closes this for picks with finitely many witnesses:

- `EvalFuel.lean`: `eval_stable` (once no search gives up, more fuel gives the same list) and
  `halts_iff_eval`: for `Listed` programs, `Halts x s ↔ ∃ n, none ∉ eval n x s` (induction on
  `Halts`; finite branching). Hence `run_iff_exists_eval`, `wp_iff_exists_eval`,
  `wpA_iff_eval`, `toTransition_iff_eval`; `eval_noLoop`: a loop-free listed program never
  gives up, at any fuel.
- `Act.Equiv x y` (`Lawful.lean`: same `Run` and same `Halts` from every state) transfers every
  reading and is a congruence for `bind` and `loop`; `Same.lean` adds `Equiv.step` and
  `Equiv.pick` (same candidates, equivalent step); `same_pick_ofPred`: a decidable predicate
  choice over an `Enum` type is the same program as the list choice of its witnesses.
- `Finite.lean`: `Enum` (Unit, Bool, Fin, Option, products, sums, Empty, subtypes, functions);
  a `Listing x` witness lists each `pickCont`'s witnesses; `ofVelvetL`/`ofVeilL` use list
  choice and are `Equiv` to `ofVelvet`/`ofVeil`, and `Listed`. So `eval` characterises the
  original images (`run_ofVelvet_iff_eval`, `wp_ofVelvet_iff_eval`, `run_ofVeil_iff_eval`,
  `wpD_ofVeil_iff_eval`), and `Decidable` instances decide Veil's readings and loop-free
  Velvet `wp` (examples by `decide`, including a pick over `Fin 2 → Bool`). Velvet with loops
  is semi-decided: `wp False` implies a finished search (`wp_false_eval`), not conversely,
  because Velvet's loop rule is incomplete at `E = False`.
- A pick with infinitely many witnesses has no listing (`no_listing_pickThenCount`), and
  `eval` gives up on its image at every fuel (`eval_pickThenCount`).

- `DecideGraph.lean`, `DecideSearch.lean`, `Decide.lean`, `DecideVelvet.lean`,
  `DecideScale.lean`: when every loop reaches finitely many configurations
  `(loop variable, state)`, no fuel is needed. Implemented and proved:
  - The hypothesis is finite reach, not a finite type. A witness `Act.Finitary x` (data over
    the program, like `Listing`) holds `Listed` at each step and, at each loop, `DecidableEq` on
    its variable type and an `Act.Bound`: a list of the configurations reachable from each
    start state, with a proof. `Bound.enum` gives it for `Enum` types with no proof owed;
    `Bound.closed` takes a list closed under one round, over types of any size. The state type
    needs only `DecidableEq`.
  - `Finitary` owes its bounds from every start state. `Act.FinitaryOn P x` (`FinitaryAt x s`
    for one start) owes them only for what a run from a state in `P` meets; the search is
    defined once on it (`evalFOn`), `evalFOn_exact` and the `evalFinOn` theorems are proved for
    it, and the `evalF` theorems are the case `Finitary.on`. `Examples/DecideFrom.lean`:
    `while s ≠ 0 do s := s + 1` has no `Finitary`, is decided from `0`, and has no witness
    covering a start `n + 1`, from which it diverges with infinite reach.
  - Evaluator-free: `run_loop_iff_reach` (the outcomes of a loop are the exits of its
    reachable configurations) and `diverges_loop_iff_lasso` (given a list of the reachable
    configurations, `(loop k a).Diverges s ↔ ∃ c` reachable from `(a, s)` with
    `(k c.1).Diverges c.2 ∨ Plus k c c`: the body diverges there, or `c` is on a cycle).
  - The search `evalGraph` of a loop is a graph search with a visited set: a worklist
    exploration that evaluates the body once at each reachable configuration, then Kahn-style
    peeling of the configurations whose successors all halt, to a fixpoint. The loop halts iff
    no body evaluation gives up and the start is peeled. For `N` reachable configurations with
    at most `d` listed results: `N` body evaluations, `O(N² · d)` comparisons to explore and
    for each peeling pass, at most `N + 1` passes. It replaces an unfolding to depth `|α × σ|`
    that was exponential (`2 ^ 16` leaves for 17 loop values with two branches a round).
  - `evalF` is `eval` with `evalGraph` at each loop, and `evalF_exact` proves it against `Run`
    and `Halts`: `x.Run s o ↔ some o ∈ evalF w s` (also when `x` diverges) and
    `x.Halts s ↔ none ∉ evalF w s`. `evalFin` returns `none` iff `x` diverges and otherwise a
    list of exactly the outcomes; `wp_iff_evalFin` is
    `x.wp Q E s ↔ ∃ l, evalFin w s = some l ∧ ∀ o ∈ l, o.post Q E`. `Halts`, `Diverges`, `wlp`,
    `wpD D`, `wpA` and `toTransition` are decidable from any exact list (`Act.Exact.decHalts`
    and the like), and an exact list transfers along `Act.Equiv` (`Exact.congr`), so the same
    holds for the image `ofVelvet x` of a Velvet program with a `Listing` and its
    `Listing.FinLoops` (`FinLoops.exact`, `wp_ofVelvet_iff_evalFin`).
  - Reading the results: `Diverges` is may-divergence (`¬ Halts`: some run is infinite), so a
    diverging program can still have outcomes, and `evalF` lists them. The outcome list is
    exact as a set and may repeat an outcome.
  - Velvet's own `wp E` is decided at `E = True` and for loop-free programs
    (`FinLoops.decWp`); its `wp False` with loops is not, and is still incomplete for the image
    over a finite state (`wp_false_incomplete_fin`).
  - Examples by `decide`: `halts_tossesF`, `diverges_coinF`, `halts_nested`; `halts_walk16`
    (two branches a round, 17 loop values, `2 ^ 16` runs) and `diverges_round17` (a cycle of
    18); `halts_walk49` and `diverges_round199` (99 and 200 configurations, about 9 s each in
    the kernel); `halts_tosses_decided` for `tosses` over `Nat`, with a hand-proved `Bound`.
  - Limits. A loop variable in `Nat` or `Int` has no `Enum`: the bound and its closure proof
    are written by hand for each such loop, and the search does not find them. A loop that
    reaches infinitely many configurations (`coin` over `Nat`) has no bound and is not decided.
    Sets are lists and the checks run in the kernel, so this serves small models only.
  - Prior art: verified graph search exists, with linear-time algorithms: Lasso (verse-lab,
    Lean 4; SCC and nested-DFS emptiness for finite-reach systems) and CAVA (Isabelle/HOL).
    Neither is used; the contribution here is the proof of a search against `Run` and `Halts`.
  - Veil images have no loop and were already decided at any fuel.

Not proved: that `eval` on a Typed TLA image returns a list without `none` (it is `Listed`,
so this holds with some fuel when the image halts).

### User effects

An effect is a signature `E : Type → Type` and a handler `∀ β, E β → Act σ ε β` written in the
step language (`Examples/Net.lean`). The handler's operations are the driver and trace
boundary: a `Net.send` in the model is what a driver performs or a log line records.

## Bridge to relations

```lean
def toTransition (x : Act σ ε α) (s s' : σ) : Prop := ∃ a, Run x s (.ok a s')
def Errs (x : Act σ ε α) (s : σ) : Prop := ∃ e s', Run x s (.err e s')
```

A run that fails, is blocked or diverges is no transition. Proved:

- `toTransition_iff_wpA`: `toTransition x s s'` iff `wpA x (fun _ t => t = s') ⊥ s`.
- `triple_preserves`: `{P} x {Q | E}` (with `wlp`) gives `∀ s s', P s → toTransition x s s' →
  Q s'`. `triple_noErr`: with `E = ⊥`, no run from `P` fails.
- `enabled_iff_wpA`: enabledness is an angelic precondition.

## Temporal layer

A spec is `init : σ → Prop` and a list of actions. `next s s' := ∃ a ∈ actions, toTransition
a s s'`. Behaviours are those of `Init ∧ □[Next]_v`, in Typed TLA's `Behavior`,
`NextOrStutter` and `Satisfies`; nothing is redefined. Proved (`System.lean`):

- `inv_rule`: if `init ⊆ Inv` and every action satisfies `{Inv} a {Inv | ⊥}` (partial
  correctness), every behaviour satisfies `□ (Inv ∧ ErrFree)`. Errors are a state predicate
  under `□`.
- `isBehavior_stutter`: the spec's behaviours are closed under stuttering equivalence.
- `Deadlocked s := ¬ ∃ s', next s s'`. `□[Next]_v` admits a stutter forever, so deadlock is
  not visible to it and must be asked as a state predicate. It counts self-loops: a state
  whose only step is `s → s` is not deadlocked.
- Fairness is per action: `WF(toTransition a)`. An action whose steps never change the state
  is never `Enabled` (Typed TLA's `Enabled` counts only non-stuttering steps), so fairness on
  it is vacuous.

### Blocked and divergent steps

A blocked or divergent step contributes no pair to `Next`. The other reading adds a stutter
step where an action can diverge: `nextDiv := stutterAt next Divergent`. Proved
(`Stutter.lean`):

- In Typed TLA the two readings give the same behaviours and the same fairness, with no side
  condition: `□[Next]_v` already admits a stutter (`Spec.isBehavior_nextDiv`), and `WF`, `SF`
  and `Enabled` count only non-stuttering steps (`weakFair_stutterAt`, `strongFair_stutterAt`).
  Invariance needs nothing more (`inv_rule`); with total triples it adds that no action
  diverges in a reachable state (`Spec.inv_rule_total`).
- They differ on `Deadlocked`, which is a predicate of `Next` and counts self-loops. A state
  where an action diverges and no action steps is deadlocked over `Next` and has a step over
  `nextDiv` (`Spec.deadlocked_divergent_counterexample`).
- Lentil's `⟨A⟩` and `Enabled A` count stuttering steps. Lentil's `WF(A)` and `SF(A)` are Typed
  TLA's on the non-stuttering steps of `A` (`weak_fairness_iff`, `strong_fairness_iff`), and
  on `A` itself when `A` has no stutter step, `∀ s, ¬ A s s` (`weak_fairness_iff_of_irrefl`,
  `strong_fairness_iff_of_irrefl`).
- Counterexamples when `A` has a stutter step: `weak_fairness_stutter_counterexample`
  (`A := ⊤` on a constant behaviour), and `weak_fairness_divStutter_counterexample`: reading
  a divergent step as a stutter makes Lentil's weak fairness hold where it failed, and leaves
  Typed TLA's unchanged.
- Veil's behaviours are `⌜Init⌝ ∧ □⟨NextStep⟩ ∧ □⌜Invariants⌝`, with no stutter
  (`Veil/Frontend/DSL/Module/Elaborators/Temporal.lean:75` at b1128cc5). `Spec.IsExec` is the
  first two conjuncts. Dropping `□⌜Invariants⌝` is harmless for what follows: it only removes
  executions. Executions are behaviours (`Spec.isExec_isBehavior`), so safety transfers
  (`Spec.inv_rule_exec`). The converse, for the two conjuncts, holds when `Next` is
  stutter-closed, `∀ s, Next s s` (`Spec.isExec_iff_of_refl`).
- Counterexamples without stutter closure: a spec whose only action is blocked has a
  behaviour and no execution, over `Next` or over `nextDiv`
  (`Spec.isExec_blocked_counterexample`); a spec whose only action diverges has no execution
  over `Next` and one over `nextDiv` (`Spec.isExec_divergent_counterexample`).
- `lentil_always_iff`, `lentil_eventually_iff`, `lentil_leads_to_iff` on state predicates.
  Lentil's `later` and bare action predicates have no Typed TLA counterpart; they are not
  stutter-invariant.

Lentil is transcribed from verse-lab/Lentil 8626b0e (`Lentil/Basic.lean`).

### TLA's step operators on Lentil

`LentilTLA.lean` gets TLA's stutter-insensitive fairness and refinement from Lentil's own
operators, with two abbreviations on actions and one spec shape. It defines no new fairness
operator, no closure operator and no new equivalence. Proved:

- `square v a` is `[a]_v` (`a ∨ v' = v`) and `angle v a` is `⟨a⟩_v` (`a ∧ v' ≠ v`). `wf v a`
  and `sf v a` are Lentil's `weak_fairness` and `strong_fairness` of `angle v a`, which is
  TLA's definition of `WF_v` and `SF_v`. `wf_iff`, `sf_iff`: they are Typed TLA's `WeakFair`
  and `StrongFair` of `angle v a`, and of `a` at `v = id` (`wf_id_iff`). `wf_eq_wf_id`: every
  subscript reduces to `id`. `Lentil.wf_id_of_irrefl`: Lentil's `weak_fairness a`, which
  Veil's `𝒲ℱ a` unfolds to, is `WF_id(a)` when `a` has no self-loop.
- `spec init next` is `⌜init⌝ ∧ □⟨[next]_id⟩`. `spec_iff`: its behaviours at index 0 are
  Typed TLA's `init ∧ NextOrStutter next`. `spec_stutter`, `wf_stutter`, `sf_stutter`: they
  are invariant under stuttering equivalence, by Typed TLA's Theorem 3.3 through `toLentil`
  (`toLentil_iff`, `toLentil_stutter`).
- `veil_spec_le`: a Veil spec `⌜init⌝ ∧ □⟨next⟩` is included in `spec init next`.
  `veil_spec_not_closed`: the inclusion is strict and stuttering closure does not repair it;
  on `Bool` with `next s s' := s' ≠ s`, the constant behaviour satisfies `spec` and is
  stutter-equivalent to no Veil execution. A Veil spec gets TLA's semantics by adding a `skip`
  action. `Act.toTransition_orSkip`: in the step layer, the transition relation of "`a` or
  `pure ()`" is `[a]_id`, so a stutter needs no new effect.
- `refines`: under a refinement mapping `f` (Typed TLA's `RefinementMapping`), any Lentil
  property of the fair abstract spec, `later` and bare actions included, holds of the image
  of every fair concrete behaviour. The only fact about stuttering it uses is that `spec` is
  `[next]`-closed (`spec_refines`). `refines_formula` is the same for Typed TLA formulas
  through `pullback`. `wf_refine`, `sf_refine` discharge the fairness hypothesis when each
  concrete `⟨A_c⟩` step maps to an `⟨A_a⟩` step and abstract enabledness gives concrete
  enabledness, under an invariant.

All of this is stated at index 0. Not covered: invariant-relative refinement mappings,
history, stuttering and prophecy variables, and abstract specs with a subscript other than
`id`. Typed TLA's `StutterEquiv` is not proved transitive.

## Embeddings

Each theorem relates a source semantics to the step layer through an image function. All are
proved in Lean against the definitions named; "transcription" means the source is copied into
`formal/Composed` at one instance, with a citation per definition. The revisions cited below
identify the original sources. The Interop packages check the current pins listed above
by definitional equality for Lentil and by translation theorems for Velvet and Veil.

### Typed TLA (proved, exact)

Source: `formal/TypedTLA/Actions.lean`, imported. `ofAction envOf a : Act Val Unit Unit` reads
the state, builds the environment, and runs `denote`, which maps `ret`, `letAct`, `req`, `any`
and `oneOf` to a write of the next state, `let`, a guard, a binary choice per branch, and a
choice over `sortVals xs`. The successor is the state. Every evaluation error, including a
non-boolean guard and a non-set domain, is `fail ()`.

- `toTransition_ofAction`: `toTransition (ofAction envOf a) s s' ↔ s' ∈ (evalAction (envOf s)
  a).1`.
- `errs_ofAction`: `Errs (ofAction envOf a) s ↔ (evalAction (envOf s) a).2 = true`.
- `halts_ofAction`: the image never diverges, so `wp` and `wlp` agree on it.
- `listed_ofAction`: the image is `Listed`, so `eval_complete` applies to it.
- `toTransition_ofAction_sem`: under `HasActionType Γ a τ`, `EnvOk Γ (envOf s)` and
  `wdAction`, the relation is `semAction` and no error is reachable.

### Velvet (proved against a transcription: sound; exact under a condition)

Source: verse-lab/velvet ce0dc5c. `Velvet.Prog σ α` is `NonDetT .demonic (StateT σ Option) α`
(`Velvet/Core/NonDet/Defs.lean:38-42`), and `Velvet.wp E x Q` is `NonDetT.wp x Q E`
(`Velvet/Core/NonDet/WP.lean:76-100`) with exception postcondition `E : Prop`. Universes are
fixed at `Type`.

Velvet has one slot, `E`, for three things: a base computation that returns `none`, a choice
with no witness (`WP.lean:21-26`), and a loop that may not terminate (`div_pre epost` is `E`,
`Velvet/Core/Partial/Instances.lean:111-112`). The image `ofVelvet` maps the first two to
`fail ()`; a loop stays a loop. In `Option`, `none` is also the bottom of the CCPO, so mapping
it to `fail` and not to `diverge` is a choice. It is harmless: Velvet asks for `E` either
way, and so does `wpD E` with error postcondition `E`.

Velvet's `wp` of a loop is a rule, not a fixpoint: an invariant, and either `E` or a measure
(`WP.lean:84-100`). The measure is `measure : β → Nat` (`WP.lean:93`): a function of the loop
variable `β` alone, in `Nat`. It cannot read the `StateT` state.

- `wp_sound` (any `E`): `Velvet.wp E x Q s → wpD E (ofVelvet x) Q (fun _ _ => E) s`, that is
  `(Diverges (ofVelvet x) s → E) ∧ wlp (ofVelvet x) Q (fun _ _ => E) s` (`Act.wpD_iff`). At
  `E = False` the right side is total correctness `wp`; at `E = True` it is `wlp` with every
  error accepted.
- `wp_iff` (condition: `E` holds, or `x` has no `repeatCont`): the two sides are equal.
- At `E = False` with loops the converse is false, for two separate reasons.
  - `wp_false_incomplete_state`: the measure cannot read the state. `countState` is
    `while state ≠ 0 do state := state - 1` over `σ = Nat` with loop variable `Unit`. It has
    no choice and halts from every state, so the right side holds (proved with
    `wpD_loop_var` and the state as the measure). Velvet's rule asks for
    `measure () < measure ()` after one round, so its `wp` fails from state `1`.
  - `wp_false_incomplete`: the measure is in `Nat`. `pickThenCount` is a loop over
    `Option Nat` that in its first round, from `none`, picks any `n : Nat` and goes to
    `some n`, and then counts down in the loop variable. The pick is inside the loop. Every
    run halts, so the right side holds; Velvet's rule needs a measure with
    `n ≤ measure (some n) < measure none` for all `n`.
- `loop_var_incomplete`: the step layer's `wpD_loop_var` has the second gap and not the first.
  Its measure reads the state and is in `Nat`, so no invariant and measure satisfy its premise
  for the image of `pickThenCount`. That image is proved total with the fixpoint `wpD_loop`.
- `naive_false_assume`: with an empty choice left as a miracle instead of mapped to `fail`,
  `wp` holds of `assume False` in the step layer and Velvet's does not, at `E = False`.
- `naive_false_spin`: without the divergence conjunct, `wlp` holds of `while true do skip` and
  Velvet's `wp` does not, at `E = False`.

So "Velvet's `wp` is ours" is true for partial correctness and for loop-free programs, and
only an implication for total correctness of loops. The gap is Velvet's loop rule: a measure
on the loop variable alone, in `Nat`. The step layer's semantic `wp` has neither limit; its
variant rule has the second.

### Veil (proved against a transcription, exact)

Source: verse-lab/veil b1128cc5 and Loom dc269f2, the commit that Veil pins. `Veil.Prog ρ σ
α` is `VeilM m ρ σ α = NonDetT (ReaderT ρ (ExceptT Int (StateT σ DivM))) α`
(`Veil/Frontend/DSL/Action/Semantics/Definitions.lean:56-58`,
`Loom/MonadAlgebras/NonDetT'/Basic.lean:14-17`): a read-only theory `ρ`, state `σ`, `Int`
exceptions, divergence in the base monad, choice, and no loop constructor. `wpD hd D` and
`wpAng hd D` are Loom's demonic and angelic `NonDetT.wp` (`Basic.lean:93-96, 219-222`); `hd`
is the exception handler and `D` the postcondition of divergence: `True` under
`PartialCorrectness` (`Loom/MonadAlgebras/Instances/Basic.lean:73-76`), `False` under
`TotalCorrectness` (`DivM.total`, `55-58`, installed at `105`). Veil's four readings are at
`Definitions.lean:141-197`.

The transcription fixes universes at `Type` and drops the `Mode` index of `VeilExecM` and
`VeilM`, which is a phantom.

The image `ofVeil r x : Act σ Int α` fixes the theory `r`, maps an exception to `err e s'` in
the state the computation left, and maps `DivM.div` to `diverge`. A choice with no witness
stays a miracle: Loom's demonic `wp` has no fallback, unlike Velvet's.

- `wpD_iff` (any `hd`, `D`): `Veil.wpD hd D x Q r s ↔ Act.wpD D (ofVeil r x) Q hd s`, that is
  `(Diverges (ofVeil r x) s → D) ∧ wlp (ofVeil r x) Q hd s` (`Act.wpD_iff`). So `DemonSucc`,
  `DemonFail` and `IgnoreEx hd` (`D = True`) are `wlp` (`Act.wpD_true`), and the demonic
  total reading (`D = False`) is `wp`.
- `wpAng_iff`: `AngelFail` (angelic, total, exceptions fail) is `wpA`. The angelic `wp` is
  related at `D = False` only; `wpAng hd True` is none of Veil's four readings and has no
  counterpart in the step layer.
- `toTransition_iff`, `enabled_iff`: `VeilM.toTransition` (`Definitions.lean:285-287`) and
  `VeilM.enabled` (`268-269`) are `toTransition` and enabledness of the image.
  `toTransitionDerived_iff`: so is Veil's derived form (`348-352`), the complement of a
  demonic `wp`; Veil proves the two equal as `VeilM.toTransitionDerived_sound`
  (`Semantics/Theorems.lean:246-249`).
- `operational_iff`: `VeilExecM.operational` (`318-322`) is `Run` on the image of a base
  computation.

No rollback or no-exception condition is needed, because no reading observes the state of an
exception: `hd` takes only the exception. Two reading aids, which refute nothing Veil states:

- `demonFail_partial`: `DemonFail` is partial correctness: a divergent action satisfies it.
  Its definition says so (`open PartialCorrectness DemonicChoice ExceptionAsFailure`,
  `Definitions.lean:168`), and its comment claims only that the action never throws and
  preserves the invariant. Veil's wording about termination is on `succeedsWhenIgnoring`
  (`343-346`), which is the same partial reading.
- `exception_keeps_state`: an unfolding. `VeilExecM.operational` relates an exception to the
  state the computation left. The comment at `Definitions.lean:145-156` says the changes of an
  action that throws are discarded; that is true of transitions, because an exception is no
  transition, and it is not a rollback in `operational`.

Veil's temporal spec has no stutter (`Temporal.lean:75`); see "Blocked and divergent steps"
and "TLA's step operators on Lentil" for what transfers.

### Findings of the design review, checked

| Finding | Status | Lean |
|---|---|---|
| Lentil's `WF`/`SF` equal Typed TLA's only on `NonStutterStep A` | confirmed; also on `A` when `A` is irreflexive | `weak_fairness_iff`, `weak_fairness_iff_of_irrefl`, `weak_fairness_stutter_counterexample` |
| The Typed TLA embedding puts the successor in the state | confirmed | `ofAction : Act Val Unit Unit`, `toTransition_ofAction` |
| Veil keeps the state on exceptions | confirmed, as an unfolding of the transcription | `exception_keeps_state`, `operational_iff` |
| `AngelFail` is total correctness | confirmed | `wpAng_iff` (transcribed at `D = False`) |
| Veil's spec has no stutter | confirmed (`Temporal.lean:75`) | `Spec.isExec_iff_of_refl` and its two counterexamples; `veil_spec_not_closed` |
| Veil's `toTransition` is ours "in shape" | strengthened to equality on the transcription | `Veil.toTransition_iff` |
| Velvet's `wp` equals ours at `E = ⊤`, or with empty choice mapped to `fail` | first half confirmed; second half refuted for loops at `E = ⊥` | `Velvet.wp_iff`, `Velvet.wp_false_incomplete_state`, `Velvet.wp_false_incomplete` |

## Alternatives

- **Depend on Velvet, Lentil and Loom directly.** The toolchains now agree. Keeping upstream
  imports in Interop keeps the core independent of those dependencies. Velvet's `NonDetT.run`
  picks one witness per choice, so it cannot enumerate successors.
- **Instantiate `Std.WP` first.** Lean 4.37 ships two frameworks, `Std.Do` (`PostShape`) and
  `Std.WP` (`Pred`/`EPred`, which Velvet uses). The semantic `wp` comes first because it is
  the definition; the instances sit on the quotient `Sem` (Next, item 1), not on `Act`.
- **A denotational carrier instead of the quotient.** `Den σ ε α := (σ → Out → Prop) × (σ →
  Prop)` with `bind` given by `run_bind`/`halts_bind` lives in `Type`, needs no
  `Classical.choice`, and `den x = den y ↔ Equiv x y` (checked for `bind` and `pure_bind` in a
  scratch file). `loop` on it needs its own pair of inductive predicates. The quotient was
  chosen because `mk` maps the syntax onto it with no second semantics to keep equal to
  `Run`/`Halts`; its `bind` and `loop` choose representatives (`Sem.out`).
- **Define `wp` structurally and prove it complete.** For loops this needs a canonical
  invariant; it is true (predicates are in `Prop`), costly, and buys nothing over defining
  `wp` from `Run` and deriving the rules.
- **A least fixpoint in a CCPO (`partial_fixpoint`), or fuel in the semantics.** A flat order
  merges divergence with one of the other outcomes, which is Velvet's merge. Fuel in `Run`
  puts fuel in every VC, and "times out at every fuel" is not divergence under a choice over
  an infinite type. Two inductive predicates need neither.
- **A free monad with continuations in every constructor.** `bind` as a constructor makes
  `run_bind` an inversion instead of an induction. The price is that `Act`'s `Monad` instance
  is not lawful: the laws hold only up to `Run` and `Halts` (`Lawful.lean`), and the lawful
  monad is the quotient `Sem`, whose `bind` picks representatives with `Classical.choice`.
- **Extend `TypedTLA/Actions.lean`.** It has no state threading, loops or effects, and its
  evaluator and denotation are separate definitions kept equal by `wd_action_adequacy`.

## Open questions

- Whether `Act` should carry the theory `ρ` as a separate reader layer (Veil) or in the state.
- Whether a spec should require its actions to halt. `inv_rule` does not need it;
  `inv_rule_total` gives it from total triples.
- Whether to state the class of loops on which Velvet's total rule is complete, to make
  `Velvet.wp_iff` an equality at `E = ⊥` there. "A measure in `Nat` exists" is not that class:
  the measure must be a function of the loop variable alone (`wp_false_incomplete_state`), so
  the class is loops whose termination argument does not read the state.
- Whether `wpD_loop_var` should take a well-founded relation instead of a measure in `Nat`,
  which would close the gap `Velvet.loop_var_incomplete` shows.
