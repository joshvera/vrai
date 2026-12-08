# F0013 - Composed semantics in Lean: a monadic step layer under a temporal layer

- Feature Name: `composed_semantics`
- Status: Draft (fork: joshvera/spock `test-generation`). A fork RFD, not proposed upstream.
- Author: Josh Vera
- Start Date: 2026-12-08
- Builds on: [RFD0001](RFD0001-language-and-ir.md), [RFD0006](RFD0006-liveness.md),
  [RFD0009](RFD0009-contracts-symbolic-and-proofs.md), `formal/TypedTLA`
- Code: `formal/Composed` (built in the private repo joshvera/spock-composed-semantics)

## Summary

A Lean definition of the language Spock models are written in, built as two layers with a
proved interface between them:

1. **Step layer.** An action is a program `Act σ ε α` with three constructors: an atomic step,
   sequencing, and a loop. State access, failure, guards and nondeterministic choice over a
   list or over any predicate are atomic steps. User effects (`Net`, `Disk`, `Clock`) are
   handlers that desugar to them.
2. **Bridge.** Two inductive predicates are the semantics: `Run` (a finite run ends in an
   outcome) and `Halts` (every run is finite). The weakest preconditions `wlp`, `wp` and `wpA`
   and the executable `eval` are read from them, and theorems say they can be computed from the
   syntax. Nothing yet connects `eval` to the Rust engine; translation validation is to.
3. **Temporal layer.** `Next` is the union of the actions' relations. Behaviours, `□`, `◇`,
   `~>`, `WF` and `SF` are Typed TLA's (`formal/TypedTLA/Temporal.lean`), and Lentil's
   operators (Veil's temporal layer) are related to them.

The same core models three existing semantics, each by a theorem: Typed TLA's `evalAction`
(exact), Velvet's demonic `NonDetT` (sound; exact for partial correctness and for loop-free
programs) and Veil's `VeilM` (exact). Velvet, Veil, Loom and Lentil pin Lean 4.35 and cannot
be imported, so their theorems are about transcriptions in `formal/Composed`, each definition
cited by file, line and commit. See Embeddings.

Why: Spock targets arbitrary implementation languages through drivers, so the model language is
the stable base. Its meaning should be one definition with executable, relational and
proof-theoretic readings that are proved to agree, not three definitions kept equal by hand
(today: `Actions.lean`, the Rust engine, and `spock_smt`'s hand-written obligations).

## Scope

`formal/Composed` has zero Mathlib, zero custom axioms, a path dependency on `formal/TypedTLA`,
and Lean 4.36. CI builds it and fails on `sorry` or on an axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. Everything under "proved" below is checked by that build.
It contains:

- `Act.lean`: the step language with loops and choice, `Run`, `Halts`, the three weakest
  preconditions with their rules, and `eval`.
- `System.lean`: specs, `Next`, `ErrFree`, `Deadlocked`, the inductive-invariant rule.
- `TypedTLA.lean`, `Velvet.lean`, `Veil.lean`: the embeddings.
- `Lentil.lean`, `Stutter.lean`: Lentil's operators against Typed TLA's, and how blocked and
  divergent steps meet stuttering.
- `Examples/Net.lean`: a user effect, a safety property by per-action triples, and a leads-to
  property under weak fairness.

Next, in order:

1. A `Std.WP` instance for `Act` over the semantic `wp`, so core's VC generation runs on Spock
   actions.
2. An interop package on Lean 4.35 that imports Velvet, Lentil and Loom at pinned commits and
   proves the transcriptions equal the originals.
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
Halts : Act σ ε α → σ → Prop                 -- every run of x from s is finite
```

A loop is its unfolding in both: `Run (loop k a) s o` iff `Run (bind (k a) (again k)) s o`.
There are two outcomes, and three ways not to return are kept apart without a third:

- **Error.** `fail e` has the outcome `err e s`, which keeps the state it was raised in.
  Reaching it is a safety violation, as an error is in Typed TLA and an `assert` is in Veil.
- **Blocked.** A choice with no candidate (a disabled guard, the miracle) has no outcome and
  halts. It needs no rule.
- **Divergence.** `Diverges x s := ¬ Halts x s`. `Halts` is inductive (well-founded), not "some
  fuel suffices": with a choice over an infinite type the two differ.

### Readings

| Reading | Definition | `fail e` | blocked | divergence |
|---|---|---|---|---|
| `wlp x Q E s` | `∀ o, Run x s o → post Q E o` | `E e` | true | true |
| `wp x Q E s` | `Halts x s ∧ wlp x Q E s` | `E e` | true | false |
| `wpA x Q E s` | `∃ o, Run x s o ∧ post Q E o` | `E e` | false | false |
| `eval n x s` | list of `Option (Out σ ε α)`, loop fuel `n` | listed | lists nothing | `none` |

Proved (`Act.lean`); none of the proof rules mentions fuel:

- `wlp_bind`, `wp_bind`, `wpA_bind`, and the rules for each atomic step.
- `wlp_loop`, `wp_loop`: the fixpoint equations of a loop.
- `wlp_loop_inv`: one invariant per loop, for partial correctness. `wp_loop_var`: the same
  with a measure in `Nat` on the loop variable and the state, for total correctness.
- `diverges_loop`: a loop diverges from a recurrent set.
- `wlp_iff_not_wpA`: demonic and angelic preconditions are dual.
- `eval_lists`: for any fuel, every `some o` in `eval n x s` is an outcome of `Run`; if the
  list has no `none`, then `x` halts and the list is exactly the outcomes of `Run`
  (`eval_sound`, `halts_of_eval`, `eval_exact`). So `wp_iff_eval`: after such a search, `wp` is
  a check of the listed outcomes. This is the statement translation validation needs.
- `eval_mono`: more fuel never loses an outcome. `eval_complete`: every outcome of a program
  whose atomic steps are all lists (`Listed`) is found with some fuel. A choice over a
  predicate is never enumerated, so `eval_complete` is false without `Listed`.

Not proved: `Halts x s → ∃ n, none ∉ eval n x s` for `Listed` programs (König's lemma). It is
the converse of `halts_of_eval` and nothing here needs it.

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
  not visible to it and must be asked as a state predicate.
- Fairness is per action: `WF(toTransition a)`. An action whose steps never change the state
  is never `Enabled` (Typed TLA's `Enabled` counts only non-stuttering steps), so fairness on
  it is vacuous.

### Blocked and divergent steps

A blocked or divergent step contributes no pair to `Next`. The other reading adds a stutter
step where an action can diverge: `nextDiv := stutterAt next Divergent`. Proved
(`Stutter.lean`):

- In Typed TLA the two readings agree, with no side condition: `□[Next]_v` already admits a
  stutter (`Spec.isBehavior_nextDiv`), and `WF`, `SF` and `Enabled` count only non-stuttering
  steps (`weakFair_stutterAt`, `strongFair_stutterAt`). Invariance needs nothing more
  (`inv_rule`); with total triples it adds that no action diverges in a reachable state
  (`Spec.inv_rule_total`).
- Lentil's `⟨A⟩` and `Enabled A` count stuttering steps. Lentil's `WF(A)` and `SF(A)` are Typed
  TLA's on the non-stuttering steps of `A` (`weak_fairness_iff`, `strong_fairness_iff`), and
  on `A` itself when `A` has no stutter step, `∀ s, ¬ A s s` (`weak_fairness_iff_of_irrefl`,
  `strong_fairness_iff_of_irrefl`).
- Counterexamples when `A` has a stutter step: `weak_fairness_stutter_counterexample`
  (`A := ⊤` on a constant behaviour), and `weak_fairness_divStutter_counterexample`: reading
  a divergent step as a stutter makes Lentil's weak fairness hold where it failed, and leaves
  Typed TLA's unchanged.
- Veil's spec is `⌜Init⌝ ∧ □⟨Next⟩`, with no stutter (`Spec.IsExec`). Its executions are
  behaviours (`Spec.isExec_isBehavior`), so safety transfers (`Spec.inv_rule_exec`). The
  converse holds when `Next` is stutter-closed, `∀ s, Next s s` (`Spec.isExec_iff_of_refl`).
- Counterexamples without stutter closure: a spec whose only action is blocked has a
  behaviour and no execution, and reading divergence as a stutter does not help
  (`Spec.isExec_blocked_counterexample`); a spec whose only action diverges has no execution
  over `Next` and one over `nextDiv` (`Spec.isExec_divergent_counterexample`).
- `lentil_always_iff`, `lentil_eventually_iff`, `lentil_leads_to_iff` on state predicates.
  Lentil's `later` and bare action predicates have no Typed TLA counterpart; they are not
  stutter-invariant.

Lentil is transcribed from verse-lab/Lentil 8626b0e (`Lentil/Basic.lean`; Veil pins 61e533f).

## Embeddings

Each theorem relates a source semantics to the step layer through an image function. All are
proved in Lean against the definitions named; "transcription" means the source is copied into
`formal/Composed` at one instance, with a citation per definition, because it pins Lean 4.35.
Equality of the transcriptions with the originals is proposed (the interop package), not
proved.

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
- `toTransition_ofAction_sem`: under `HasActionType Γ a τ`, `EnvOk Γ (envOf s)` and
  `wdAction`, the relation is `semAction` and no error is reachable.

### Velvet (proved against a transcription: sound; exact under a condition)

Source: verse-lab/velvet ce0dc5c. `Velvet.Prog σ α` is `NonDetT .demonic (StateT σ Option) α`
(`Velvet/Core/NonDet/Defs.lean:36-40`), and `Velvet.wp E x Q` is `NonDetT.wp x Q E`
(`Velvet/Core/NonDet/WP.lean:76-100`) with exception postcondition `E : Prop`.

Velvet has one slot, `E`, for three things: a base computation that returns `none`, a choice
with no witness (`WP.lean:21-26`), and a loop that may not terminate (`div_pre epost` is `E`,
`Velvet/Core/Partial/Instances.lean:111-112`). The image `ofVelvet` maps the first two to
`fail ()`; a loop stays a loop. Velvet's `wp` of a loop is a rule, not a fixpoint: an invariant,
and either `E` or a measure in `Nat` on the loop variable (`WP.lean:84-100`).

- `wp_sound` (any `E`): `Velvet.wp E x Q s → (Diverges (ofVelvet x) s → E) ∧ wlp (ofVelvet x)
  Q (fun _ _ => E) s`. At `E = False` the right side is total correctness `wp`; at `E = True`
  it is `wlp` with every error accepted.
- `wp_iff` (condition: `E` holds, or `x` has no `repeatCont`): the two sides are equal.
- `wp_false_incomplete`: at `E = False` with loops the converse is false. `pickThenCount`
  picks any `n : Nat` and counts down. Every run halts, so the right side holds; Velvet's rule
  needs a measure with `n ≤ measure (some n) < measure none` for all `n`.
- `naive_false_assume`: with an empty choice left as a miracle instead of mapped to `fail`,
  `wp` holds of `assume False` in the step layer and Velvet's does not, at `E = False`.
- `naive_false_spin`: without the divergence conjunct, `wlp` holds of `while true do skip` and
  Velvet's `wp` does not, at `E = False`.

So "Velvet's `wp` is ours" is true for partial correctness and for loop-free programs, and
only an implication for total correctness of loops. The gap is Velvet's `Nat` measure, not
the step layer.

### Veil (proved against a transcription, exact)

Source: verse-lab/veil b1128cc5 and Loom 78928ab. `Veil.Prog ρ σ α` is `VeilM m ρ σ α =
NonDetT (ReaderT ρ (ExceptT Int (StateT σ DivM))) α` (`Definitions.lean:56-58`,
`Loom/MonadAlgebras/NonDetT'/Basic.lean:14-17`): a read-only theory `ρ`, state `σ`, `Int`
exceptions, divergence in the base monad, choice, and no loop constructor. `wpD hd D` and
`wpAng hd D` are Loom's demonic and angelic `NonDetT.wp` (`Basic.lean:69-72, 154-157`); `hd`
is the exception handler and `D` the postcondition of divergence (`True` under
`PartialCorrectness`, `False` under `TotalCorrectness`).

The image `ofVeil r x : Act σ Int α` fixes the theory `r`, maps an exception to `err e s'` in
the state the computation left, and maps `DivM.div` to `diverge`. A choice with no witness
stays a miracle: Loom's demonic `wp` has no fallback, unlike Velvet's.

- `wpD_iff` (any `hd`, `D`): `wpD hd D x Q r s ↔ (Diverges (ofVeil r x) s → D) ∧ wlp (ofVeil
  r x) Q hd s`. So `DemonSucc`, `DemonFail` and `IgnoreEx hd` are `wlp` (`wpD_true_iff`), and
  the demonic total reading is `wp` (`wpD_false_iff`).
- `wpAng_iff`: `AngelFail` (angelic, total, exceptions fail) is `wpA`.
- `toTransition_iff`, `enabled_iff`: `VeilM.toTransition` and `VeilM.enabled` are
  `toTransition` and enabledness of the image. `toTransitionDerived_iff`: so is Veil's derived
  form, the complement of a demonic `wp`.
- `operational_iff`: `VeilExecM.operational` is `Run` on the image of a base computation.

No rollback or no-exception condition is needed, because no reading observes the state of an
exception: `hd` takes only the exception. Two readings of Veil's comments are false:

- `demonFail_not_total`: a `DemonFail` triple does not rule out divergence.
- `exception_keeps_state`: an exception keeps the state in `VeilExecM.operational`; nothing is
  rolled back. A step is atomic only because an exception is no transition.

Veil's temporal spec has no stutter; see "Blocked and divergent steps" for what transfers.

### Findings of the design review, checked

| Finding | Status | Lean |
|---|---|---|
| Lentil's `WF`/`SF` equal Typed TLA's only on `NonStutterStep A` | confirmed; also on `A` when `A` is irreflexive | `weak_fairness_iff`, `weak_fairness_iff_of_irrefl`, `weak_fairness_stutter_counterexample` |
| The Typed TLA embedding puts the successor in the state | confirmed | `ofAction : Act Val Unit Unit`, `toTransition_ofAction` |
| Veil keeps the state on exceptions | confirmed | `exception_keeps_state`, `operational_iff` |
| `AngelFail` is total correctness | confirmed | `wpAng_iff` (transcribed at `D = False`) |
| Veil's spec has no stutter | confirmed | `Spec.isExec_iff_of_refl` and its two counterexamples |
| Veil's `toTransition` is ours "in shape" | strengthened to equality on the transcription | `Veil.toTransition_iff` |
| Velvet's `wp` equals ours at `E = ⊤`, or with empty choice mapped to `fail` | first half confirmed; second half refuted for loops at `E = ⊥` | `Velvet.wp_iff`, `Velvet.wp_false_incomplete` |

## Alternatives

- **Depend on Velvet, Lentil and Loom directly.** They pin Lean 4.35; `formal/TypedTLA` is on
  4.36. Velvet's `NonDetT.run` picks one witness per choice, so it cannot enumerate successors.
  The interop package gets the same assurance without pinning the core to research code.
- **Instantiate `Std.WP` first.** Lean 4.36 ships two frameworks, `Std.Do` (`PostShape`) and
  `Std.WP` (`Pred`/`EPred`, which Velvet uses). The instance is a thin layer over the semantic
  `wp`, and can follow.
- **Define `wp` structurally and prove it complete.** For loops this needs a canonical
  invariant; it is true (predicates are in `Prop`), costly, and buys nothing over defining
  `wp` from `Run` and deriving the rules.
- **A least fixpoint in a CCPO (`partial_fixpoint`), or fuel in the semantics.** A flat order
  merges divergence with one of the other outcomes, which is Velvet's merge. Fuel in `Run`
  puts fuel in every VC, and "times out at every fuel" is not divergence under a choice over
  an infinite type. Two inductive predicates need neither.
- **A free monad with continuations in every constructor.** `bind` as a constructor makes
  `run_bind` an inversion instead of an induction; the monad laws then hold up to `Run`.
- **Extend `TypedTLA/Actions.lean`.** It has no state threading, loops or effects, and its
  evaluator and denotation are separate definitions kept equal by `wd_action_adequacy`.

## Open questions

- Whether `Act` should carry the theory `ρ` as a separate reader layer (Veil) or in the state.
- Whether a spec should require its actions to halt. `inv_rule` does not need it;
  `inv_rule_total` gives it from total triples.
- Whether Velvet's total loop rule should be matched by a restricted class of loops (a measure
  in `Nat` exists) to make `Velvet.wp_iff` an equality at `E = ⊥`.
