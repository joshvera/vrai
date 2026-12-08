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

1. **Step layer.** An action is a program in a small free monad `Act σ ε α` with state,
   finite nondeterministic choice, guards and failure (loops come next). User effects (`Net`,
   `Disk`, `Clock`) are handlers that desugar to those primitives.
2. **Bridge.** Every action has a big-step relation `Run`, an executable enumerator `enum`, a
   demonic weakest precondition `wp` and an angelic one `wpA`. Theorems tie all four together,
   so a Hoare triple proved with `wp` is a fact about the relation `enum` enumerates. Nothing yet
   connects that relation to the Rust engine; translation validation (next steps) is to.
3. **Temporal layer.** `Next` is the union of the actions' relations. Behaviours, `□`, `◇`,
   `~>`, `WF` and `SF` are Typed TLA's (`formal/TypedTLA/Temporal.lean`), and Lentil's
   operators (Veil's temporal layer) are shown equal to them.

The same core is to model three existing semantics, each by a theorem rather than by analogy.
Implemented: Typed TLA's `evalAction` (proved) and Lentil's fairness (proved against a
transcription). Planned: Velvet's demonic `NonDetT` over `StateT σ Option` and Veil's
`VeilM.toTransition`, whose exact statements the review corrected (see Embeddings).

Why: Spock targets arbitrary implementation languages through drivers, so the model language is
the stable base. Its meaning should be one definition with executable, relational and
proof-theoretic readings that are proved to agree, not three definitions kept equal by hand
(today: `Actions.lean`, the Rust engine, and `spock_smt`'s hand-written obligations).

## Scope

The first change, `formal/Composed` (zero Mathlib, zero custom axioms, path dependency on
`formal/TypedTLA`, Lean 4.36), was cut down after an adversarial review (3/5; two embedding
theorems were false as first stated). It contains:

- The loop-free step language, its four readings and the agreement theorems.
- The system layer: specs, `Next`, `ErrFree`, `Deadlocked`, the inductive-invariant rule.
- The Typed TLA embedding, with the successor in the state.
- Lentil's operators (a transcription) against Typed TLA's, on non-stuttering steps.
- One worked example with a user effect (`Net`): a safety property by per-action triples and a
  leads-to property under weak fairness.

Next, in order:

1. `loop` (Velvet's `repeatCont`) and `pick` (choice over any type), with `enum` returning an
   exhaustion flag: `enum n x s = (os, true)` implies `∀ o, Run x s o ↔ o ∈ os`.
2. The Velvet image, stated at error postcondition `⊤`, or with empty choice and divergence
   mapped to `fail` (see Embeddings).
3. A `Std.WP` instance for `Act` over the semantic `wp`, so core's VC generation runs on Spock
   actions.
4. An interop package on Lean 4.35 that imports Velvet, Lentil and Loom at pinned commits and
   proves the transcriptions equal the originals.
5. Translation validation of the Rust engine: diff `enum` on a model against `spock check`'s
   successor sets (milestone from the composable-algebras review: >=40/195 corpus models fit,
   kill if <20 by day 5).

## Step layer

```lean
inductive Act (σ ε α : Type) : Type 1
  | pure   (a : α)
  | get    (k : σ → Act σ ε α)
  | set    (s : σ) (k : Act σ ε α)
  | fail   (e : ε)                            -- assert failure, runtime error
  | choose {τ : Type} (xs : List τ) (k : τ → Act σ ε α)   -- finite choice
```

`assume c` is `choose (if c then [()] else [])`; a disabled guard has no outcome. `fail e` is
an outcome, `err e s`, which keeps the state it was raised in (as Veil's exceptions do):
reaching it is a safety violation, as an error is in Typed TLA (`hasErr`) and an `assert` is in
Veil.

### Four readings

| Reading | Definition | Use |
|---|---|---|
| `Run x s o` | big-step relation by structural recursion, `o = ok a s' \| err e s'` | the meaning |
| `enum x s` | list of all outcomes | executable reference for the engine |
| `wp x Q E s` | `∀ o, Run x s o → post o` | proofs |
| `wpA x Q E s` | `∃ o, Run x s o ∧ post o` | enabledness, Veil's `toTransition` |

`wp` and `wpA` are defined from `Run`, so they agree with it by definition. The theorems say
they can be computed from the syntax:

- `mem_enum`: `o ∈ enum x s ↔ Run x s o`. In the loop-free core this is an induction on the
  tree, and `wp`, `wpA` and `toTransition` agree with `Run` by definition. It becomes the
  execution-to-relation link that Veil leaves commented out (`Semantics/Theorems.lean:221-244`
  at b1128cc) once loops and `pick` exist.
- `run_bind`, `wp_bind`, `wp_choose`, `wp_assume`, `wp_modify`, and the angelic `wpA_*`.
- `wp_iff_not_wpA`: demonic and angelic preconditions are dual.

### User effects

In the first change an effect is a signature `E : Type → Type` and a handler
`∀ β, E β → Act σ ε β` written in the step language (`Examples/Net.lean`). Programs over an
effect, with their own choice and sequencing, and an `interp` into `Act`, come with loops.
The handler's operations are the driver and trace boundary: a `Net.send` in the model is what a
driver performs or a log line records.

## Bridge to relations

```lean
def toTransition (x : Act σ ε α) (s s' : σ) : Prop := ∃ a, Run x s (.ok a s')
def Errs (x : Act σ ε α) (s : σ) : Prop := ∃ e s', Run x s (.err e s')
```

- `toTransition_iff_wpA`: `toTransition x s s'` iff `wpA x (fun _ t => t = s') ⊥ s`. This has
  the same shape as Veil's `VeilM.toTransition` (an angelic triple in which exceptions are
  failure), but Veil's runs on Loom's `NonDetT` with total correctness (`AngelFail`), so the
  claim is about shape until the interop package exists.
- `triple_preserves`: `{P} x {Q | E}` gives `∀ s s', P s → toTransition x s s' → Q s'`.
- `triple_noErr`: with `E = ⊥`, no run from `P` fails.
- `enabled_iff_wpA`: enabledness is an angelic precondition.

## Temporal layer

A spec is `init : σ → Prop` and a list of actions. `next s s' := ∃ a ∈ actions, toTransition
a s s'`. Behaviours are those of `Init ∧ □[Next]_v`, in Typed TLA's `Behavior`,
`NextOrStutter` and `Satisfies`; nothing is redefined.

- `inv_rule`: if `init ⊆ Inv` and every action satisfies `{Inv} a {Inv | ⊥}`, every
  behaviour satisfies `□ (Inv ∧ ErrFree)`. Errors are a state predicate under `□`.
- `isBehavior_stutter`: the spec's behaviours are closed under stuttering equivalence, by
  Typed TLA's `stuttering_invariance`.
- `Deadlocked s := ¬ ∃ s', next s s'`. `□[Next]_v` admits a stutter forever, so deadlock is
  not visible to it and must be asked as a state predicate.
- Fairness is per action: `WF(toTransition a)`. `WF(∃ i, A i)` and `∀ i, WF(A i)` differ, and
  a spec chooses. An action whose steps never change the state is never `Enabled` (Typed TLA's
  `Enabled` counts only non-stuttering steps), so fairness on it is vacuous.

Lentil, Veil's temporal layer, is transcribed from verse-lab/Lentil 8626b0e (`Lentil/Basic.lean`;
Veil itself pins 61e533f). Lentil's `⟨a⟩` and `Enabled a` count stuttering steps; Typed TLA's do
not. So:

- `weak_fairness_iff`, `strong_fairness_iff`: Lentil's fairness of `NonStutterStep A` is Typed
  TLA's `WF(A)`, `SF(A)`.
- `weak_fairness_stutter_counterexample`: with `A` itself they differ.
- `lentil_always_iff`, `lentil_eventually_iff`, `lentil_leads_to_iff` on state predicates.
- Lentil's `later` and bare action predicates have no Typed TLA counterpart; they are not
  stutter-invariant. Veil's spec is `⌜Init⌝ ∧ □⟨Next⟩` with no stutter, a strict subset of
  `□[Next]_v`: safety results should transfer from ours to Veil's (not yet proved: it needs the
  lemma that a `□⟨Next⟩` execution is an `IsBehavior`); liveness and deadlock do not.

## Embeddings

**Typed TLA (proved).** `ofAction envOf a : Act Val Unit Unit` reads the state, builds the
environment, and runs `denote`, which maps `ret`, `letAct`, `req`, `any` and `oneOf` to a
write of the next state, `let`, a guard, a binary choice per branch, and `choose` over
`sortVals xs`. Every evaluation error, including a non-boolean guard and a non-set domain,
is `fail ()`.

- `toTransition_ofAction`: `toTransition (ofAction envOf a) s s' ↔ s' ∈ (evalAction (envOf s)
  a).1`.
- `errs_ofAction`: `Errs (ofAction envOf a) s ↔ (evalAction (envOf s) a).2 = true`.
- `toTransition_ofAction_sem`: under `HasActionType Γ a τ`, `EnvOk Γ (envOf s)` and
  `wdAction`, the relation is `semAction` and no error is reachable.

**Velvet (next).** Velvet's `NonDetT .demonic (StateT σ Option)` merges three things into
Option's `none`: failure, a choice with no witness (`div_pre epost`, `Velvet/Core/NonDet/WP.lean`
22-25, 76-78) and divergence (the partial loop rule requires `inv ⊑ div_pre epost`, line 86;
`div_pre` for `Option` is `fun e => e ()`, `Velvet/Core/Partial/Instances.lean` 111-112). Ours
keeps them apart: failure is an outcome, an empty choice and divergence have none. So the
theorem "Velvet's `wp` equals ours" is false at `E = ⊥` (`assume False` and `while true do
skip` separate them) and true at `E = ⊤`; the alternative is an image that maps an empty
choice and divergence to `fail`. `vis` takes any `StateT σ Option β` program, so the image is
`get >>= fun s => match x s with ...`, not a constructor-for-constructor map.

**Veil (shape only).** Veil's actions are Loom's `NonDetT` over `ReaderT ρ (ExceptT Int
(StateT σ DivM))` (`Definitions.lean` 56-58): a read-only theory `ρ`, state `σ`, `Int`
exceptions that keep the state, and divergence. Their image is `Act (ρ × σ) Int`.
`toTransition_iff_wpA` matches Veil's definition in shape; equality needs Loom's definitions,
which the interop package is to import.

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
- **Extend `TypedTLA/Actions.lean`.** It has no state threading, loops or effects, and its
  evaluator and denotation are separate definitions kept equal by `wd_action_adequacy`.

## Open questions

- Whether `Act` should carry the theory `ρ` as a separate reader layer (Veil) or in the state.
- Whether loops belong in a transition step. Velvet needs them, Typed TLA has none, and the
  engine has bounded folds. The plan adds them with partial-correctness semantics.
