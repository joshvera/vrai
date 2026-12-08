# F0013 - Composed semantics in Lean: a monadic step layer under a temporal layer

- Feature Name: `composed_semantics`
- Status: Draft (fork: joshvera/spock `test-generation`). A fork RFD, not proposed upstream.
- Author: Josh Vera
- Start Date: 2026-12-08
- Builds on: [RFD0001](RFD0001-language-and-ir.md), [RFD0006](RFD0006-liveness.md),
  [RFD0009](RFD0009-contracts-symbolic-and-proofs.md), `formal/TypedTLA`
- Code: `formal/Composed`

## Summary

A Lean definition of the language Spock models are written in, built as two layers with a
proved interface between them:

1. **Step layer.** An action is a program in a small free monad `Act σ ε α` with state,
   nondeterministic choice, guards, assertion failure and loops. User effects (`Net`, `Disk`,
   `Clock`) are handlers that desugar to those primitives.
2. **Bridge.** Every action has a big-step relation `Run`, an executable enumerator `enum`, a
   demonic weakest precondition `wp` and an angelic one `wpA`. Theorems tie all four together,
   so a Hoare triple proved with `wp` is a fact about the relation the model checker explores.
3. **Temporal layer.** `Next` is the union of the actions' relations. Behaviours, `□`, `◇`,
   `~>`, `WF` and `SF` are Typed TLA's (`formal/TypedTLA/Temporal.lean`), and Lentil's
   operators (Veil's temporal layer) are shown equal to them.

The same core models three existing semantics, each by a theorem rather than by analogy:
Typed TLA's `evalAction`, Velvet's demonic `NonDetT` over `StateT σ Option`, and Veil's
`VeilM.toTransition` with Lentil on top.

Why: Spock targets arbitrary implementation languages through drivers, so the model language is
the stable base. Its meaning should be one definition with executable, relational and
proof-theoretic readings that are proved to agree, not three definitions kept equal by hand
(today: `Actions.lean`, the Rust engine, and `spock_smt`'s hand-written obligations).

## Scope

In scope for the first change (`formal/Composed`, zero Mathlib, zero custom axioms, path
dependency on `formal/TypedTLA`, Lean 4.36):

- The step language, its four readings and the agreement theorems.
- The system layer: specs, `Next`, error reachability, the inductive-invariant rule.
- The three embeddings below, each with its theorem.
- One worked example with a user effect (`Net`): a safety property by per-action triples and a
  liveness property under weak fairness.

Out of scope here, and next:

- Translation validation of the Rust engine: diff `enum` on a model, compiled from the Lean
  term, against `spock check`'s successor sets (the milestone from the Fable review of the
  composable-algebras proposal: >=40/195 corpus models fit, kill if <20 by day 5).
- A `Std.WP` (`WPMonad`) instance for `Act`, so core's `mvcgen` and Velvet-style VC generation
  run on Spock actions.
- An interop package on Lean 4.35 that imports Velvet and Lentil at pinned commits and proves
  the transcribed definitions below equal the originals.

## Step layer

```lean
inductive Act (σ ε : Type) : Type → Type 1
  | pure   (a : α)
  | get    (k : σ → Act σ ε α)
  | set    (s : σ) (k : Act σ ε α)
  | fail   (e : ε)                                  -- assert failure, runtime error
  | choose (xs : List τ) (k : τ → Act σ ε α)        -- finite choice: executable
  | pick   (τ : Type) (p : τ → Prop) (k : τ → Act σ ε α)  -- any choice: relational only
  | loop   (init : β) (body : β → Act σ ε (ForInStep β)) (k : β → Act σ ε α)
```

`assume c` is `choose (if c then [()] else [])`; a disabled guard has no outcome. `fail e` is
an outcome, not the absence of one: reaching it is a safety violation, as an error is in Typed
TLA (`hasErr`), an `assert` is in Veil (exception codes) and `none` is in Velvet. A diverging
loop has no outcome (partial correctness), as in Velvet's partial loop rule.

### Four readings

| Reading | Definition | Use |
|---|---|---|
| `Run x s o` | inductive big-step relation, `o = ok a s' \| err e` | the meaning |
| `enum n x s` | list of outcomes with loop fuel `n`; `none` on `pick` | executable reference for the engine |
| `wp x Q E s` | demonic: every outcome is `ok` and satisfies `Q`, or `err` and satisfies `E`; loops by invariant | proofs |
| `wpA x Q E s` | angelic: some outcome satisfies the postcondition | enabledness, Veil's `toTransition` |

Theorems (names provisional):

- `enum_sound`, `enum_complete`: for a `pick`-free action, `Run x s o` iff `o` is in
  `enum n x s` for some fuel `n`; outputs are monotone in fuel. This is the execution-to-relation
  link that Veil leaves commented out (`Semantics/Theorems.lean:221-253` at b1128cc).
- `wp_iff_run`: `wp x Q E s ↔ ∀ o, Run x s o → post Q E o`. The loop case uses the canonical
  invariant (states reachable at the loop head), so `wp` is complete, not only sound.
- `wpA_iff_run`: `wpA x Q E s ↔ ∃ o, Run x s o ∧ post Q E o`.
- Structural rules: `Run` and `wp` of `bind`, `choose`, `pick`, `loop` (invariant rule), so
  proofs go by the syntax of the action, not by unfolding `Run`.

### User effects

An effect is a signature `E : Type → Type` and a handler `h : ∀ β, E β → Act σ ε β` written
in the step language. `Act.interp h` takes a program over `E` to `Act`, and every theorem above
applies to the result. The handler's operations are the driver and trace boundary: a
`Net.send` in the model is what a driver performs or a log line records.

## Bridge to relations

```lean
def toTransition (x : Act σ ε α) : σ → σ → Prop := fun s s' => ∃ a, Run x s (.ok a s')
def errs (x : Act σ ε α) (s : σ) : Prop := ∃ e, Run x s (.err e)
```

`toTransition_eq_angelic`: `toTransition x s s'` iff `wpA x (fun _ t => t = s') ⊥ s`, which
is Veil's definition (`[AngelFail| triple (· = s₀) act (fun _ s => s = s₁)]`).

Key lemma, `triple_preserves`: if `{P} x {Q}` holds demonically with error postcondition
`False`, then `∀ s s', P s → toTransition x s s' → Q s'` and `¬ errs x s` for every `P s`.

## Temporal layer

A spec is `init : σ → Prop`, a list of named actions and fairness conditions over them.
`Next := ∃ a ∈ actions, toTransition a`. The behaviour layer is Typed TLA's
`TransitionSystem`, `Behavior`, `TemporalFormula` and `Satisfies`; nothing is re-defined.

- `inv_rule`: if `init ⊆ Inv` and every action satisfies `{Inv} a {Inv}` with no error, then
  every behaviour of `init ∧ □[Next]` satisfies `□ Inv`, and no reachable state can raise an
  error.
- `lentil_*`: Lentil's `exec`, `always`, `eventually`, `leads_to`, `weak_fairness`,
  `strong_fairness` (transcribed from verse-lab/Lentil 8626b0e, `Lentil/Basic.lean`), applied
  to `toTransition` actions, are equivalent to `Satisfies` of the corresponding Typed TLA
  formula.

## Embeddings

**Typed TLA.** `ofAction : TypedTLA.Action → ValEnv → Act Unit Unit Val` maps `ret`, `letAct`,
`req`, `any` and `oneOf` to `pure`, `let`, `assume`, `choose` over branches and `choose` over
`sortVals xs`, with `fail ()` on an evaluation error. Theorem: `v ∈ (evalAction ρ a).1 ↔ Run
(ofAction a ρ) () (.ok v ())`, and `(evalAction ρ a).2 = true ↔ errs (ofAction a ρ) ()`. With
`wd_action_adequacy`, the step layer's relation is also `semAction`.

**Velvet.** Velvet's `NonDetT .demonic (StateT σ Option)` has constructors `pure`, `vis`,
`pickCont` and `repeatCont` (verse-lab/velvet ce0dc5c, `Velvet/Core/NonDet/Defs.lean`). Its
image in `Act` maps `vis` of `get`/`set`/`none` to `get`/`set`/`fail`, `pickCont` to `pick`, and
`repeatCont` to `loop`. Theorem: Velvet's demonic `wp` at `Pred = σ → Prop` (transcribed from
`Velvet/Core/NonDet/WP.lean`, with `div_pre` = partial correctness) equals `wp` of the image.
So a Velvet triple is a Spock triple, and by `triple_preserves` a fact about `Next`.

**Veil.** Veil's actions are `NonDetT` over a reader of the theory `ρ`, state `σ` and `Int`
exceptions. Their image is `Act (ρ × σ) Int`, with the theory read-only. Theorem: Veil's
`toTransition` (angelic, exceptions as failure) equals ours, and Veil's
`Transition.meetsSpecificationIfSuccessful` equals our triple on successful outcomes. Veil's
temporal layer is Lentil, covered above.

## Alternatives

- **Depend on Velvet and Lentil directly.** They pin Lean 4.35; `formal/TypedTLA` is on 4.36,
  and Velvet's `NonDetT.run` picks one witness per choice, so it cannot enumerate successors.
  The interop package (next steps) gets the same assurance without pinning the core to research
  code.
- **Instantiate `Std.WP` first.** It is the right end state for VC generation, but its API is
  moving between Lean releases, and `wp_iff_run` must hold whatever generator sits on top.
- **Extend `TypedTLA/Actions.lean`.** It has no state threading, loops, or effects, and its
  evaluator and denotation are separate definitions kept equal by `wd_action_adequacy`.

## Open questions

- Whether `Act` should carry the theory `ρ` as a separate reader layer (Veil) or in the state.
- Whether loops belong in a transition step at all. Velvet needs them; Typed TLA has none; the
  engine has bounded folds. The draft keeps them with partial-correctness semantics.
