import Composed.Act
import TypedTLA.Temporal

/-!
# The system layer: a spec's actions under Typed TLA's temporal layer

A spec is an initial predicate and a list of actions. Its `next` relation is the union of the
actions' `toTransition`s, and its behaviours are those of `Init ∧ □[Next]_v`, in Typed TLA's
`Behavior`, `NextOrStutter` and `Satisfies` (`formal/TypedTLA/Temporal.lean`), which this file
reuses rather than redefines.

* `reachable_inv`, `inv_rule`: an inductive invariant follows from one Hoare triple per
  action; the same triples rule out errors, stated as `□ ErrFree`.
* `isBehavior_stutter`: the behaviours of a spec are closed under stuttering equivalence.
* `deadlocked_iff`: a state is deadlocked when no action is enabled; stuttering hides
  deadlock in `□[Next]_v`, so it is a state predicate of its own.
-/

namespace Composed

open TypedTLA

/-- A spec: initial states and named actions (names are positions for now). -/
structure Spec (σ ε : Type) where
  init : σ → Prop
  actions : List (Act σ ε Unit)

namespace Spec

variable {σ ε : Type}

/-- `Next`: some action steps from `s` to `s'`. -/
def next (M : Spec σ ε) (s s' : σ) : Prop := ∃ a, a ∈ M.actions ∧ a.toTransition s s'

/-- No action can fail from `s`. -/
def ErrFree (M : Spec σ ε) (s : σ) : Prop := ∀ a, a ∈ M.actions → ¬ a.Errs s

/-- No action can step from `s`. A self-loop is a step: `Deadlocked` is a predicate of `Next`
and is not stutter-insensitive (`Spec.deadlocked_divergent_counterexample`). -/
def Deadlocked (M : Spec σ ε) (s : σ) : Prop := ¬ ∃ s', M.next s s'

/-- Behaviours of `Init ∧ □[Next]_v`. -/
def IsBehavior (M : Spec σ ε) (b : Behavior σ) : Prop :=
  M.init (b 0) ∧ NextOrStutter M.next b

theorem deadlocked_iff (M : Spec σ ε) (s : σ) :
    M.Deadlocked s ↔ ∀ a, a ∈ M.actions → ∀ s', ¬ a.toTransition s s' := by
  constructor
  · intro h a ha s' ht; exact h ⟨s', a, ha, ht⟩
  · rintro h ⟨s', a, ha, ht⟩; exact h a ha s' ht

/-- An invariant preserved by every action holds in every state of every behaviour. -/
theorem reachable_inv (M : Spec σ ε) {Inv : σ → Prop}
    (hinit : ∀ s, M.init s → Inv s)
    (hstep : ∀ a, a ∈ M.actions → Act.Triple Inv a (fun _ => Inv) (fun _ _ => False))
    {b : Behavior σ} (hb : M.IsBehavior b) : ∀ k, Inv (b k) := by
  intro k
  induction k with
  | zero => exact hinit _ hb.1
  | succ n ih =>
    rcases hb.2 n with ⟨a, ha, ht⟩ | heq
    · exact Act.triple_preserves (hstep a ha) ih ht
    · rw [heq]; exact ih

/-- **Inductive invariant rule.** If `Init ⊆ Inv` and each action satisfies
`{Inv} a {Inv}` without errors, every behaviour satisfies `□ (Inv ∧ ErrFree)`. -/
theorem inv_rule (M : Spec σ ε) {Inv : σ → Prop}
    (hinit : ∀ s, M.init s → Inv s)
    (hstep : ∀ a, a ∈ M.actions → Act.Triple Inv a (fun _ => Inv) (fun _ _ => False))
    {b : Behavior σ} (hb : M.IsBehavior b) :
    Satisfies b (.always (.state (fun s => Inv s ∧ M.ErrFree s))) := by
  simp only [Satisfies, Behavior.drop, Nat.add_zero]
  intro k
  have h := reachable_inv M hinit hstep hb k
  exact ⟨h, fun a ha => Act.triple_noErr (hstep a ha) h⟩

/-- The behaviours of a spec are closed under stuttering equivalence. -/
theorem isBehavior_stutter (M : Spec σ ε) {b₁ b₂ : Behavior σ} (h : StutterEquiv b₁ b₂) :
    M.IsBehavior b₁ ↔ M.IsBehavior b₂ := by
  obtain ⟨h0, hn, -, -, -⟩ :=
    stuttering_invariance (R := M.next) (A := M.next) h (.state fun _ => True)
  unfold IsBehavior
  rw [h0, hn]

end Spec

end Composed
