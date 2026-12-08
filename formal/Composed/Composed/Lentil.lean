import TypedTLA.Temporal

/-!
# Veil's temporal layer (Lentil) against Typed TLA's

Lentil is the LTL library under Veil 2.0. Its semantic definitions are transcribed here from
verse-lab/Lentil 8626b0e, `Lentil/Basic.lean` (lines 24-67, 101-102, 234-237), with the
`[tlfml| ...]` notation expanded; the proof mode is not needed. Veil itself pins Lentil
61e533f. The Lean 4.35 package `formal/Interop/Lentil` imports Lentil at 8626b0e and proves each
definition here equal to the original by `rfl`.

Two differences matter, and the theorems below are stated around them:

* Lentil's `⟨a⟩` and `Enabled a` count stuttering steps (`a (e i) (e (i+1))`); Typed TLA's
  `WeakFair A`, `StrongFair A` and `Enabled A` use `NonStutterStep A`. So Lentil's fairness
  equals Typed TLA's only on `NonStutterStep A` (`weak_fairness_iff`, `strong_fairness_iff`);
  with `A` itself, `A := fun _ _ => True` on a constant behaviour separates them.
* Lentil has `later` and bare action predicates, which are not stutter-invariant; Typed TLA's
  `TemporalFormula` has neither. Only the stutter-invariant fragment is related here.
-/

namespace Composed.Lentil

universe u

/-- Transcribed: `def exec (σ : Type u) := Nat → σ`. -/
def exec (σ : Type u) := Nat → σ
/-- Transcribed: `def pred (σ : Type u) := exec σ → Nat → Prop`. -/
def pred (σ : Type u) := exec σ → Nat → Prop
/-- Transcribed: `def action (σ : Type u) := σ → σ → Prop`. -/
def action (σ : Type u) := σ → σ → Prop

variable {σ : Type u}

def state_pred (f : σ → Prop) : pred σ := fun e i => f (e i)
def action_pred (a : action σ) : pred σ := fun e i => a (e i) (e (i + 1))
def tl_implies (p q : pred σ) : pred σ := fun e i => p e i → q e i
/-- Transcribed: `◯ p` (`Lentil/Basic.lean:69`). -/
def later (p : pred σ) : pred σ := fun e i => p e (i + 1)
/-- Transcribed: `tlfml` `¬`, `∧`, `∨` (`Lentil/Basic.lean` 40-44). -/
def tl_not (p : pred σ) : pred σ := fun e i => ¬ p e i
def tl_and (p q : pred σ) : pred σ := fun e i => p e i ∧ q e i
def tl_or (p q : pred σ) : pred σ := fun e i => p e i ∨ q e i
def always (p : pred σ) : pred σ := fun e i => ∀ k, p e (i + k)
def eventually (p : pred σ) : pred σ := fun e i => ∃ k, p e (i + k)
def enabled (a : action σ) (s : σ) : Prop := ∃ s', a s s'
def tl_enabled (a : action σ) : pred σ := state_pred (enabled a)
/-- `[tlfml| □ (p → ◇ q) ]` -/
def leads_to (p q : pred σ) : pred σ := always (tl_implies p (eventually q))
/-- `[tlfml| □ ((□ (Enabled a)) → ◇ ⟨a⟩)]` -/
def weak_fairness (a : action σ) : pred σ :=
  always (tl_implies (always (tl_enabled a)) (eventually (action_pred a)))
/-- `[tlfml| □ ((□ ◇ (Enabled a)) → ◇ ⟨a⟩)]` -/
def strong_fairness (a : action σ) : pred σ :=
  always (tl_implies (always (eventually (tl_enabled a))) (eventually (action_pred a)))

end Composed.Lentil

namespace Composed

open TypedTLA Lentil

variable {S : Type}

theorem lentil_always_iff (P : S → Prop) (b : Behavior S) :
    always (state_pred P) b 0 ↔ Satisfies b (.always (.state P)) := by
  simp only [always, state_pred, Satisfies, Behavior.drop, Nat.add_zero, Nat.zero_add]

theorem lentil_eventually_iff (P : S → Prop) (b : Behavior S) :
    eventually (state_pred P) b 0 ↔ Satisfies b (.eventually (.state P)) := by
  simp only [eventually, state_pred, Satisfies, Behavior.drop, Nat.add_zero, Nat.zero_add]

theorem lentil_leads_to_iff (P Q : S → Prop) (b : Behavior S) :
    leads_to (state_pred P) (state_pred Q) b 0 ↔
      Satisfies b (.leadsTo (.state P) (.state Q)) := by
  simp only [leads_to, always, eventually, tl_implies, state_pred, Satisfies, Behavior.drop,
    Nat.add_zero, Nat.zero_add]
  constructor
  · intro h k hp
    obtain ⟨j, hj⟩ := h k hp
    exact ⟨k + j, Nat.le_add_right k j, hj⟩
  · intro h k hp
    obtain ⟨m, hm, hq⟩ := h k hp
    refine ⟨m - k, ?_⟩
    rw [Nat.add_sub_of_le hm]
    exact hq

/-- Lentil's weak fairness of the non-stuttering steps of `A` is Typed TLA's `WF(A)`. -/
theorem weak_fairness_iff (A : S → S → Prop) (b : Behavior S) :
    weak_fairness (NonStutterStep A) b 0 ↔ WeakFair A b := by
  simp only [weak_fairness, always, tl_implies, eventually, tl_enabled, state_pred,
    action_pred, enabled, Nat.zero_add, WeakFair, Enabled]
  constructor
  · intro h
    by_cases hc : ∀ k, ∃ m, m ≥ k ∧ ¬ ∃ s', NonStutterStep A (b m) s'
    · exact Or.inl hc
    · right
      intro k'
      obtain ⟨k, hk⟩ : ∃ k, ∀ m, m ≥ k → ∃ s', NonStutterStep A (b m) s' := by
        refine Classical.byContradiction fun hn => hc fun k => ?_
        refine Classical.byContradiction fun hm => hn ⟨k, fun m hmk => ?_⟩
        exact Classical.byContradiction fun he => hm ⟨m, hmk, he⟩
      obtain ⟨j, hj⟩ := h (k + k') (fun j => hk _ (by omega))
      exact ⟨k + k' + j, by omega, hj⟩
  · rintro (h | h) k hen
    · obtain ⟨m, hm, hne⟩ := h k
      exfalso
      apply hne
      have := hen (m - k)
      rwa [Nat.add_sub_of_le hm] at this
    · obtain ⟨m, hm, hs⟩ := h k
      refine ⟨m - k, ?_⟩
      rw [Nat.add_sub_of_le hm]
      exact hs

/-- Lentil's strong fairness of the non-stuttering steps of `A` is Typed TLA's `SF(A)`. -/
theorem strong_fairness_iff (A : S → S → Prop) (b : Behavior S) :
    strong_fairness (NonStutterStep A) b 0 ↔ StrongFair A b := by
  simp only [strong_fairness, always, tl_implies, eventually, tl_enabled, state_pred,
    action_pred, enabled, Nat.zero_add, StrongFair, Enabled]
  constructor
  · intro h
    by_cases hc : ∃ k, ∀ m, m ≥ k → ¬ ∃ s', NonStutterStep A (b m) s'
    · exact Or.inl hc
    · right
      intro k'
      have hinf : ∀ k, ∃ m, m ≥ k ∧ ∃ s', NonStutterStep A (b m) s' := by
        intro k
        refine Classical.byContradiction fun hn => hc ⟨k, fun m hmk he => hn ⟨m, hmk, he⟩⟩
      obtain ⟨j, hj⟩ := h k' (fun j => by
        obtain ⟨m, hm, he⟩ := hinf (k' + j)
        refine ⟨m - (k' + j), ?_⟩
        rw [Nat.add_sub_of_le hm]
        exact he)
      exact ⟨k' + j, by omega, hj⟩
  · rintro (⟨K, hK⟩ | h) k hen
    · exfalso
      obtain ⟨l, hl⟩ := hen K
      exact hK (k + K + l) (by omega) hl
    · obtain ⟨m, hm, hs⟩ := h k
      refine ⟨m - k, ?_⟩
      rw [Nat.add_sub_of_le hm]
      exact hs

/-- The stuttering steps are what separates the two: with `A` itself in place of
`NonStutterStep A`, Lentil's weak fairness can hold where Typed TLA's fails. -/
theorem weak_fairness_stutter_counterexample :
    weak_fairness (fun (_ _ : Bool) => True) (fun _ => false) 0 ∧
      ¬ WeakFair (fun (_ _ : Bool) => True) (fun _ => false) := by
  refine ⟨fun _ _ => ⟨0, trivial⟩, ?_⟩
  rintro (h | h)
  · obtain ⟨m, _, hm⟩ := h 0
    exact hm ⟨true, trivial, Bool.noConfusion⟩
  · obtain ⟨m, _, _, hne⟩ := h 0
    exact hne rfl

end Composed
