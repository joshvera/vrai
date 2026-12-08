import Lentil.Basic
import Composed.Lentil

/-!
# The Lentil transcription is Lentil

`Composed/Lentil.lean` transcribes Lentil's semantic definitions (verse-lab/Lentil 8626b0e,
`Lentil/Basic.lean`) because Lentil cannot be imported on Lean 4.36. This package builds on
Lean 4.35 against Lentil at that commit and proves each transcribed definition equal to the
original, by `rfl`. So every theorem of `Composed/Lentil.lean` is a theorem about Lentil's own
definitions.
-/

namespace InteropLentil

universe u
variable {σ : Type u} {S : Type}

theorem exec_eq : Composed.Lentil.exec σ = Lentil.exec σ := rfl
theorem pred_eq : Composed.Lentil.pred σ = Lentil.pred σ := rfl
theorem action_eq : Composed.Lentil.action σ = Lentil.action σ := rfl

theorem state_pred_eq : @Composed.Lentil.state_pred σ = @Lentil.state_pred σ := rfl
theorem action_pred_eq : @Composed.Lentil.action_pred σ = @Lentil.action_pred σ := rfl
theorem tl_implies_eq : @Composed.Lentil.tl_implies σ = @Lentil.tl_implies σ := rfl
theorem later_eq : @Composed.Lentil.later σ = @Lentil.later σ := rfl
theorem tl_not_eq : @Composed.Lentil.tl_not σ = @Lentil.tl_not σ := rfl
theorem tl_and_eq : @Composed.Lentil.tl_and σ = @Lentil.tl_and σ := rfl
theorem tl_or_eq : @Composed.Lentil.tl_or σ = @Lentil.tl_or σ := rfl
theorem always_eq : @Composed.Lentil.always σ = @Lentil.always σ := rfl
theorem eventually_eq : @Composed.Lentil.eventually σ = @Lentil.eventually σ := rfl
theorem enabled_eq : @Composed.Lentil.enabled σ = @Lentil.enabled σ := rfl
theorem tl_enabled_eq : @Composed.Lentil.tl_enabled σ = @Lentil.tl_enabled σ := rfl
theorem leads_to_eq : @Composed.Lentil.leads_to σ = @Lentil.leads_to σ := rfl
theorem weak_fairness_eq :
    @Composed.Lentil.weak_fairness σ = @Lentil.weak_fairness σ := rfl
theorem strong_fairness_eq :
    @Composed.Lentil.strong_fairness σ = @Lentil.strong_fairness σ := rfl

/-- `Composed.weak_fairness_iff`, stated on Lentil's own `weak_fairness`. -/
theorem weak_fairness_iff (A : S → S → Prop) (b : TypedTLA.Behavior S) :
    Lentil.weak_fairness (TypedTLA.NonStutterStep A) b 0 ↔ TypedTLA.WeakFair A b :=
  Composed.weak_fairness_iff A b

/-- `Composed.strong_fairness_iff`, stated on Lentil's own `strong_fairness`. -/
theorem strong_fairness_iff (A : S → S → Prop) (b : TypedTLA.Behavior S) :
    Lentil.strong_fairness (TypedTLA.NonStutterStep A) b 0 ↔ TypedTLA.StrongFair A b :=
  Composed.strong_fairness_iff A b

/-- `Composed.lentil_leads_to_iff`, stated on Lentil's own `leads_to`. -/
theorem leads_to_iff (P Q : S → Prop) (b : TypedTLA.Behavior S) :
    Lentil.leads_to (Lentil.state_pred P) (Lentil.state_pred Q) b 0 ↔
      TypedTLA.Satisfies b (.leadsTo (.state P) (.state Q)) :=
  Composed.lentil_leads_to_iff P Q b

end InteropLentil

#print axioms InteropLentil.weak_fairness_iff
#print axioms InteropLentil.strong_fairness_iff
#print axioms InteropLentil.leads_to_iff
