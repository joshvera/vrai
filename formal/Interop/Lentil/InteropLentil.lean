import Lean
import Lentil.Basic
import Composed.Lentil
import Composed.LentilTLA
import Composed.Stutter
import Composed.LeslieBridge

/-!
# The Lentil transcription is Lentil

`Composed/Lentil.lean` transcribes Lentil's semantic definitions (verse-lab/Lentil 8626b0e,
`Lentil/Basic.lean`) because Lentil cannot be imported on Lean 4.36. This package builds on
Lean 4.35 against Lentil at that commit. What is proved:

* **Definitions.** Each of the seventeen transcribed definitions (`exec`, `pred`, `action`,
  `state_pred`, `action_pred`, `tl_implies`, `later`, `tl_not`, `tl_and`, `tl_or`, `always`,
  `eventually`, `enabled`, `tl_enabled`, `leads_to`, `weak_fairness`, `strong_fairness`)
  equals the original by `rfl`, at any `σ : Type u`.
* **Theorems of `Composed/Lentil.lean`.** All six are restated on Lentil's originals:
  `always_iff`, `eventually_iff`, `leads_to_iff`, `weak_fairness_iff`, `strong_fairness_iff`,
  `weak_fairness_stutter_counterexample`. They relate Lentil to Typed TLA, whose behaviours
  have states in `Type`, so they are at `S : Type`.
* **Other modules.** `Composed/LentilTLA.lean`, `Composed/Stutter.lean` and
  `Composed/LeslieBridge.lean` are stated on the transcription; this package compiles all
  three on Lean 4.35. Restated on the originals:
  `weak_fairness_iff_of_irrefl`, `strong_fairness_iff_of_irrefl`,
  `weak_fairness_divStutter_counterexample` (`Stutter.lean`) and `wf_iff`, `sf_iff`
  (`LentilTLA.lean`, where `angle` is the transcription's own addition). Their other theorems
  and those of `LeslieBridge.lean` are not restated; each transfers by the `*_eq` equations
  here.

Veil pins Lentil 61e533f, not 8626b0e. `formal/Interop/Veil` proves the same seventeen
equations against that commit.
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

/-- `Composed.lentil_always_iff`, stated on Lentil's own `always`. -/
theorem always_iff (P : S → Prop) (b : TypedTLA.Behavior S) :
    Lentil.always (Lentil.state_pred P) b 0 ↔ TypedTLA.Satisfies b (.always (.state P)) :=
  Composed.lentil_always_iff P b

/-- `Composed.lentil_eventually_iff`, stated on Lentil's own `eventually`. -/
theorem eventually_iff (P : S → Prop) (b : TypedTLA.Behavior S) :
    Lentil.eventually (Lentil.state_pred P) b 0 ↔
      TypedTLA.Satisfies b (.eventually (.state P)) :=
  Composed.lentil_eventually_iff P b

/-- `Composed.weak_fairness_stutter_counterexample`, stated on Lentil's own `weak_fairness`:
with `A` itself in place of `NonStutterStep A`, it can hold where Typed TLA's fails. -/
theorem weak_fairness_stutter_counterexample :
    Lentil.weak_fairness (fun (_ _ : Bool) => True) (fun _ => false) 0 ∧
      ¬ TypedTLA.WeakFair (fun (_ _ : Bool) => True) (fun _ => false) :=
  Composed.weak_fairness_stutter_counterexample

/-! ## `Composed/Stutter.lean` and `Composed/LentilTLA.lean`, on Lentil's definitions -/

/-- `Composed.weak_fairness_iff_of_irrefl`, stated on Lentil's own `weak_fairness`. -/
theorem weak_fairness_iff_of_irrefl {A : S → S → Prop} (hA : ∀ s, ¬ A s s)
    (b : TypedTLA.Behavior S) : Lentil.weak_fairness A b 0 ↔ TypedTLA.WeakFair A b :=
  Composed.weak_fairness_iff_of_irrefl hA b

/-- `Composed.strong_fairness_iff_of_irrefl`, stated on Lentil's own `strong_fairness`. -/
theorem strong_fairness_iff_of_irrefl {A : S → S → Prop} (hA : ∀ s, ¬ A s s)
    (b : TypedTLA.Behavior S) : Lentil.strong_fairness A b 0 ↔ TypedTLA.StrongFair A b :=
  Composed.strong_fairness_iff_of_irrefl hA b

/-- `Composed.weak_fairness_divStutter_counterexample`, stated on Lentil's own
`weak_fairness`: a divergent step read as a stutter changes it, and not Typed TLA's. -/
theorem weak_fairness_divStutter_counterexample :
    Lentil.weak_fairness
        (Composed.stutterAt Composed.setOrSpin.toTransition Composed.setOrSpin.Diverges)
        (fun _ => false) 0 ∧
      ¬ Lentil.weak_fairness Composed.setOrSpin.toTransition (fun _ => false) 0 ∧
      ¬ TypedTLA.WeakFair Composed.setOrSpin.toTransition (fun _ => false) ∧
      ¬ TypedTLA.WeakFair
        (Composed.stutterAt Composed.setOrSpin.toTransition Composed.setOrSpin.Diverges)
        (fun _ => false) :=
  Composed.weak_fairness_divStutter_counterexample

/-- `Composed.wf_iff`: Lentil's own `weak_fairness` of `⟨A⟩_v` is Typed TLA's. -/
theorem wf_iff {τ : Type} (v : S → τ) (A : S → S → Prop) (e : TypedTLA.Behavior S) :
    Lentil.weak_fairness (Composed.Lentil.angle v A) e 0 ↔
      TypedTLA.WeakFair (Composed.Lentil.angle v A) e :=
  Composed.wf_iff v A e

/-- `Composed.sf_iff`: Lentil's own `strong_fairness` of `⟨A⟩_v` is Typed TLA's. -/
theorem sf_iff {τ : Type} (v : S → τ) (A : S → S → Prop) (e : TypedTLA.Behavior S) :
    Lentil.strong_fairness (Composed.Lentil.angle v A) e 0 ↔
      TypedTLA.StrongFair (Composed.Lentil.angle v A) e :=
  Composed.sf_iff v A e

end InteropLentil

/-! ## Axioms

Every constant in this package's namespace is checked, not a hand-kept list: the build fails
if one depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
(`sorryAx` included). One line is logged per theorem, in the format of `#print axioms`. -/

open Lean Elab Command in
run_cmd
  let ns := `InteropLentil
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n then acc.push n else acc
  let mut bad : Array MessageData := #[]
  let mut theorems := 0
  for n in names.qsort Name.lt do
    let axioms := (← collectAxioms n).qsort Name.lt
    unless axioms.all allowed.contains do
      bad := bad.push m!"'{n}' depends on axioms: {axioms.toList}"
    if ((← getEnv).find? n matches some (.thmInfo _)) && !n.isInternalDetail then
      theorems := theorems + 1
      if axioms.isEmpty then logInfo m!"'{n}' does not depend on any axioms"
      else logInfo m!"'{n}' depends on axioms: {axioms.toList}"
  if theorems == 0 then throwError "no theorem in namespace {ns}"
  unless bad.isEmpty do
    throwError "axioms other than {allowed}:{indentD (MessageData.joinSep bad.toList "\n")}"
