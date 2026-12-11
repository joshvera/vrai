import Composed.Examples.NetEffect
import Composed.EffectSubst
import Discipline.BridgeTokenRing
import Discipline.BridgeTokenRingSlot
import Discipline.BridgeSubst

/-!
# Scope of `ESimW`, the hypothesis of `errFree_subst` and `ir_errFree_subst`

`Prog.ESimW R h₁ h₂` (`Composed/EffectSubst.lean:231`) is the extra hypothesis of
`EModel.errFree_subst` (`:594`), `Discipline.ir_errFree_subst` (`BridgeSubst.lean:72`) and
`Pipeline.FxModel.errFree_subst`. No declaration in the repository proves `ESimW` of any
handler pair. Two facts about it:

* `esimW_iff_of_errFree`: against a model handler with no failing run (the bag and fifo
  networks of `NetEffect`, which report a dropped send as a value), `ESimW` says exactly that
  the driver has no failing run at a related state. `errFree_subst` then turns "no operation
  of the driver fails" into "no action of the workload over the driver fails".
* `slot_not_esimW`: the one driver in the repository that is not the model's handler, the
  one-slot table network of `Discipline/TokenRingSlot.lean`, does not satisfy `ESimW` against
  the IR's handler: a table driver fails on every operation it has no row for, at every state,
  and `ESimW` is asked at every related state, reachable or not.
-/

namespace Discipline.ESimWScope

open Composed Composed.Prog

/-- **Against an error-free model handler, `ESimW` is "the driver never fails".** -/
theorem esimW_iff_of_errFree {E : Type → Type} {ε σ₁ σ₂ : Type} {R : σ₁ → σ₂ → Prop}
    {h₁ : Handler E σ₁ ε} {h₂ : Handler E σ₂ ε}
    (h₂ok : ∀ β (c : E β) s e s', ¬ (h₂ β c).Run s (.err e s')) :
    ESimW R h₁ h₂ ↔
      ∀ β (c : E β) s₁ s₂ e s₁', R s₁ s₂ → ¬ (h₁ β c).Run s₁ (.err e s₁') := by
  constructor
  · intro hE β c s₁ s₂ e s₁' hR hr
    obtain ⟨e', s₂', h⟩ := hE β c s₁ s₂ e s₁' hR hr
    exact h₂ok β c s₂ e' s₂' h
  · intro h β c s₁ s₂ e s₁' hR hr
    exact (h β c s₁ s₂ e s₁' hR hr).elim

/-- The `NetEffect` bag never fails: a dropped send is a result, not an error. -/
theorem bag_errFree : ∀ β (c : Examples.NetEffect.Net β) s e s',
    ¬ (Examples.NetEffect.bag β c).Run s (.err e s') := by
  intro β c s e s' h
  cases c with
  | send d =>
    change (Act.bind (Act.modify fun n => n ++ [d]) fun _ =>
      (Act.pure (Except.ok ()) : Act (List Nat) Unit (Except Examples.NetEffect.NetErr Unit))).Run s (.err e s') at h
    rw [Act.run_bind] at h
    rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h, -⟩
    · cases Act.run_pure.1 h
    · cases Act.run_det.1 h
  | recv =>
    change (Act.bind Act.get fun n => Act.bind (Act.pick (.list n)) fun d =>
      Act.bind (Act.set (n.erase d)) fun _ => Act.pure d).Run s (.err e s') at h
    rw [Act.run_get_bind, Act.run_bind] at h
    rcases h with ⟨d, t, -, h⟩ | ⟨_, _, hp, -⟩
    · rw [Act.run_bind] at h
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h, -⟩
      · cases Act.run_pure.1 h
      · cases Act.run_set.1 h
    · obtain ⟨_, _, h⟩ := Act.run_pick.1 hp; cases h
  | pending =>
    change (Act.bind Act.get fun n => Act.pure (!n.isEmpty)).Run s (.err e s') at h
    rw [Act.run_get_bind] at h
    cases Act.run_pure.1 h

/-- So for any driver of the bag network, `ESimW` is "the driver never fails". -/
theorem bag_esimW_iff {σ₁ : Type} {R : σ₁ → List Nat → Prop}
    {h₁ : Handler Examples.NetEffect.Net σ₁ Unit} :
    ESimW R h₁ Examples.NetEffect.bag ↔
      ∀ β c s₁ s₂ e s₁', R s₁ s₂ → ¬ (h₁ β c).Run s₁ (.err e s₁') :=
  esimW_iff_of_errFree bag_errFree

end Discipline.ESimWScope

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed Composed.Prog

/-- **The one-slot driver does not satisfy `ESimW` against the IR's handler**, so
`ir_errFree_subst` does not apply to the only non-self driver in the repository. Witness: the
operation `fill`, which the slot answers with a harness failure and the IR's handler with a
result. -/
theorem slot_not_esimW : ¬ ESimW (fun s t => t = encS s) slot (hd (L.den c fuel)) := by
  intro hE
  have hr : (slot Val (.fill [] (.map []))).Run none (.err (.unsupported
      "the driver has no per-key carrier") none) := Act.run_det.2 rfl
  obtain ⟨e', s₂', h⟩ := hE Val (.fill [] (.map [])) none (encS none) _ none rfl hr
  change (Act.bind Act.get fun t =>
    Act.bind (Act.set (fillMap [] t)) fun _ => Act.pure P).Run (encS none) (.err e' s₂') at h
  rw [Act.run_get_bind, Act.run_bind] at h
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h, -⟩
  · cases Act.run_pure.1 h
  · cases Act.run_set.1 h

end Discipline.TokenRingBag

