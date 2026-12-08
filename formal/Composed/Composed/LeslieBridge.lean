import Composed.LentilTLA
import Composed.Leslie.ObsFair

/-!
# Leslie's simulation theorems on LentilTLA's specs

`Composed.Leslie.Sim` and `Composed.Leslie.ObsFair` are ports of the proofs on a copy of
Leslie's definitions (rupakm/leslie 58e58b2, `Leslie/Refinement.lean`), made in the thread
"Prove Leslie simulation soundness theorems" (`research/leslie-sim/`). Leslie's formulas are
read on a whole run (`exec → Prop`); Lentil's take an index too. This file connects them:

* `spec_iff_safety_stutter`: `spec init next` is Leslie's `safety_stutter`.
* `spec_iff_safety`: `spec init next` is Leslie's `safety` of `[next]_id`, which is the
  concrete side of Leslie's simulations.
* `wf_iff_leslie`, `sf_iff_leslie`: `wf v A` and `sf v A` are Leslie's `weak_fairness` and
  `strong_fairness` of `angle A v`.
* `spec_simulation`: forward simulation, one concrete step to any number of abstract steps
  (Leslie's `SimulationRel.soundness`), stated on `spec`. Concrete stutters need no
  obligation.
* `spec_fair_simulation`: the same with observations up to stuttering and transfer of
  `WF_v`/`SF_v` (`FairObsSim.refines`), stated on `spec` and `wf`/`sf`.
-/

namespace Composed

open TypedTLA

variable {σ τ O V : Type}

theorem spec_iff_safety_stutter (init : σ → Prop) (next : σ → σ → Prop) (e : Behavior σ) :
    Lentil.spec init next e 0 ↔ (Leslie.Spec.safety_stutter ⟨init, next, []⟩) e := by
  rw [spec_iff]
  simp only [Leslie.Spec.safety_stutter, Leslie.tla_and, Leslie.state_pred, NextOrStutter]
  constructor
  · rintro ⟨hi, hn⟩
    exact ⟨hi, fun k => (hn k).imp id Eq.symm⟩
  · rintro ⟨hi, hn⟩
    exact ⟨hi, fun k => (hn k).imp id Eq.symm⟩

theorem spec_iff_safety (init : σ → Prop) (next : σ → σ → Prop) (e : Behavior σ) :
    Lentil.spec init next e 0 ↔
      (Leslie.Spec.safety ⟨init, Lentil.square id next, []⟩) e := by
  rw [spec_iff]
  exact and_congr Iff.rfl (Iff.trans Iff.rfl
    (Leslie.always_action_iff (a := Lentil.square id next) (e := e)).symm)

theorem wf_iff_leslie (v : σ → V) (A : σ → σ → Prop) (e : Behavior σ) :
    Lentil.wf v A e 0 ↔ Leslie.weak_fairness (Leslie.angle A v) e := by
  show Lentil.weak_fairness (Lentil.angle v A) e 0 ↔ _
  simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually,
    Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred, Lentil.enabled, Lentil.angle,
    Leslie.weak_fairness, Leslie.always, Leslie.tla_implies, Leslie.eventually, Leslie.tla_enabled,
    Leslie.state_pred, Leslie.action_pred, Leslie.enabled, Leslie.angle, Leslie.exec.drop,
    Nat.zero_add, Nat.add_zero, Nat.add_assoc]

theorem sf_iff_leslie (v : σ → V) (A : σ → σ → Prop) (e : Behavior σ) :
    Lentil.sf v A e 0 ↔ Leslie.strong_fairness (Leslie.angle A v) e := by
  show Lentil.strong_fairness (Lentil.angle v A) e 0 ↔ _
  simp only [Lentil.strong_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually,
    Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred, Lentil.enabled, Lentil.angle,
    Leslie.strong_fairness, Leslie.always, Leslie.tla_implies, Leslie.eventually, Leslie.tla_enabled,
    Leslie.state_pred, Leslie.action_pred, Leslie.enabled, Leslie.angle, Leslie.exec.drop,
    Nat.zero_add, Nat.add_zero, Nat.add_assoc]

/-- **Forward simulation on `spec`.** If `R` relates initial states and each concrete
step to a path of abstract steps (possibly empty), every concrete behaviour has an abstract
behaviour related to it at a monotone sequence of points. -/
theorem spec_simulation {M_c : TransitionSystem σ} {M_a : TransitionSystem τ} {R : σ → τ → Prop}
    (init_sim : ∀ s, M_c.init s → ∃ a, M_a.init a ∧ R s a)
    (step_sim : ∀ s s' a, R s a → M_c.next s s' → ∃ a', Leslie.Star M_a.next a a' ∧ R s' a')
    (e : Behavior σ) (he : Lentil.spec M_c.init M_c.next e 0) :
    ∃ ea : Behavior τ, Lentil.spec M_a.init M_a.next ea 0 ∧
      ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, R (e k) (ea (f k)) := by
  let sim : Leslie.SimulationRel σ τ :=
    { concrete := ⟨M_c.init, Lentil.square id M_c.next, []⟩
      abstract := ⟨M_a.init, M_a.next, []⟩
      R := R
      init_sim := init_sim
      step_sim := fun s s' a hr hs => by
        rcases hs with hs | hs
        · exact step_sim s s' a hr hs
        · exact ⟨a, .refl, (show s' = s from hs) ▸ hr⟩ }
  obtain ⟨ea, hs, f, hf, hr⟩ := sim.soundness e ((spec_iff_safety _ _ e).1 he)
  exact ⟨ea, (spec_iff_safety_stutter _ _ ea).2 hs, f, hf, hr⟩

/-- **Fair simulation with observations on `spec`.** Given Leslie's `FairObsSim` whose
concrete next-state relation already allows stutters (`hrefl`; use `Lentil.square id next`)
and whose fair abstract actions are `⟨A i⟩_v`, every behaviour of the concrete `spec` has an
abstract `spec` behaviour with the same observations up to stuttering, related at the
matched points, and satisfying `WF_v(A i)`/`SF_v(A i)` wherever the concrete side makes
progress. -/
theorem spec_fair_simulation {ι : Type} (sim : Leslie.FairObsSim σ τ O ι)
    (hrefl : ∀ s, sim.concrete.next s s)
    (A : ι → τ → τ → Prop) (v : τ → V) (hA : ∀ i, sim.A i = Leslie.angle (A i) v)
    (e : Behavior σ) (he : Lentil.spec sim.concrete.init sim.concrete.next e 0) :
    ∃ ea : Behavior τ, Lentil.spec sim.abstract.init sim.abstract.next ea 0 ∧
      ∃ f, Leslie.StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        (∀ k, sim.R (e k) (ea (f k))) ∧
        (∀ i, Leslie.Progress (sim.Q i) (sim.C i) e → Lentil.wf v (A i) ea 0) ∧
        (∀ i, Leslie.SProgress (sim.Q i) (sim.C i) e → Lentil.sf v (A i) ea 0) := by
  have hs : (Leslie.Spec.safety sim.concrete) e := by
    have he' := (spec_iff sim.concrete.init sim.concrete.next e).1 he
    refine ⟨he'.1, Leslie.always_action_iff.2 fun k => ?_⟩
    rcases he'.2 k with h | h
    · exact h
    · rw [h]; exact hrefl _
  obtain ⟨ea, hsa, f, hx, hr, hw, hsf⟩ := sim.refines e hs
  refine ⟨ea, (spec_iff_safety_stutter _ _ ea).2 hsa, f, hx, hr, fun i hp => ?_, fun i hp => ?_⟩
  · exact (wf_iff_leslie v (A i) ea).2 (hA i ▸ hw i hp)
  · exact (sf_iff_leslie v (A i) ea).2 (hA i ▸ hsf i hp)

end Composed
