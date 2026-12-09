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
* `StutterExpands.stutterEquiv`: the observation relation of `FairObsSim` is Typed TLA's
  stuttering equivalence, so stutter-invariant properties of observations transfer
  (`stutterExpands_formula`).
* `spec_simulation`: forward simulation, one concrete step to any number of abstract steps,
  on `spec`, with `f 0 = 0` and `f` strictly increasing (via `ObsSim.refines`).
* `spec_fair_simulation`: observations up to stuttering and `WF_v`/`SF_v` transfer from
  concrete progress (`FairObsSim.refines`), on `spec` with `Lentil.angle`.
* `spec_wf_simulation`: end to end in Lentil terms: concrete `WF_w(B i)` gives abstract
  `WF_v(A i)` and equal stutter-invariant properties of the observations.
-/

namespace Composed.Leslie

/-- Index of the block `[f k, f (k+1))` containing `n`. -/
private def blk (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if f (blk f n + 1) ≤ n + 1 then blk f n + 1 else blk f n

private theorem blk_spec {f : Nat → Nat} (h0 : f 0 = 0) (hf : ∀ k, f k < f (k + 1)) :
    ∀ n, f (blk f n) ≤ n ∧ n < f (blk f n + 1)
  | 0 => ⟨by simp [blk, h0], by have := hf 0; simp only [blk]; omega⟩
  | n + 1 => by
    have ih := blk_spec h0 hf n
    simp only [blk]; split
    · rename_i h; exact ⟨h, by have := hf (blk f n + 1); omega⟩
    · omega

open Classical in
/-- Leslie-side `StutterExpands` is Typed TLA's `StutterRefines`. -/
theorem StutterExpands.stutterRefines {O : Type} {f : Nat → Nat} {y x : Nat → O}
    (h : StutterExpands f y x) : TypedTLA.StutterRefines y x := by
  obtain ⟨h0, hf, hy, hb⟩ := h
  have hs := blk_spec h0 hf
  have hmono : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih => have := hf m; exact Nat.le_trans ih (Nat.le_of_lt this)
  let g : Nat → Nat := fun n =>
    if y n = x (blk f n + 1) ∧ x (blk f n) ≠ x (blk f n + 1) then blk f n + 1 else blk f n
  have hstart : ∀ n k, blk f n = k → f k = n → g n = k := by
    intro n k hk hfk
    have : y n = x k := by rw [← hfk]; exact hy k
    simp only [g, hk]
    split
    · rename_i hc; exact absurd (this.symm.trans hc.1) hc.2
    · rfl
  refine ⟨g, ⟨hstart 0 0 rfl h0, fun n => ?_, fun n => ?_⟩, fun n => ?_⟩
  · have hn := hs n
    by_cases hnew : f (blk f n + 1) ≤ n + 1
    · have hk : blk f (n + 1) = blk f n + 1 := by simp [blk, hnew]
      have := hstart (n + 1) _ hk (by omega)
      rw [this]; simp only [g]; split <;> simp
    · have hk : blk f (n + 1) = blk f n := by simp [blk, hnew]
      simp only [g, hk]
      by_cases hc : y n = x (blk f n + 1) ∧ x (blk f n) ≠ x (blk f n + 1)
      · have := (hb _ n hn.1 hn.2).2 hc.1
        simp [hc, this]
      · simp only [hc, ite_false]; split <;> simp
  · refine ⟨f n, ?_⟩
    have hn := hs (f n)
    have : n ≤ blk f (f n) := by
      apply Classical.byContradiction; intro hlt
      have := hmono (blk f (f n) + 1) n (by omega); omega
    simp only [g]; split <;> omega
  · have hn := hs n
    have := (hb _ n hn.1 hn.2).1
    simp only [g]; split
    · rename_i hc; exact hc.1
    · rename_i hc
      rcases this with h | h
      · exact h
      · by_cases hx : x (blk f n) = x (blk f n + 1)
        · rw [hx]; exact h
        · exact absurd ⟨h, hx⟩ hc

theorem StutterExpands.stutterEquiv {O : Type} {f : Nat → Nat} {y x : Nat → O}
    (h : StutterExpands f y x) : TypedTLA.StutterEquiv y x :=
  ⟨x, h.stutterRefines, id, ⟨rfl, fun _ => Or.inr rfl, fun n => ⟨n, Nat.le_refl n⟩⟩, fun _ => rfl⟩

end Composed.Leslie

namespace Composed

open TypedTLA

variable {σ τ O V W : Type}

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

/-- `spec_fair_simulation` for a concrete relation that already allows stutters. -/
private theorem spec_fair_simulation_refl {ι : Type} (sim : Leslie.FairObsSim σ τ O ι)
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


theorem angle_eq {X V : Type} (A : X → X → Prop) (v : X → V) :
    Leslie.angle A v = Lentil.angle v A := rfl

theorem enabled_eq {X : Type} (a : X → X → Prop) : Leslie.enabled a = Lentil.enabled a := rfl

/-- For `⟨A⟩_v`, Typed TLA's `Enabled` (a non-stuttering step) and Leslie's `enabled` agree: a
step that changes `v` does not stutter. -/
theorem enabled_angle {X V : Type} (v : X → V) (A : X → X → Prop) (s : X) :
    Enabled (Lentil.angle v A) s ↔ Leslie.enabled (Lentil.angle v A) s :=
  ⟨fun ⟨s', h, _⟩ => ⟨s', h⟩, fun ⟨s', h⟩ => ⟨s', h, fun e => h.2 (congrArg v e)⟩⟩

/-- Stutter-invariant properties of the observations transfer through `StutterExpands`. -/
theorem stutterExpands_formula {f : Nat → Nat} {y x : Behavior O}
    (h : Leslie.StutterExpands f y x) (φ : TemporalFormula O) :
    φ.toLentil y 0 ↔ φ.toLentil x 0 :=
  toLentil_stutter φ h.stutterEquiv

/-- **Forward simulation on `spec`.** If `R` relates initial states and each concrete step
to a path of abstract steps (possibly empty), every concrete behaviour has an abstract one
related to it at `f 0 = 0 < f 1 < …`. Invariant transfer only; for trace inclusion use
observations (`spec_fair_simulation` with `ι := Empty`). Concrete stutters need no
obligation. -/
theorem spec_simulation {M_c : TransitionSystem σ} {M_a : TransitionSystem τ} {R : σ → τ → Prop}
    (init_sim : ∀ s, M_c.init s → ∃ a, M_a.init a ∧ R s a)
    (step_sim : ∀ s s' a, R s a → M_c.next s s' → ∃ a', Leslie.Star M_a.next a a' ∧ R s' a')
    (e : Behavior σ) (he : Lentil.spec M_c.init M_c.next e 0) :
    ∃ ea : Behavior τ, Lentil.spec M_a.init M_a.next ea 0 ∧
      ∃ f : Nat → Nat, f 0 = 0 ∧ (∀ k, f k < f (k + 1)) ∧ ∀ k, R (e k) (ea (f k)) := by
  have star : ∀ a a', Leslie.Star M_a.next a a' →
      Leslie.Star (Leslie.IStep M_a.next (fun _ : τ => ())) a a' := by
    intro a a' h
    induction h with
    | refl => exact .refl
    | step h _ ih => exact .step ⟨h, rfl⟩ ih
  let sim : Leslie.ObsSim σ τ Unit :=
    { concrete := ⟨M_c.init, Lentil.square id M_c.next, []⟩
      abstract := ⟨M_a.init, M_a.next, []⟩
      R := R, obs_c := fun _ => (), obs_a := fun _ => ()
      init_sim := init_sim
      R_obs := fun _ _ _ => rfl
      step_sim := fun s s' a hr hs => by
        rcases hs with hs | hs
        · obtain ⟨a', h, hr'⟩ := step_sim s s' a hr hs
          exact ⟨a', Or.inl (star _ _ h), hr'⟩
        · exact ⟨a, Or.inl .refl, (show s' = s from hs) ▸ hr⟩ }
  obtain ⟨ea, hs, f, hx, hr⟩ := sim.refines e ((spec_iff_safety _ _ e).1 he)
  exact ⟨ea, (spec_iff_safety_stutter _ _ ea).2 hs, f, hx.1, hx.2.1, hr⟩

/-- **Fair simulation with observations on `spec`.** Leslie's `FairObsSim` on a concrete
relation without stutters; `spec_fair_simulation` closes it under stuttering and matches each
concrete stutter with an abstract one. `hC` (no fair concrete action is a stutter) holds for
any `⟨B⟩_w`. Every behaviour of the concrete `spec` gets an abstract `spec` behaviour with the
same observations up to stuttering, related at the matched points, and satisfying
`WF_v(A i)`/`SF_v(A i)` wherever the concrete side makes progress. -/
theorem spec_fair_simulation {ι : Type} (sim : Leslie.FairObsSim σ τ O ι)
    (hC : ∀ i s, ¬ sim.C i s s)
    (A : ι → τ → τ → Prop) (v : τ → V) (hA : ∀ i, sim.A i = Lentil.angle v (A i))
    (e : Behavior σ) (he : Lentil.spec sim.concrete.init sim.concrete.next e 0) :
    ∃ ea : Behavior τ, Lentil.spec sim.abstract.init sim.abstract.next ea 0 ∧
      ∃ f, Leslie.StutterExpands f (fun n => sim.obs_a (ea n)) (fun k => sim.obs_c (e k)) ∧
        (∀ k, sim.R (e k) (ea (f k))) ∧
        (∀ i, Leslie.Progress (sim.Q i) (sim.C i) e → Lentil.wf v (A i) ea 0) ∧
        (∀ i, Leslie.SProgress (sim.Q i) (sim.C i) e → Lentil.sf v (A i) ea 0) := by
  let sim' : Leslie.FairObsSim σ τ O ι :=
    { sim with
      concrete := ⟨sim.concrete.init, Lentil.square id sim.concrete.next, []⟩
      init_sim := sim.init_sim
      step_seg := fun s s' a hr hs => by
        rcases hs with hs | hs
        · exact sim.step_seg s s' a hr hs
        · cases (show s' = s from hs)
          refine ⟨a, 1, _, hr, Leslie.Seg.single (Or.inr rfl), fun i hc => absurd hc (hC i s),
            fun i j hj hen => Or.inl (sim.wf_reflect i s a hr ?_)⟩
          have : j = 0 := by omega
          subst this; simpa using hen }
  exact spec_fair_simulation_refl sim' (fun s => Or.inr rfl) A v hA e
    ((spec_iff_safety_stutter _ _ e).2 ((spec_iff_safety_stutter _ _ e).1 he |> fun h =>
      ⟨h.1, Leslie.always_action_iff.2 fun k => (Leslie.always_action_iff.1 h.2 k).imp Or.inl id⟩))

/-- End to end, one-to-one `WF_v`: concrete `WF_w(B i)` gives abstract `WF_v(A i)` and equal
stutter-invariant observation properties. -/
theorem spec_wf_simulation {ι : Type} (sim : Leslie.FairObsSim σ τ O ι)
    (A : ι → τ → τ → Prop) (v : τ → V) (hA : ∀ i, sim.A i = Lentil.angle v (A i))
    (B : ι → σ → σ → Prop) (w : σ → W) (hB : ∀ i, sim.C i = Lentil.angle w (B i))
    (hQ : ∀ i, sim.Q i = Leslie.enabled (sim.C i))
    (e : Behavior σ) (he : Lentil.spec sim.concrete.init sim.concrete.next e 0)
    (hwf : ∀ i, Lentil.wf w (B i) e 0) :
    ∃ ea : Behavior τ, Lentil.spec sim.abstract.init sim.abstract.next ea 0 ∧
      (∀ i, Lentil.wf v (A i) ea 0) ∧
      ∀ φ : TemporalFormula O,
        φ.toLentil (mapBehavior sim.obs_a ea) 0 ↔ φ.toLentil (mapBehavior sim.obs_c e) 0 := by
  obtain ⟨ea, hs, f, hx, -, hw, -⟩ := spec_fair_simulation sim
    (fun i s hc => by rw [hB] at hc; exact hc.2 rfl) A v hA e he
  refine ⟨ea, hs, fun i => hw i ?_, fun φ => stutterExpands_formula hx φ⟩
  rw [hQ, hB]
  exact Leslie.progress_of_wf ((wf_iff_leslie w (B i) e).1 (hwf i))

end Composed
