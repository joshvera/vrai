/-
`World.Refines` (`ExplicitComplete.lean`) is the behavioural refinement it stands for.

`World.Behavioural` is fair stuttering refinement in the TLA+ sense, read on the dumped
graphs: the concrete graph has an initial node, and every concrete behaviour (`Init ∧
□[Next]`) that is fair in every helper instance has an abstract behaviour (`Init ∧ □[Next]`
of the abstract graph) that is fair in every spec instance and equals the image of the
concrete one up to stuttering (`StutterExpands`, the conclusion of `certify_sound`).
`refines_iff_behavioural` shows the simulation-shaped `Refines` equivalent to it, so
`certify_iff_behavioural`: a certificate passes exactly when the dumped refinement holds.

The converse direction needs fair behaviours through any reachable step. They come from the
certificate machinery itself: the World with the same concrete side, the identity as mapping
and no spec fairness refines trivially, so it has a certificate (`certify_complete`), and its
fair extension (`certify_fair_extension`) is one of the concrete side, which it shares.
Std only, Lean 4.36.
-/
import Cert.ExplicitComplete

namespace TlcCert

open LeslieSim

namespace World

variable (w : World)

/-- Fair stuttering refinement of the dumped graphs (the conclusion of `certify_sound`), with
    the concrete graph required to have an initial node. -/
def Behavioural : Prop :=
  w.c.init.size ≠ 0 ∧
  ∀ e : exec Nat, w.concrete.toSpec.safety_stutter e → (∀ k, fairness (w.sf k) (w.H k) e) →
    ∃ ea, w.abstract.toSpec.safety_stutter ea ∧
      (∃ g, StutterExpands g (fun n => ea n) (fun k => w.f (e k))) ∧
      ∀ i, weak_fairness (w.A i) ea ∧ (w.spec[i].strong = true → strong_fairness (w.A i) ea)

theorem safety_iff {S : FairSpec Nat} {e : exec Nat} :
    S.toSpec.safety_stutter e ↔ S.init (e 0) ∧ ∀ n, S.next (e n) (e (n + 1)) ∨ e n = e (n + 1) := by
  simp [Spec.safety_stutter, tla_and, state_pred, always, action_pred, exec.drop]

/-- The concrete side alone: the identity as mapping (below `c.bound`), the concrete graph as
    the abstract one, no spec fairness. -/
def self : World :=
  { w with a := w.c, map := Array.range w.c.bound, spec := #[] }

theorem self_f {s : Nat} (h : s < w.c.bound) : w.self.f s = s := by
  simp [World.f, self, Array.getD, h]

theorem self_reachable {s : Nat} (h : w.self.Reachable s) : w.Reachable s := by
  induction h with
  | init h => exact .init h
  | step _ hst ih => exact .step ih hst

theorem self_refines (hn : w.c.init.size ≠ 0) : w.self.Refines where
  init := fun s h => by
    have hr : w.Reachable s := .init h
    rw [self_f w hr.lt]
    exact h
  step := fun s t hr' hst => by
    have hr := self_reachable w hr'
    have ht : w.Reachable t := .step hr hst
    left
    rw [self_f w hr.lt, self_f w ht.lt]
    exact hst
  nonempty := hn
  live := fun _ _ _ i => absurd i.2 (by simp [self])

/-- Every finite concrete path extends to a fair concrete behaviour. -/
theorem fair_extension (hn : w.c.init.size ≠ 0) (e₀ : exec Nat)
    (he₀ : w.concrete.toSpec.safety_stutter e₀) (N : Nat) :
    ∃ e, (∀ t, t ≤ N → e t = e₀ t) ∧ w.concrete.toSpec.safety_stutter e ∧
      ∀ k, fairness (w.sf k) (w.H k) e := by
  obtain ⟨F, hF⟩ := certify_complete w.self (self_refines w hn)
  exact certify_fair_extension w.self F hF e₀ he₀ N

/-- A reachable node is the last of a finite concrete path. -/
theorem reach_path {s : Nat} (h : w.Reachable s) :
    ∃ e₀ : exec Nat, ∃ N, w.concrete.toSpec.safety_stutter e₀ ∧ e₀ N = s ∧
      ∀ t, N ≤ t → e₀ t = s := by
  induction h with
  | @init s h0 =>
    exact ⟨fun _ => s, 0, safety_iff.2 ⟨h0, fun _ => Or.inr rfl⟩, rfl, fun _ _ => rfl⟩
  | @step s t _ hst ih =>
    obtain ⟨e₀, N, he, hN, hafter⟩ := ih
    refine ⟨fun n => if n ≤ N then e₀ n else t, N + 1, ?_, by simp [Nat.not_succ_le_self],
      fun n hn => ?_⟩
    · obtain ⟨h0, hs⟩ := safety_iff.1 he
      refine safety_iff.2 ⟨by simpa using h0, fun n => ?_⟩
      by_cases h1 : n + 1 ≤ N
      · simp [h1, Nat.le_of_succ_le h1, hs n]
      · by_cases h2 : n ≤ N
        · have : n = N := by omega
          subst this
          simp [hN, hst, Nat.not_succ_le_self]
        · simp [h1, h2]
    · simp [show ¬ n ≤ N by omega]

/-- In a stutter expansion, a change between two consecutive observations is a change between
    two consecutive points of the expansion. -/
theorem stutter_change {τ : Type} {g : Nat → Nat} {y x : Nat → τ}
    (h : StutterExpands g y x) (k : Nat) (hne : x k ≠ x (k + 1)) :
    ∃ m, y m = x k ∧ y (m + 1) = x (k + 1) := by
  obtain ⟨-, gs, gx, gb⟩ := h
  have hlen := gs k
  -- The first point of block `k` that shows `x (k + 1)` follows one that shows `x k`.
  have key : ∀ j, g k + j ≤ g (k + 1) → y (g k + j) = x (k + 1) →
      ∃ m, y m = x k ∧ y (m + 1) = x (k + 1) := by
    intro j
    induction j with
    | zero => intro _ h0; rw [Nat.add_zero, gx] at h0; exact absurd h0 hne
    | succ j ih =>
      intro hle hj
      by_cases hprev : y (g k + j) = x (k + 1)
      · exact ih (by omega) hprev
      · refine ⟨g k + j, ?_, by rw [show g k + j + 1 = g k + (j + 1) by omega]; exact hj⟩
        rcases (gb k (g k + j) (by omega) (by omega)).1 with h1 | h1
        · exact h1
        · exact absurd h1 hprev
  exact key (g (k + 1) - g k) (by omega)
    (by rw [show g k + (g (k + 1) - g k) = g (k + 1) by omega]; exact gx _)

theorem behavioural_of_refines (R : w.Refines) : w.Behavioural := by
  obtain ⟨F, hF⟩ := certify_complete w R
  exact ⟨R.nonempty, fun e he hf => certify_sound w F hF e he hf⟩

theorem refines_of_behavioural (B : w.Behavioural) : w.Refines := by
  obtain ⟨hn, hB⟩ := B
  refine ⟨fun s h0 => ?_, fun s t hr hst => ?_, hn, fun e he hf i => ?_⟩
  · obtain ⟨e, he0, hsafe, hfair⟩ :=
      fair_extension w hn (fun _ => s) (safety_iff.2 ⟨h0, fun _ => Or.inr rfl⟩) 0
    obtain ⟨ea, hea, ⟨g, hg⟩, -⟩ := hB e hsafe hfair
    have h1 : ea (g 0) = w.f (e 0) := hg.2.2.1 0
    rw [hg.1, he0 0 (Nat.le_refl _)] at h1
    rw [← h1]
    exact (safety_iff.1 hea).1
  · obtain ⟨e₀, N, he₀, hN, -⟩ := reach_path w hr
    let e₁ : exec Nat := fun n => if n ≤ N then e₀ n else t
    have he₁ : w.concrete.toSpec.safety_stutter e₁ := by
      obtain ⟨h0, hs⟩ := safety_iff.1 he₀
      refine safety_iff.2 ⟨by simpa [e₁] using h0, fun n => ?_⟩
      by_cases h1 : n + 1 ≤ N
      · simp [e₁, h1, Nat.le_of_succ_le h1, hs n]
      · by_cases h2 : n ≤ N
        · have : n = N := by omega
          subst this
          simp [e₁, hN, hst, Nat.not_succ_le_self]
        · simp [e₁, h1, h2]
    obtain ⟨e, hpre, hsafe, hfair⟩ := fair_extension w hn e₁ he₁ (N + 1)
    have hs : e N = s := by rw [hpre N (by omega)]; simp [e₁, hN]
    have ht : e (N + 1) = t := by rw [hpre (N + 1) (Nat.le_refl _)]; simp [e₁, Nat.not_succ_le_self]
    by_cases hft : w.f t = w.f s
    · exact Or.inr hft
    · left
      obtain ⟨ea, hea, ⟨g, hg⟩, -⟩ := hB e hsafe hfair
      have hne : (fun k => w.f (e k)) N ≠ (fun k => w.f (e k)) (N + 1) := by
        simp only [hs, ht]; exact fun h => hft h.symm
      obtain ⟨m, hm, hm1⟩ := stutter_change hg N hne
      simp only [hs, ht] at hm hm1
      rcases (safety_iff.1 hea).2 m with h | h
      · rw [hm, hm1] at h; exact h
      · rw [hm, hm1] at h; exact absurd h.symm hft
  · obtain ⟨ea, -, ⟨g, hg⟩, hfair⟩ := hB e he hf
    refine fairness_of_stutterExpands (w.A_irrefl i) hg _ ?_
    have := hfair i
    generalize w.spec[i].strong = b at this
    cases b with
    | false => exact this.1
    | true => exact this.2 rfl

/-- **`Refines` is fair stuttering refinement of the dumped graphs.** -/
theorem refines_iff_behavioural : w.Refines ↔ w.Behavioural :=
  ⟨w.behavioural_of_refines, w.refines_of_behavioural⟩

/-- TLA+ `Spec => Abs!Spec` read literally: the image itself is an abstract behaviour. -/
def Direct : Prop :=
  ∀ e : exec Nat, w.concrete.toSpec.safety_stutter e → (∀ k, fairness (w.sf k) (w.H k) e) →
    w.abstract.toSpec.safety_stutter (fun n => w.f (e n)) ∧
    ∀ i : w.I, fairness w.spec[i].strong (w.A i) (fun t => w.f (e t))

theorem reach_of_safe {e : exec Nat} (he : w.concrete.toSpec.safety_stutter e) :
    ∀ n, w.Reachable (e n) := by
  obtain ⟨h0, hs⟩ := safety_iff.1 he
  intro n
  induction n with
  | zero => exact .init h0
  | succ n ih =>
    rcases hs n with h | h
    · exact .step ih h
    · rw [← h]; exact ih

theorem behavioural_iff_direct : w.Behavioural ↔ w.c.init.size ≠ 0 ∧ w.Direct := by
  constructor
  · intro B
    have R := w.refines_of_behavioural B
    refine ⟨R.nonempty, fun e he hf => ⟨?_, R.live e he hf⟩⟩
    obtain ⟨h0, hs⟩ := safety_iff.1 he
    refine safety_iff.2 ⟨R.init _ h0, fun n => ?_⟩
    rcases hs n with h | h
    · rcases R.step _ _ (reach_of_safe w he n) h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.symm
    · right; show w.f (e n) = w.f (e (n+1)); rw [← h]
  · rintro ⟨hn, D⟩
    refine ⟨hn, fun e he hf => ?_⟩
    obtain ⟨hs, hl⟩ := D e he hf
    refine ⟨_, hs, ⟨id, rfl, fun k => Nat.lt_succ_self k, fun _ => rfl, fun k n h1 h2 => ?_⟩, fun i => ?_⟩
    · have : n = k := by simp at h1 h2; omega
      subst this
      exact ⟨Or.inl rfl, fun _ => rfl⟩
    · have := hl i
      generalize w.spec[i].strong = b at this
      cases b with
      | false => exact ⟨this, fun h => by cases h⟩
      | true => exact ⟨wf_of_sf this, fun _ => this⟩
end World

/-- **Some certificate passes exactly when the dumped refinement holds**, in the behavioural
    sense of TLA+ (fair stuttering refinement, with an initial state). -/
theorem certify_iff_behavioural (w : World) : (∃ F : File, certify w F = true) ↔ w.Behavioural :=
  (certify_iff_refines w).trans w.refines_iff_behavioural

/-- **Completeness, read as TLA+'s `Spec ⇒ Abs!Spec` under the mapping.** Some certificate
    passes exactly when the concrete graph has an initial node and the image of every
    helper-fair concrete behaviour is itself a fair abstract behaviour. -/
theorem certify_iff_direct (w : World) :
    (∃ F : File, certify w F = true) ↔ w.c.init.size ≠ 0 ∧ w.Direct :=
  (certify_iff_behavioural w).trans w.behavioural_iff_direct

end TlcCert
