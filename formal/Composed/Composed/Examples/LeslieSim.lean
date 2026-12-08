import Composed.LeslieBridge

/-!
# Examples and counterexamples for the Leslie simulation theorems

Moved out of `Composed.Leslie.Sim` and `Composed.Leslie.ObsFair`: the counterexamples to
Leslie's backward invariant claim (rupakm/leslie 58e58b2), the image-finiteness
counterexample, a prophecy-style backward simulation, and the fairness examples.
-/

namespace Composed.Leslie

universe u v w x

/-- The invariant-transfer statement Leslie leaves as `sorry`. -/
def LeslieBackwardInvClaim : Prop :=
  ∀ (σ τ : Type) (sim : BackwardSimulationRel σ τ) (inv : τ → Prop),
    (∀ a, sim.abstract.init a → inv a) →
    (∀ a a', inv a → sim.abstract.next a a' → inv a') →
    ∀ (P : σ → Prop), (∀ s a, sim.R s a → inv a → P s) →
    pred_implies sim.concrete.safety (always (state_pred P))

/-- Counterexample 1: `R` relates only the initial state, so `step_sim` holds vacuously. -/
theorem leslie_backward_inv_false : ¬ LeslieBackwardInvClaim := by
  intro h
  let sim : BackwardSimulationRel Bool Unit :=
    { concrete := { init := fun s => s = false, next := fun _ s' => s' = true }
      abstract := { init := fun _ => True, next := fun _ _ => True }
      R := fun s _ => s = false
      init_sim := fun s hs => ⟨(), trivial, hs⟩
      step_sim := fun s s' a' hr hn => by simp_all }
  have := h Bool Unit sim (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun s => s = false) (fun _ _ hr _ => hr) (fun k => if k = 0 then false else true)
    ⟨rfl, always_action_iff.mpr (fun k => by simp [sim])⟩ 1
  simp [state_pred, exec.drop] at this

/-- Counterexample 2: even with totality, Leslie's forward-style init is too weak. The
    unreachable abstract state `true` is related to the concrete initial state. -/
theorem leslie_backward_inv_false_total :
    ∃ (sim : BackwardSimulationRel Nat Bool) (inv : Bool → Prop) (P : Nat → Prop),
      (∀ s, ∃ a, sim.R s a) ∧
      (∀ a, sim.abstract.init a → inv a) ∧
      (∀ a a', inv a → sim.abstract.next a a' → inv a') ∧
      (∀ s a, sim.R s a → inv a → P s) ∧
      ¬ pred_implies sim.concrete.safety (always (state_pred P)) := by
  refine ⟨{ concrete := { init := fun s => s = 0, next := fun s s' => s' = s + 1 }
            abstract := { init := fun a => a = false, next := fun a a' => a' = a }
            R := fun s a => (s = 0 ∧ a = false) ∨ a = true
            init_sim := fun s hs => ⟨false, rfl, Or.inl ⟨hs, rfl⟩⟩
            step_sim := fun s s' a' hr hn => by
              rcases hr with ⟨h0, _⟩ | rfl
              · simp at hn; omega
              · exact ⟨true, Star.refl, Or.inr rfl⟩ },
          fun a => a = false, fun s => s = 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact ⟨true, Or.inr rfl⟩
  · intro a h; exact h
  · intro a a' h h'; simp_all
  · intro s a hr hi; rcases hr with ⟨h, _⟩ | rfl
    · exact h
    · simp at hi
  · intro h
    have := h (fun k => k) ⟨rfl, always_action_iff.mpr (fun k => rfl)⟩ 1
    simp [state_pred, exec.drop] at this

/-- Image-finiteness cannot simply be dropped: an infinite-image backward simulation whose concrete
    side runs forever while every abstract behavior has a finite step budget. -/
theorem backward_needs_image_finite :
    ∃ sim : BackwardSim Nat (Nat × Nat), ∃ e, sim.concrete.safety e ∧
      ¬ ∃ ea, sim.abstract.safety_stutter ea ∧
          ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, sim.R (e k) (ea (f k)) := by
  refine ⟨{ concrete := { init := fun s => s = 0, next := fun s s' => s' = s + 1 }
            abstract := { init := fun a => a.1 = 0
                          next := fun a a' => a'.1 = a.1 + 1 ∧ a'.2 + 1 = a.2 }
            R := fun s a => a.1 = s
            init_back := fun s a hs hr => by simp_all
            step_back := fun s s' a' _ hr hn => ⟨(s, a'.2 + 1),
              Star.step (b := a') (by simp_all) Star.refl, rfl⟩
            total := fun s _ => ⟨(s, 0), rfl⟩ },
          fun k => k, ⟨rfl, always_action_iff.mpr (fun k => rfl)⟩, ?_⟩
  rintro ⟨ea, ⟨h0, hs⟩, f, _, hR⟩
  have hs' := always_action_iff.mp hs
  -- c + b is invariant along any stuttering abstract behavior.
  have hinv : ∀ n, (ea n).1 + (ea n).2 = (ea 0).1 + (ea 0).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases hs' n with ⟨h1, h2⟩ | h
      · omega
      · rw [← h]; exact ih
  have := hinv (f ((ea 0).2 + 1))
  have hk := hR ((ea 0).2 + 1)
  simp at hk
  have h0' : (ea 0).1 = 0 := h0
  omega

/-! ### Worked example: a prophecy-style backward simulation

The abstract spec commits to an output bit at initialization; the concrete spec picks it
only when it outputs. No forward simulation exists from the undecided concrete state,
but a backward one does, with images of size at most 2. -/

def ProphecyR : Option Bool → Bool × Bool → Prop
  | none, a => a.1 = false
  | some b, a => a = (true, b)

def prophecySim : BackwardSim (Option Bool) (Bool × Bool) where
  concrete := { init := fun s => s = none
                next := fun s s' => (s = none ∧ s' ≠ none) ∨ (s ≠ none ∧ s' = s) }
  abstract := { init := fun a => a.1 = false
                next := fun a a' => a.1 = false ∧ a' = (true, a.2) }
  R := ProphecyR
  init_back := fun s a hs hr => by subst hs; exact hr
  step_back := fun s s' a' _ hr hn => by
    rcases hn with ⟨rfl, hs'⟩ | ⟨hs, rfl⟩
    · match s', hr with
      | none, _ => exact absurd rfl hs'
      | some b, hr =>
        simp only [ProphecyR] at hr; subst hr
        exact ⟨(false, b), Star.step ⟨rfl, rfl⟩ Star.refl, rfl⟩
    · exact ⟨a', Star.refl, hr⟩
  total := fun s _ => match s with
    | none => ⟨(false, false), rfl⟩
    | some b => ⟨(true, b), rfl⟩

theorem prophecy_sound : ∀ e, prophecySim.concrete.safety e →
    ∃ ea, prophecySim.abstract.safety_stutter ea ∧
      ∃ f : Nat → Nat, (∀ k, f k ≤ f (k + 1)) ∧ ∀ k, prophecySim.R (e k) (ea (f k)) :=
  prophecySim.soundness fun s _ => match s with
    | none => ⟨[(false, false), (false, true)], fun a ha => by
        obtain ⟨x, y⟩ := a
        simp only [prophecySim, ProphecyR] at ha; subst ha; cases y <;> simp⟩
    | some b => ⟨[(true, b)], fun a ha => by
        simp only [prophecySim, ProphecyR] at ha; simp [ha]⟩

/-! ### Worked example: fairness through an internal step

Concrete: `(x, pc)` first sets `pc` (invisible), then increments `x` and clears `pc`.
Abstract: `x` ticks under weak fairness. The concrete increment is never continuously
enabled, so `WF(increment) ⇒ WF(tick)` does not apply; the transfer goes through
`Progress True increment`, which concrete safety alone implies. -/

def twoPhase : Spec (Nat × Bool) where
  init := fun s => s = (0, false)
  next := fun s s' => (s.2 = false ∧ s' = (s.1, true)) ∨ (s.2 = true ∧ s' = (s.1 + 1, false))

def incr : action (Nat × Bool) := fun s s' => s.2 = true ∧ s' = (s.1 + 1, false)

def ticker : Spec Nat where
  init := fun a => a = 0
  next := fun a a' => a' = a + 1

def twoPhaseSim : FairObsSim (Nat × Bool) Nat Nat Unit where
  concrete := twoPhase
  abstract := ticker
  R := fun s a => a = s.1
  obs_c := fun s => s.1
  obs_a := fun a => a
  C := fun _ => incr
  A := fun _ => ticker.next
  Q := fun _ _ => True
  wf_reflect := fun _ _ _ _ _ => trivial
  init_sim := fun s hs => ⟨0, rfl, by subst hs; rfl⟩
  R_obs := fun s a h => h.symm
  step_seg := fun s s' a hr hn => by
    rcases hn with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    · obtain ⟨m, g, hs⟩ := Seg.of_internal (next := ticker.next) (obs := fun a : Nat => a)
        (Star.refl (a := a))
      refine ⟨a, m, g, hr, hs, fun _ hc => ?_, fun _ _ _ _ => Or.inl trivial⟩
      simp [incr, hpc] at hc
    · obtain ⟨m, g, hs, j, hj, hgj, hgj'⟩ := Seg.of_visible (next := ticker.next)
        (obs := fun a : Nat => a) (Star.refl (a := a)) (show ticker.next a (a + 1) from rfl)
        Star.refl
      refine ⟨a + 1, m, g, by simp [hr], hs, fun _ _ => ⟨j, hj, ?_⟩, fun _ _ _ _ => Or.inl trivial⟩
      rw [hgj, hgj']; rfl

theorem twoPhase_progress (e : exec (Nat × Bool)) (he : twoPhase.safety e) :
    Progress (fun _ => True) incr e := by
  intro n _
  have hn := always_action_iff.mp he.2
  rcases hn n with ⟨_, h⟩ | ⟨hpc, h⟩
  · refine ⟨1, ?_⟩
    rcases hn (n + 1) with ⟨hpc', _⟩ | h2
    · rw [h] at hpc'; simp at hpc'
    · exact h2
  · exact ⟨0, hpc, h⟩

theorem twoPhase_refines (e : exec (Nat × Bool)) (he : twoPhase.safety e) :
    ∃ ea, ticker.safety_stutter ea ∧
      (∃ f, StutterExpands f (fun n => ea n) (fun k => (e k).1)) ∧
      weak_fairness ticker.next ea := by
  obtain ⟨ea, hs, f, hx, _, hwf, _⟩ := twoPhaseSim.refines e he
  exact ⟨ea, hs, ⟨f, hx⟩, hwf () (twoPhase_progress e he)⟩

/-- Standard-rule instance: identity refinement of `ticker` with `Q := enabled C` and
    `WF_v` via `angle`, discharged through `Seg.single`. -/
def tickerSelf : FairObsSim Nat Nat Nat Unit where
  concrete := ticker
  abstract := ticker
  R := fun s a => a = s
  obs_c := fun s => s
  obs_a := fun a => a
  C := fun _ => angle ticker.next id
  A := fun _ => angle ticker.next id
  Q := fun _ => enabled (angle ticker.next id)
  wf_reflect := fun _ s a hr h => by subst hr; exact h
  init_sim := fun s hs => ⟨s, hs, rfl⟩
  R_obs := fun s a h => h.symm
  step_seg := fun s s' a hr hn => by
    subst hr
    refine ⟨s', 1, _, rfl, Seg.single (Or.inl hn), fun _ hc => ⟨0, Nat.one_pos, by simpa using hc⟩,
      fun _ j hj h => Or.inl ?_⟩
    have : j = 0 := by omega
    subst this; simpa using h

theorem tickerSelf_wf (e : exec Nat) (he : ticker.safety e)
    (hwf : weak_fairness (angle ticker.next id) e) :
    ∃ ea, ticker.safety_stutter ea ∧ weak_fairness (angle ticker.next id) ea := by
  obtain ⟨ea, hs, _, _, _, hw, _⟩ := tickerSelf.refines e he
  exact ⟨ea, hs, hw () (progress_of_wf hwf)⟩

end Composed.Leslie

namespace Composed

/-- `tickerSelf` through the bridge: `ticker.next` has no stutters, and `spec_wf_simulation` adds them. -/
theorem tickerSelf_spec_wf (e : TypedTLA.Behavior Nat)
    (he : Lentil.spec Leslie.ticker.init Leslie.ticker.next e 0)
    (hwf : Lentil.wf id Leslie.ticker.next e 0) :
    ∃ ea : TypedTLA.Behavior Nat, Lentil.spec Leslie.ticker.init Leslie.ticker.next ea 0 ∧
      Lentil.wf id Leslie.ticker.next ea 0 := by
  obtain ⟨ea, hs, hw, -⟩ := spec_wf_simulation Leslie.tickerSelf (fun _ => Leslie.ticker.next) id
    (fun _ => rfl) (fun _ => Leslie.ticker.next) id (fun _ => rfl) (fun _ => rfl) e he (fun _ => hwf)
  exact ⟨ea, hs, hw ()⟩

end Composed
