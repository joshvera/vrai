import Pipeline.ProofCert
import Pipeline.Proofs.Refine

/-!
# Refinement under constraints: a liveness pass about no behaviour is rejected

`Pruned.model` is the flip spec (`Flip.spec`: `done` becomes true by `finish`, weakly fair)
with the state constraint `not done`. The constraint excludes the only step, so the
constrained system has one behaviour: `done` stays false.

* Under the engine's reading of fairness (`Model.EngineBehavior`: `enabled` without the
  constraints) `finish` is enabled for ever, by the step the constraint prunes, and never
  taken. No behaviour is fair (`pruned_engine_none`), so every liveness property and every
  refinement holds of the model, of no behaviour (`pruned_engine_vacuous`).
* Under `ConstrainedRefines` (`Fair.onC`: `enabled` in the constrained system) `finish` is not
  enabled, the behaviour is fair (`pruned_fairC`), and its image never finishes:
  `pruned_rejected : ¬ ConstrainedRefines Pruned.model Flip.spec done`.

The rejection is the liveness half's: `pruned_safeC` and `pruned_machineClosedC` hold, the
second by the sub-action rule (`machineClosedC_of_steps`). Under the engine's reading the
same rule would be unsound: `finish` is `next`, and no behaviour is fair.

Kernel-checked; axioms: Lean's three.
-/

namespace Pipeline.Pruned

open TypedTLA

/-- The flip spec, never allowed to finish. State `done`. -/
def model : Model := { Flip.spec with constraints := [.not (.var "self")] }

/-- The mapping: `done`. -/
def done : Expr := .var "self"

end Pipeline.Pruned

namespace Pipeline.Proofs

open TypedTLA Pruned

private theorem pruned_init : (model.evA (fun _ => none) model.init).1 = [.bool false] := by
  decide +kernel

/-- `finish` gives `true` from `false`, in a model `M`. -/
private abbrev Finishes (M : Model) : Prop :=
  (M.evA (Model.env (.bool false)) Flip.finish).1 = [.bool true]

private theorem pruned_finish : Finishes model := by decide +kernel

private theorem spec_finish : Finishes Flip.spec := by decide +kernel

private theorem pruned_in : model.stateIn (.bool false) = some true := by decide +kernel

private theorem pruned_out : model.inModel (.bool false) (.bool true) = some false := by
  decide +kernel

/-- `finish` has a state-changing step from `false`, without the constraints. -/
private theorem finish_enabled {M : Model} (h : Finishes M) :
    Enabled (M.Act Flip.finish) (.bool false) :=
  ⟨.bool true, by simp [Model.Act, h], by decide⟩

/-- A behaviour where `done` stays false is not weakly fair for `finish`. -/
private theorem not_weakFair {M : Model} (h : Finishes M) {τ : Behavior Val}
    (hτ : ∀ k, τ k = .bool false) : ¬ WeakFair (M.Act Flip.finish) τ := by
  rintro (hd | ht)
  · obtain ⟨m, -, hm⟩ := hd 0
    rw [hτ m] at hm
    exact hm (finish_enabled h)
  · obtain ⟨m, -, hm⟩ := ht 0
    exact hm.2 (by rw [hτ, hτ])

/-- The constrained system takes no step from `false`. -/
private theorem pruned_no_step {s' : Val} : ¬ model.NextC (.bool false) s' := by
  rintro ⟨h1, h2⟩
  have : s' = .bool true := by
    simpa [Model.Next, show model.next = Flip.finish from rfl, pruned_finish] using h1
  rw [this, pruned_out] at h2
  cases h2

/-- Its only behaviour: `done` stays false. -/
private theorem pruned_const {σ : Behavior Val} (h0 : model.InitC (σ 0))
    (hN : NextOrStutter model.NextC σ) : ∀ k, σ k = .bool false := by
  intro k
  induction k with
  | zero => simpa [Model.Init, pruned_init] using h0.1
  | succ k ih =>
    rcases hN k with h | h
    · rw [ih] at h; exact absurd h pruned_no_step
    · rw [h, ih]

/-- **Under the engine's reading the constrained model has no fair behaviour**: `finish`
counts as enabled by the step the constraint prunes. -/
theorem pruned_engine_none (σ : Behavior Val) : ¬ model.EngineBehavior σ := by
  rintro ⟨h0, hN, hF⟩
  have := hF ((⟨false, Flip.finish⟩ : Fair).on model) (by simp [Model.Fairness, model, Flip.spec])
  exact not_weakFair pruned_finish (pruned_const h0 hN) this

/-- **So under that reading every refinement of it holds, of no behaviour**: here to the spec
it cannot reach, and to any other. -/
theorem pruned_engine_vacuous (A : Model) (f : Expr) : ∀ σ, model.EngineBehavior σ →
    ∃ τ : Behavior Val, (∀ k, model.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ :=
  fun σ h => absurd h (pruned_engine_none σ)

/-- **Under the constrained system's reading the behaviour is fair**: `finish` has no step
into the model, so it is not enabled. -/
theorem pruned_fairC : model.FairBehaviorC (fun _ => .bool false) := by
  refine ⟨⟨by simp [Model.Init, pruned_init], pruned_in⟩, fun _ => Or.inr rfl, fun b hb => ?_⟩
  have hb' : b = (⟨false, Flip.finish⟩ : Fair).onC model := by
    simpa [Model.FairnessC, model, Flip.spec] using hb
  subst hb'
  refine Or.inl fun k => ⟨k, Nat.le_refl _, ?_⟩
  rintro ⟨s', ⟨h1, h2⟩, -⟩
  exact pruned_no_step ⟨h1, h2⟩

/-- **Negative test: the vacuous pass is rejected.** The constrained model does not refine
the flip spec: its fair behaviour never finishes. -/
theorem pruned_rejected : ¬ ConstrainedRefines model Flip.spec done := by
  rintro ⟨-, -, h⟩
  obtain ⟨τ, hτ, hA⟩ := h _ pruned_fairC
  have hev : model.ev (Model.env (.bool false)) done = .ok (.bool false) := by decide +kernel
  have hc : ∀ k, τ k = .bool false := fun k => by
    have := hτ k
    rw [hev] at this
    exact (EvalRes.ok.inj this).symm
  have := hA.2.2 ((⟨false, Flip.finish⟩ : Fair).on Flip.spec) (by simp [Model.Fairness, Flip.spec])
  exact not_weakFair spec_finish hc this

/-- The safety half holds. -/
theorem pruned_safeC : SafeC model := verifyCK_sound (fuel := 10) (by decide +kernel)

-- Flip starts at false. Reversing the constraint excludes its only initial state.
private def excluded : Model := { model with constraints := [done] }

example : verifyCK excluded 10 = false := by decide +kernel
#guard !verifyCN excluded
#guard verifyCN model

/-- So does machine closure, by the sub-action rule: the fairness action is `next`. -/
theorem pruned_machineClosedC : MachineClosedC model :=
  machineClosedC_of_steps fun a ha s s' _ h => by
    have : a = ⟨false, Flip.finish⟩ := by simpa [model, Flip.spec] using ha
    subst this
    exact h

end Pipeline.Proofs

#print axioms Pipeline.Proofs.pruned_engine_none
#print axioms Pipeline.Proofs.pruned_engine_vacuous
#print axioms Pipeline.Proofs.pruned_fairC
#print axioms Pipeline.Proofs.pruned_rejected
#print axioms Pipeline.Proofs.pruned_safeC
#print axioms Pipeline.Proofs.pruned_machineClosedC
