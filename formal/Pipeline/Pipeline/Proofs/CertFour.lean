import Pipeline.Proofs.Gen.Ewd998Four.Leads
import Pipeline.Proofs.Gen.Ewd998Four.Ref

/-! F0017. Replay the generated certificate for the typed source graph, refinement zero. -/

namespace Pipeline.Proofs.Gen.Ewd998Four

open TypedTLA Pipeline.Surface

/-- The first result of the generated model's initial action passes its state constraint. -/
theorem admissible : ∃ s, m.InitC s := by
  have hs := List.head_mem init_ne
  refine ⟨_, hs, ?_⟩
  obtain ⟨x, hx, hC, _⟩ := initOk.2 _ hs
  rw [hx, stateIn_eq, decide_eq_true hC]

/-- The generated mapping takes a fair constrained behaviour to a fair spec behaviour. -/
theorem nonvacuous :
    ∃ σ, m.FairBehaviorC σ ∧
      ∃ τ : Behavior Val, (∀ k, m.ev (Model.env (σ k)) mMap = .ok (τ k)) ∧
        spec.FairBehavior τ :=
  ref.constrainedRefines.nonvacuous admissible

-- Check the closed statements, including the source identity of the witness's model.
example : ElabSafeC (Tr.Frontend.ofJson GenG.ewd998) "four" := safe
example : ElabLeadsToFC (Tr.Frontend.ofJson GenG.ewd998) "four" "liveness" := leadsTo
example : ElabRefinesC (Tr.Frontend.ofJson GenG.ewd998) "four" 0 := refines
example : OfElabRefine (Tr.Frontend.ofJson GenG.ewd998) "four" 0 fun M A f =>
    (∃ s, M.InitC s) ∧ ∃ σ, M.FairBehaviorC σ ∧
      ∃ τ : Behavior Val, (∀ k, M.ev (Model.env (σ k)) f = .ok (τ k)) ∧ A.FairBehavior τ :=
  ⟨_, refine_elab, admissible, nonvacuous⟩

#print axioms admissible
#print axioms nonvacuous

end Pipeline.Proofs.Gen.Ewd998Four
