import Pipeline.Lowering.Verdict
import Certificate273.IRClosure

/-! Experimental #273. Relate Cert's admitted graph to the F0020 IR verdict
without importing a specific model, candidate or evidence format. -/

namespace Certificate273
open SpockIR
open Pipeline.Lowering (IRReach IRHolds IRSafe)

/-- No profile premise is needed to transport IR reachability to Cert. -/
theorem irReach_mem {c : Ctx} {states : List Val} {x : Val} (hc : closure c states = true)
    (hr : IRReach c x) : x ∈ states := by
  have reach : TypedTLA.Reachable (Init c) (Next c) x := by
    induction hr with
    | init he hm hin => exact .init ⟨_, he, hm, hin⟩
    | step _ he hm hin ih => exact .step ih (.inl ⟨_, he, hm, hin⟩)
  exact closure_covers hc reach

/-- Cert discharges reachability. IR-specific obligations still include raw
errors, excluded candidates, deadlock and the applicable step properties. -/
theorem irSafe_of_closure {c : Ctx} {states : List Val} (hc : closure c states = true)
    (ha : ∀ f ∈ c.prog.model.assumptions, Pipeline.IR.closedPred c f = .ok true)
    (hi : ∃ l, c.initStates = .ok l ∧ (∃ x ∈ l, c.stateIn x = .ok true) ∧
      ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧ (c.stateIn x = .ok false → IRHolds c x))
    (rows : ∀ x ∈ states, ∃ l, c.successors x = .ok l ∧ Pipeline.Lowering.IRLocal c x l) :
    IRSafe c :=
  ⟨ha, hi, fun x hr => rows x (irReach_mem hc hr)⟩

/-- The graph covers every admitted state. Local IR evidence supplies the
obligations that the total lists of the Cert oracle cannot express. -/
theorem cover_sound {c : Ctx} {states : List Val} (hc : closure c states = true)
    (ha : ∀ f ∈ c.prog.model.assumptions, Pipeline.IR.closedPred c f = .ok true)
    (hi : ∃ l, c.initStates = .ok l ∧ (∃ x ∈ l, c.stateIn x = .ok true) ∧
      ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧ (c.stateIn x = .ok false → IRHolds c x))
    (rows : ∀ x ∈ states, ∃ l, c.successors x = .ok l ∧ Pipeline.Lowering.IRLocal c x l) :
    (∀ x, IRReach c x → x ∈ states) ∧ IRSafe c :=
  ⟨fun _ hr => irReach_mem hc hr, irSafe_of_closure hc ha hi rows⟩

end Certificate273
#print axioms Certificate273.node_eq
#print axioms Certificate273.node_mem
#print axioms Certificate273.initial_mem
#print axioms Certificate273.successor_mem
#print axioms Certificate273.reachable_run
#print axioms Certificate273.closure_covers
#print axioms Certificate273.irReach_mem
#print axioms Certificate273.irSafe_of_closure
#print axioms Certificate273.cover_sound
