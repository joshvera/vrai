import Pipeline.Lowering.Verdict
import Accept

/-! Hosted integration with F0020's existing IR verdict. -/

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

theorem Good.holds {x : Val} (h : Good ctx x) : IRHolds ctx x := by
  constructor
  · obtain ⟨⟨v, i, r⟩, hf⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨hx, hi⟩ := fields_shape hf
    change i < 3 at hi
    subst x
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> repeat constructor
  · intro f hf
    have : f = 0 := List.mem_singleton.mp hf
    exact this.symm ▸ h.2

theorem Covered.valid {states x r} (h : Covered ctx states x r) :
    (∃ b, r = .ok b) ∧ (r = .ok false → IRHolds ctx x) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, hg⟩
  · exact ⟨⟨true, rfl⟩, by simp⟩
  · exact ⟨⟨false, rfl⟩, fun _ => hg.holds⟩

theorem irSafe : IRSafe ctx := by
  refine irSafe_of_closure certificate.closed ?_ ?_ ?_
  · intro f hf
    exact nomatch (show f ∈ ([] : List FnId) from hf)
  · obtain ⟨xs, he, hne, hall⟩ := certificate.start
    exact ⟨xs, he, hne, fun x hx => (hall x hx).valid⟩
  · intro x hm
    obtain ⟨_, hg, ys, he, hd, hall⟩ := certificate.expand x hm
    refine ⟨ys, he, hg.holds, fun d e => False.elim (hd d e), fun y hy => ?_⟩
    obtain ⟨hb, hout⟩ := (hall y hy).valid
    refine ⟨hb, hout, fun _ f hf => ?_⟩
    exact nomatch (show f ∈ ([] : List FnId) from hf)

#print axioms irSafe
end Certificate273
