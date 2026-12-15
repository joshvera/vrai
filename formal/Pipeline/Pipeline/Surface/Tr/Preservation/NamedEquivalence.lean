import Pipeline.Surface.Tr.Preservation.NamedForward
import Pipeline.Surface.Tr.Preservation.NamedReflection

/-! # Experimental #249, exact named replay for the Trace family -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open ScalarDemo (admitted)
open TypedTLA (Val)
open Pipeline.Witness (replayNamedInvC)

variable {src : Source}

/-- Relabel the same chronological edges by their destination records.
Even a repeated value contributes one admitted step. -/
private theorem source_hops {start ls last}
    (path : Composed.Prog.Steps (sourceLine src) start ls last) :
    ∃ ns : List Int, ls = ns.map Val.int ∧
      Composed.Prog.Steps (sourceHop src) start (ns.map (row "n")) last := by
  induction path with
  | refl => exact ⟨[], rfl, .refl _⟩
  | step edge _ ih =>
    obtain ⟨ok, n, rfl, rfl⟩ := edge
    obtain ⟨ns, rfl, rest⟩ := ih
    exact ⟨n :: ns, rfl, .step ⟨ok, rfl⟩ rest⟩

/-- One accepted model for every supplied trace and invariant index.
The reversed trace records reset and precisely the destinations of an
admitted execution. Only traversed origins need a complete expansion. -/
theorem Trace.named_iff {ss e ps xs} (trace : Trace ss e ps xs)
    (v : Valid (graph ss e) "demo" src) :
    ∃ t, Corresponds (graph ss e) src ps t ∧ t.invNames = ["safe"] ∧
      src.invariant.path = ["S", "safe"] ∧
      ∀ (tr : List Val) (i : Nat), replayNamedInvC t.model.M tr i = true ↔
        i = 0 ∧ ∃ ls r, tr.reverse = .int 0 :: ls ∧
          admitted src (initial src) (row "n" 0) ∧
          Composed.Prog.Steps (sourceLine src) (row "n" 0) ls r ∧
          predicate src.layout src.invariant r = some false := by
  obtain ⟨t, c, names, safe, reflect⟩ := trace.reflect_named v
  obtain ⟨u, d, _, _, _, forward⟩ := trace.forward_named v
  have same : t = u := by
    obtain ⟨_, _, _, _, _, _, _, a, _⟩ := c
    obtain ⟨_, _, _, _, _, _, _, b, _⟩ := d
    exact Except.ok.inj (a.symm.trans b)
  subst u
  refine ⟨t, c, names, safe, fun tr i => ⟨reflect tr i, ?_⟩⟩
  rintro ⟨index, ls, r, rev, _, path, bad⟩
  obtain ⟨ns, rfl, hops⟩ := source_hops path
  obtain ⟨ms, rows, _, _, named⟩ := forward hops
  obtain rfl := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
  rw [← List.reverse_reverse tr, rev]
  exact (named i).mpr ⟨index, bad⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
