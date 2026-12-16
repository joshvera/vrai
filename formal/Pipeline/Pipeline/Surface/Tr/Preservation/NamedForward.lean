import Pipeline.Surface.Tr.Preservation.ScalarReach

/-! # Experimental #249, replay an admitted source execution

Source labels are the actual destination records in chronological order.
Their integer shape follows from raw agreement. Only traversed origins
must expand without error, even when the final invariant is false.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open ScalarDemo (admitted)
open TypedTLA (Val)
open Pipeline (isTraceCB)
open Pipeline.Witness (clean replayNamedInvC)

/-- Label every admitted edge with its destination, including self-edges. -/
def sourceHop (src : Source) (r dst r' : Record) : Prop :=
  admitted src (successors src r) r' ∧ dst = r'

variable {src : Source} {m : Pipeline.Model}

/-- Extend a newest-first typed prefix by the remaining source steps. -/
theorem sourceHop.forward_path
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    (keep : ∀ n k, m.inModel (.int n) (.int k) = some true)
    {start rows last} (path : Composed.Prog.Steps (sourceHop src) start rows last)
    {n : Int} (here : start = row "n" n) {past : List Val}
    (ok : clean m (.int n :: past) = true) (valid : isTraceCB m (.int n :: past) = true) :
    ∃ ns : List Int, ∃ k, rows = ns.map (row "n") ∧ last = row "n" k ∧
      let tr := (ns.map Val.int).reverse ++ .int n :: past
      tr.head? = some (.int k) ∧ clean m tr = true ∧ isTraceCB m tr = true := by
  induction path generalizing n past with
  | refl => exact ⟨[], n, rfl, here, rfl, ok, valid⟩
  | @step r dst last label rows edge _ ih =>
    subst r
    obtain ⟨⟨⟨xs, expanded, mem⟩, _⟩, rfl⟩ := edge
    obtain ⟨candidates, raw, typed, err⟩ := agree n
    -- A surviving raw candidate alone cannot establish the error bit.
    unfold expansion at expanded
    split at expanded
    · contradiction
    next noError =>
      have good : (m.evA (targetEnv n) m.next).2 = false := by
        rw [← err]
        exact Bool.eq_false_iff.mpr noError
      rw [← Option.some.inj expanded, raw, List.mem_map] at mem
      obtain ⟨j, inside, rfl⟩ := mem
      have next : isTraceCB m (.int j :: .int n :: past) = true := by
        rw [isTraceCB, valid, Bool.true_and, Pipeline.memB_iff, Pipeline.succsC, List.mem_filter]
        refine ⟨?_, beq_iff_eq.mpr (keep n j)⟩
        unfold targetEnv at typed
        rw [typed]
        exact List.mem_map_of_mem inside
      have cleanNext : clean m (.int j :: .int n :: past) = true := by
        unfold targetEnv at good
        simpa [clean, good] using ok
      obtain ⟨ns, k, labels, final, checks⟩ := ih rfl cleanNext next
      refine ⟨j :: ns, k, by rw [List.map_cons, labels], final, ?_⟩
      simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using checks

/-- Named replay on all admitted paths from a given scalar reset. -/
def ForwardNamed (src : Source) (m : Pipeline.Model) (start : Int) : Prop :=
  ∀ {rows r}, Composed.Prog.Steps (sourceHop src) (row "n" start) rows r →
    ∃ ns : List Int, rows = ns.map (row "n") ∧
      let tr := ((start :: ns).map Val.int).reverse
      clean m tr = true ∧ isTraceCB m tr = true ∧
      ∀ i, replayNamedInvC m tr i = true ↔
        i = 0 ∧ predicate src.layout src.invariant r = some false

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
