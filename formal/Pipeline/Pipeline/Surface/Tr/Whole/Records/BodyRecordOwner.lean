import Pipeline.Surface.Tr.Whole.Records.BodySlotVisit

/-! F0019, #440. Project mode preservation from the checker's slot
theorem. The proof needs no assumption about the queried expression's
spans, including those in a range endpoint. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory.Slots

variable {a z : St} {d : Nat} {e : SExpr} {w : Option Check.Ty}

/-- Instantiate slot preservation away from this run. Choose a unit
above both the current unit and every clash, so its recorded value
can be read straight from the initial table. No slot is assumed free. -/
private theorem modeFocus (a : St) : ∃ k : Focus, State k a ∧ ¬ k.live := by
  let units := a.cur :: a.monoClash.toList.map (fun q => q.2.1)
  let j := units.max?.getD 0 + 1
  have large (i : Nat) (mem : i ∈ units) : i < j :=
    Nat.lt_succ_of_le (List.le_max?_getD_of_mem mem)
  have clean : a.monoClash.contains ("",j,0,0) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have mem := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp found)
    exact Nat.lt_irrefl j (large j (.tail _ (List.mem_map.mpr ⟨_,mem,rfl⟩)))
  let k : Focus := ⟨⟨j,some "",⟨0,0⟩,a.monoTy.get? ("",j,0,0),none⟩,Mode.ofState a⟩
  refine ⟨k,⟨Tables.inactive a (fun _ h => nomatch h.2),rfl,⟨rfl,clean⟩,Outside.free,?_⟩,?_⟩
  · intro key eq; contradiction
  · exact fun h => Nat.ne_of_lt (large a.cur (by simp [units])) h.1

/-- Every successful expression check returns to the caller's mode,
including the callable owner. The body can still contain new bindings. -/
theorem exprMode {v} (run : (Check.exprAt d e w).run a = .ok (v,z)) :
    Mode.ofState z = Mode.ofState a := by
  obtain ⟨k,start,away⟩ := modeFocus a
  have good : Good k e := Or.inr (fun live => False.elim (away live))
  exact (((step d).exprAt e w good start run).1.mode).trans start.mode.symm

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
