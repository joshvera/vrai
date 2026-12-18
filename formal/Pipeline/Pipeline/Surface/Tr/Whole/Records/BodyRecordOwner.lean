import Pipeline.Surface.Tr.Whole.Records.BodySlotPaid
import Pipeline.Surface.Tr.Whole.Records.BodySlotStep

/-! F0019, #440. Project mode preservation from the checker's slot
theorem. The proof needs no assumption about the queried expression's
spans, including those in a range endpoint. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory.Slots

variable {a z : St} {d : Nat} {e : SExpr} {w : Option Check.Ty}

/-- A specialized slot cannot be live in the ordinary mode used to
check declarations. This covers all syntax reached through tables. -/
private theorem homeTables {k : Focus} (special : k.key.owner ≠ none) : Tables k a := by
  have away (i) : ¬ (k.home i).live := fun live => special live.2.symm
  have item (i) (x : Item) : Good (k.home i) x :=
    Paid.item (fun h => False.elim (away i h))
  have expr (i) (x : SExpr) : Good (k.home i) x :=
    Or.inr (fun h => False.elim (away i h))
  constructor
  · intro _ name _
    cases name with
    | def_ => trivial
    | alias t i => exact AllowedAt.source (fun h => False.elim (away i h))
  · intro _ defn _
    exact ⟨Good.declared (Good.Item_const (item _ (.const _))),fun x _ => expr _ x⟩
  · intro _ pair _; exact Good.Item_struct (item _ (.struct pair.1))
  · intro _ pair _; exact Good.Item_type (item _ (.type pair.1))
  · intro _ xs _ pair _; exact Good.Item_impl (item _ (.impl pair.2))
  · intro pair _; exact Good.Item_impl (item _ (.impl pair.2))
  · intro entry _
    cases entry <;> first | trivial | exact expr _ _
  · intro _ pair _; exact Good.Item_spec (item _ (.spec pair.1))
  · intro _ f _
    cases f <;> first | trivial | exact Or.inl (fun h => False.elim (away _ h))
  · intro i
    exact ⟨fun x _ => item i x,fun pair _ => Good.Item_use (item _ (.use pair.1))⟩

/-- Instantiate slot preservation away from this run. Choose a unit
above both the current unit and every clash, so its recorded value
can be read straight from the initial table. No slot is assumed free. -/
private theorem modeFocus (a : St) : ∃ k, State k a ∧ ¬ k.live := by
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
  refine ⟨k,⟨homeTables (by simp [k]),rfl,⟨rfl,clean⟩,Outside.free,?_⟩,?_⟩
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
