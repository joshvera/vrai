import Pipeline.Surface.Tr.FragmentScanWitness

/-! # Experimental F0019 / #248, the layout obligations on the actual front state -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check TypedTLA CoveredBody

variable {g : Graph} {m : String} {f : SourceFile} {src : Source} {mo : ModelItem}
  {sp : SpecItem} {xs ys : Entries} {ps : Paths} {id : Nat} {st checked last : St}

theorem Checked.state_of (r : Checked g m f src mo sp xs ys ps id st checked last)
    (scalar : Scalar src.layout id last) :
    stateOf last = .ok (.def_ id, .int) := by
  obtain ⟨_, _, slot⟩ := scalar.layout
  have lay : Front.lay last Front.layDepth (.def_ id) = some .int :=
    Witness.Action.lay_field r.plain.clear slot (Front.layDepth - 3)
  rw [stateOf, r.lower.result.state]
  simp only [lay]
  rfl

theorem Checked.type_ok (r : Checked g m f src mo sp xs ys ps id st checked last)
    (scalar : Scalar src.layout id last) (unit : last.typeUnits[id]? = some 0) :
    typeOkOf last (.def_ id) .int 0 = .ok none := by
  obtain ⟨_, _, slot⟩ := scalar.layout
  let cx : Cx := { st := last, unit := 0, fn := "type_ok" }
  have term : tyOk (Φ := .empty) cx 0 400 (.def_ id) (fun _ => Tm.var "self") = .ok none := by
    rw [tyOk]
    simp only [cx, r.plain.clear, slot, unit]
    rfl
  dsimp only [typeOkOf]
  rw [term]
  rfl

end Pipeline.Surface.Tr.Fragment.Inventory
