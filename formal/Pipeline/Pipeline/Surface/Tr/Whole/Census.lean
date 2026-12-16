import Pipeline.Surface.Tr.Whole.Frame

/-! Experimental #248. Necessary source conditions, in census order.
A survivor of this prefilter still needs the plan, checker and body proofs. -/

namespace Pipeline.Surface.Tr.Fragment.Whole
open _root_.Surface _root_.Surface.Check

def firstRefusal (g : Graph) (m : String) : Option String :=
  match g.files with
  | [f] =>
    if g.models != [m] then some "model list"
    else if (Effects.models f.ast).length != 1 then some "model declarations"
    else if (f.ast.items.filterMap fun | .spec s => some s | _ => none).length != 1 then
      some "spec count"
    else match f.ast.items.filterMap fun | .struct s => some s | _ => none with
      | [r] =>
        match schema r [] with
        | some s => if s.fields == [("n",.int)] then none else some "record layout"
        | none => some "record layout"
      | _ => some "record count"
  | _ => some "file count"

theorem necessary {g m p} (v : Valid g m p) : firstRefusal g m = none := by
  obtain ⟨r,records,read⟩ := v.record
  simp [firstRefusal,v.files,v.models,v.selected]
  erw [v.specs, records]
  simp [read,v.fields] <;> rfl

/-- Even a fairness request with an empty value cannot be left unexamined. -/
theorem excludesFairness {g m p} (v : Valid g m p) :
    "set fairness" ∉ p.model.entries.map modelKey := by
  have h := v.plan.expansion
  obtain ⟨_,_,eq,_⟩ := h.splitAt
  rw [eq]
  simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons,modelKey]
  intro mem
  have bad := h.local_only (k := "set fairness") (by
    rw [List.map_append,List.mem_append]
    exact mem.imp_right (fun xs => xs.resolve_left (by decide)))
  simp at bad

end Pipeline.Surface.Tr.Fragment.Whole
