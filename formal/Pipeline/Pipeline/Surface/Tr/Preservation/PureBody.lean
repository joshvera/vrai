import Pipeline.Surface.Tr.Preservation.PureExtent

/-! # Experimental #249, method body limits in the scalar shadow family -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns

/-- Place the first statement exactly at the earliest legal body start.
The old body at 112 would omit the first byte of that statement. -/
def near : ActionSites := {early with stmt := ⟨111,140⟩}

theorem valid_bodies (req : InputFile := .demo) :
    (∃ src, Valid (wide.atBody ⟨111,233⟩ ⟨140,232⟩ near (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (wide.atBody ⟨111,233⟩ ⟨140,232⟩ near 0 1 4 req) req.key src) ∧
    (∃ src, Valid (narrow.atBody ⟨115,226⟩ ⟨145,225⟩ late (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (narrow.atBody ⟨115,226⟩ ⟨145,225⟩ late 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,atBody,bounded_methods]
  decide +kernel

/-- Crossing the result type, losing the first statement byte, losing
the closing byte and exceeding the method are independent failures. -/
theorem invalid_bodies (req : InputFile := .demo) :
    (¬ ∃ src, Valid (wide.atBody ⟨110,233⟩ ⟨140,232⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (wide.atSpan ⟨140,232⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (wide.atBody ⟨111,232⟩ ⟨140,232⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (wide.atBody ⟨111,234⟩ ⟨140,232⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (narrow.atBody ⟨116,226⟩ ⟨145,225⟩ late 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (narrow.atBody ⟨115,225⟩ ⟨145,225⟩ late 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,atBody,atSpan,bounded_methods,bounded_at]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns
