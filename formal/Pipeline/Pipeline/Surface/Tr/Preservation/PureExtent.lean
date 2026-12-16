import Pipeline.Surface.Tr.Preservation.PureReturnMove

/-! # Experimental #249, moving both delimiters of the action choice -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns

/-- The first arm starts before the old opening. The final record
ends after the old closing, one byte before the new choice ends. -/
def early : ActionSites := { ActionSites.relocated with first := 141 }
def wide : Returns := { spread with last.hi := 231 }

/-- The initializer extends past the old opening. The statement ends
exactly where the new choice starts. -/
def late : ActionSites :=
  { ActionSites.tight with stmt := ⟨115,145⟩, offset := ⟨130,144⟩, total := ⟨123,144⟩, first := 146 }
def narrow : Returns := { compact with first := ⟨153,146,147⟩, literal := ⟨148,152⟩ }

theorem valid_extents (req : InputFile := .demo) :
    (∃ src, Valid (wide.atSpan ⟨140,232⟩ early (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (wide.atSpan ⟨140,232⟩ early 0 1 4 req) req.key src) ∧
    (∃ src, Valid (narrow.atSpan ⟨145,225⟩ late (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (narrow.atSpan ⟨145,225⟩ late 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,atSpan,bounded_at]
  decide +kernel

/-- Leave a byte at the opening, at the closing and before the
method block closes. The statement may touch but cannot overlap. -/
theorem invalid_extents (req : InputFile := .demo) :
    (¬ ∃ src, Valid (wide.atSpan ⟨139,232⟩ early 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (wide.atSpan ⟨141,232⟩ early 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (wide.atSpan ⟨140,231⟩ early 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (wide.atSpan ⟨140,233⟩ early 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (wide.model early 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (narrow.model late 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,atSpan,model,bounded_at]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns
