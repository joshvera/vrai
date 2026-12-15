import Pipeline.Surface.Tr.Preservation.PureActionMove

/-! # Experimental #249, varied return widths and invalid neighbors -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns

/-- On the relocated action the record widths are 9, 11 and 33.
On the tight action they are 6, 7 and 5. -/
def spread : Returns :=
  ⟨⟨153,145,147⟩,⟨148,152⟩,⟨195,185,188⟩,193,⟨229,198,205⟩,222⟩

def compact : Returns :=
  ⟨⟨150,144,145⟩,⟨146,147⟩,⟨190,184,185⟩,186,⟨224,219,220⟩,221⟩

theorem valid_pair (req : InputFile := .demo) :
    (∃ src, Valid (spread.model .relocated (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (spread.model .relocated 0 1 4 req) req.key src) ∧
    (∃ src, Valid (compact.model .tight (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (compact.model .tight 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,model,bounded_at]
  decide +kernel

/-- Separate field/value overlaps from arm order and delimiter failures. -/
theorem overlaps (req : InputFile := .demo) :
    (¬ ∃ src, Valid ({spread with literal := ⟨147,152⟩}.model .relocated (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({spread with restored := 188}.model .relocated (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({spread with sibling := 205}.model .relocated (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({spread with first.hi := 155}.model .relocated (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({spread with middle.hi := 196}.model .relocated (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({spread with last.hi := 230}.model .relocated (-1) 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,model,bounded_at]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns
