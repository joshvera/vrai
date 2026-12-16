import Pipeline.Surface.Tr.Preservation.PureSafety

/-! # Experimental #249, touching operands and one-byte overlaps -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.GuardSites

/-- All ten sites change. The addend starts at the old x's end,
and the comparison bound starts at the operand's end. -/
def moved : GuardSites :=
  ⟨157,160,174,⟨161,169⟩,⟨160,169⟩,⟨157,170⟩,⟨155,177⟩,⟨177,181⟩,⟨155,181⟩,⟨155,183⟩⟩

theorem touching (req : InputFile := .demo) :
    (∃ src, Valid (moved.model (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (moved.model 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,model,bounded_at]
  decide +kernel

theorem overlaps (req : InputFile := .demo) :
    (¬ ∃ src, Valid ({moved with addend := ⟨160,169⟩}.model (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({moved with bound := ⟨176,181⟩}.model (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({moved with req := ⟨155,186⟩}.model (-1) 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,model,bounded_at]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.GuardSites
