import Pipeline.Surface.Tr.Preservation.PureMove

/-! # Experimental #249, non-vacuity and layout boundaries -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ActionSites

/-- The additions touch. The first record and the final record
abut the middle arm. The guard uses the moved lexical sites. -/
def relocated : ActionSites :=
  ⟨119,⟨115,140⟩,⟨123,127⟩,128,⟨123,129⟩,⟨129,130⟩,⟨123,130⟩,⟨130,139⟩,
   ⟨123,139⟩,144,⟨154,196⟩,GuardSites.moved,184,196⟩

def tight : ActionSites := {relocated with restored := 183, arm := ⟨154,194⟩, last := 219}

theorem valid_pair (req : InputFile := .demo) :
    (∃ src, Valid (relocated.model (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (relocated.model 0 1 4 req) req.key src) ∧
    (∃ src, Valid (tight.model (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (tight.model 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,model,bounded_at]
  decide +kernel

theorem overlaps (req : InputFile := .demo) :
    (¬ ∃ src, Valid ({relocated with offset := ⟨129,139⟩}.model (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({relocated with first := 145}.model (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({tight with restored := 182}.model (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({relocated with last := 195}.model (-1) 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid ({tight with last := 220}.model (-1) 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,model,bounded_at]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ActionSites
