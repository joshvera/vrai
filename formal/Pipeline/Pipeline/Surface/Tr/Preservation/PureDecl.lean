import Pipeline.Surface.Tr.Preservation.PureBody

/-! # Experimental #249, method declaration edges in the scalar shadow family -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns

/-- Touch both neighboring declarations and place the signature without gaps. -/
def stretched : BlockAt.MethodSites := ⟨⟨84,238⟩,84,88,92⟩

/-- The sibling lookup is beyond the old declaration end at 233. -/
def extended : Returns := {wide with last.hi := 236, sibling := 234}

/-- Retain the original signature sites but remove padding at both ends. -/
def snug : BlockAt.MethodSites := ⟨⟨96,226⟩,96,101,110⟩

theorem valid_decls (req : InputFile := .demo) :
    (∃ src, Valid (extended.atDecl stretched ⟨93,238⟩ ⟨140,237⟩ near (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (extended.atDecl stretched ⟨93,238⟩ ⟨140,237⟩ near 0 1 4 req) req.key src) ∧
    (∃ src, Valid (narrow.atDecl snug ⟨115,226⟩ ⟨145,225⟩ late (-1) 1 4 req) req.key src) ∧
    (∃ src, Valid (narrow.atDecl snug ⟨115,226⟩ ⟨145,225⟩ late 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,atDecl,bounded_methods]
  decide +kernel

/-- Cross each neighboring declaration, omit part of the signature or body,
or overlap adjacent components inside the method. -/
theorem invalid_decls (req : InputFile := .demo) :
    (¬ ∃ src, Valid (extended.atDecl {stretched with extent.lo := 83} ⟨93,238⟩ ⟨140,237⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (extended.atDecl {stretched with extent.hi := 239} ⟨93,238⟩ ⟨140,237⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (narrow.atDecl {snug with extent.lo := 97} ⟨115,226⟩ ⟨145,225⟩ late 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (narrow.atDecl {snug with extent.hi := 225} ⟨115,226⟩ ⟨145,225⟩ late 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (extended.atDecl {stretched with receiver := 87} ⟨93,238⟩ ⟨140,237⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (extended.atDecl {stretched with result := 91} ⟨93,238⟩ ⟨140,237⟩ near 0 1 4 req) req.key src) ∧
    (¬ ∃ src, Valid (extended.atDecl {stretched with result := 93} ⟨93,238⟩ ⟨140,237⟩ near 0 1 4 req) req.key src) := by
  simp only [← bounded_iff,← Option.isSome_iff_exists,atDecl,bounded_methods]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.Returns
