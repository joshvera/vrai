import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. ICR 12 uses the same checked parser in the scanner
and translator, including the sign, separators, suffix and width. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr

theorem parsedMagnitude {c : Cx} {sp s w raw} (read : bvAt c sp = some (s,w))
    (valid : BodyLimits.validLiteral c sp (.bitVec raw) = true) :
    ∃ i, bvLitValue s w raw = .ok i := by
  simp only [BodyLimits.validLiteral,read] at valid
  cases h : bvLitValue s w raw <;> rw [h] at valid
  · contradiction
  exact ⟨_,rfl⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
