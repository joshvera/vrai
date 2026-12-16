import Pipeline.Surface.Tr.Preservation.NamedEquivalence

/-! # Experimental #249, use the same trace on a second model selection -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl

open Pipeline.Witness (replayNamedInvC)

def other : InputFile := ⟨"alternate.spock", "live", rfl, rfl, rfl, rfl⟩

/-- Both the entry path and model token change. The mixed step retains a
candidate and an error. That candidate alone cannot witness a replay. -/
theorem selected :
    ∃ src t, Valid (graphAt other [] mixed) "live" src ∧
      Corresponds (name := "live") (graphAt other [] mixed) src mixedWrites t ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 1], true) ∧
      ∀ tr i, replayNamedInvC t.model.M tr i = true ↔ NamedFailure src 0 tr i := by
  have raw : (bounded (graphAt other [] mixed) other.key).map
      (fun src => successors src (row "n" 0)) = some ([row "n" 1], true) := by decide +kernel
  obtain ⟨src, read, out⟩ := Option.map_eq_some_iff.mp raw
  have v := bounded_iff.mp read
  obtain ⟨t, c, _, _, iff⟩ := mixed_trace.named_iff v
  exact ⟨src, t, v, c, c.outcome (ns := [1]) out, iff⟩

theorem stale_selector : ¬ ∃ src, Valid (graphAt other [] mixed) "demo" src := by
  have h : bounded (graphAt other [] mixed) "demo" = none := by decide +kernel
  simp only [← bounded_iff, h, reduceCtorEq, exists_false, not_false_eq_true]

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl
