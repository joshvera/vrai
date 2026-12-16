import Pipeline.Surface.Tr.Preservation.SelectorControl
import Pipeline.Surface.Tr.Preservation.ScalarIRFrames

/-! # Experimental #249, alternate selection with moved declarations -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl
open ScalarDemo.Sites LexicalGuard.ThreeArm
open Pipeline.Witness (replayNamedInvC)

/-- Change the source selection and declaration layout together. -/
theorem moved_replay :
    let d := {extended with selection := other}
    let p := {spread with extent := ⟨14,340⟩}
    ∃ src t, PreservedFile outside d 14 p across ⟨73,250⟩ 2 src t ∧
      replayNamedInvC t.model.M [.int 2,.int 0] 0 = true ∧ ¬ Pipeline.SafeC t.model.M := by
  intro d p
  have ok : (bounded (outside.atFile d 14 p across ⟨73,250⟩ 2) other.key).isSome := by
    decide +kernel
  obtain ⟨src,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨t,h⟩ := preserve_file (d := d) (bounded_iff.mp hit)
  exact ⟨src,t,h,h.verdict.2.2.2.2,fun safe => (by decide : ¬ (2 : Int) < 2) (h.verdict.2.1.mp safe)⟩

/-- Select the moved three-arm graph twice. The stale name fails.
The lowering check compares behavior against the fixed reference IR. -/
theorem moved_outcomes :
    let f := {File.moved with exterior.selection := other}
    bounded (File.requestAt f 1) "demo" = none ∧ File.Outcomes f := by
  intro f
  refine ⟨by decide +kernel, File.outcomes ?_⟩
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  decide +kernel

/-- Move the signed input and compare its translation with the fixed
strict and non-strict actions. The dump still names the original model. -/
theorem signed_selection :
    let f := {LexicalGuard.FileSites.wide with owner := 41, exterior.selection := other}
    bounded (inputAt f) "demo" = none ∧ (Dump.tree .lt).model.name ≠ other.key ∧
      ∃ src t, Valid (inputAt f) other.key src ∧ accept (inputAt f) other.key = .ok t ∧
        Pipeline.Lowering.checkLowering (LexicalGuard.ThreeArm.run true) t.model.M = true ∧
        Pipeline.Lowering.checkLowering (LexicalGuard.ThreeArm.run false) t.model.M = false ∧ LexicalGuard.SourceSafe src := by
  intro f
  have ok : (bounded (inputAt f) other.key).isSome := by decide +kernel
  obtain ⟨src,h⟩ := Option.isSome_iff_exists.mp ok
  have v := bounded_iff.mp h
  obtain ⟨t,a,_,_,yes,no,_,_,safe⟩ := checked_at (f := f) v
  exact ⟨by decide +kernel,by decide +kernel,src,t,v,a,yes,no,safe⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl
