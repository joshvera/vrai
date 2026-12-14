import Pipeline.Surface.Tr.Preservation.ScalarReport
import Pipeline.Surface.Tr.Preservation.ScalarInvariance

/-! # Experimental #249/#273, scalar captures at their actual method layout

Both results use the same source selection and accepted translation.
The report is a sample. No producer or parser identity is inferred.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open ScalarExport (literal)

/-- The decoded IR and report bit must each match the source. The reverse
direction also recovers the method-specific checker writes and retention. -/
theorem combined_iff (source ir report : Bool) :
    (∃ p src t, IRReader.decode (IRCapture.bytes ir) = some p ∧
      Pinned.Result source p src t ∧
      Sites.PreservedMethod Sites.original .standard ⟨112,233⟩ (literal source) src t ∧
      Report.read (Report.sample report) = some (!source)) ↔
    source = ir ∧ source = report := by
  constructor
  · rintro ⟨p,src,t,decoded,result,_,bit⟩
    refine ⟨(IRCapture.paired_iff source ir).mp ⟨p,src,t,decoded,result⟩,?_⟩
    rw [Report.read_sample] at bit
    exact Bool.not_inj (Option.some.inj bit).symm
  · rintro ⟨rfl,rfl⟩
    obtain ⟨p,src,t,decoded,result⟩ := IRCapture.both source
    obtain ⟨u,method⟩ := Sites.preserve_method (a := Sites.original) (m := .standard)
      (outer := ⟨112,233⟩) (q := literal source) result.link.link.scalar.valid
    obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := method.translated
    have eq : t = u := Except.ok.inj (result.accepted.symm.trans ok)
    subst u
    exact ⟨p,src,t,decoded,result,method,Report.read_sample source⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
