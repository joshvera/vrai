import Pipeline.Surface.Tr.Whole.Records.BodyEndpointProbe

/-! F0019, #440. The resolution of a path inside a range can precede
completion of the declaration tables. Constant lookup requires only
the continued presence of the key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
open PathVisit

variable {cut : Check.St} {c : ScanCx} {g : Graph} {m : String} {kind : ExprKind} {s sp : Span}

theorem EndpointValue.pathRead (seen : EndpointValue c cut (.mk kind s))
    (form : PathVisit.Form kind sp) (hc : Check.checkModel g m true = .ok c.st)
    (clean : BodyLimits.Failure.resolutionClash c sp = false) :
    ∃ r, (∀ key, r ≠ Check.Res.fn key) ∧ Present c.st r ∧ BodyLimits.resolved c sp = some r := by
  obtain ⟨_,_,_,_,run,_,reg⟩ := seen
  obtain ⟨pre,same⟩ := run.progressOwner
  obtain ⟨owner,mode⟩ := Prod.mk.inj same
  obtain ⟨r,value,decl,a,u,_,unit,on,write,post,within,free⟩ :=
    form.noteWith run reg.home (by rw [pre.constants]; exact reg.constants)
      (pre.record.trans reg.active) (fun mono => owner.trans (reg.owner (mode.symm.trans mono)))
      (freeAt reg hc same)
  refine ⟨r,value,decl,selected (a := a) ?_ free clean⟩
  have later := post.resolutions.trans reg.later.resolutions
  rw [← unit]
  split
  · exact (Pass.ResFrame.specialized write on (by assumption) (within (by assumption))).later later
  exact (Pass.ResFrame.ordinary write on (Bool.eq_false_iff.mpr (by assumption))).later later

theorem EndpointValue.pathComplete {n i p z} (seen : EndpointValue c cut (.mk kind s))
    (form : PathVisit.Form kind sp) (hc : Check.checkModel g m true = .ok c.st)
    (failed : BodyLimits.Failure.visit (i+1) c n (.value (.mk kind s)) = .error p)
    (missing : p.kind = .missingRecord)
    (bad : Issue c (valueBudget c n s) s sp z .missingRecord) : False := by
  obtain ⟨_,value,decl,read⟩ := seen.pathRead form hc (form.noClash hc failed missing)
  exact bad.impossible hc value decl read seen.checked.recorded

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
