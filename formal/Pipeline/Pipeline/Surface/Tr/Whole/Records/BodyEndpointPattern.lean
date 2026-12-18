import Pipeline.Surface.Tr.Whole.Records.BodyEndpointResidual

/-! F0019, #440. Within a bound, use the actual suffix of the
expression visit to find the binder writes. From the writer exit on,
other declarations may change the registration tables. Only pattern
slot presence has to survive that part of the schedule. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface NamedDispatch BodyHistory
open BodyLimits (ScanCx)

variable {c : ScanCx} {last cut : Check.St} {x : Expr} {bs : List Binder}

theorem earlierPattern {sp : Span} (keep : Index.PatternSlots last c.st)
    (hit : ∃ t, ({c with st := last} : ScanCx).patTyRec c.unit sp = some t) :
    ∃ t, c.patTyRec c.unit sp = some t := by
  obtain ⟨_,read⟩ := hit
  change ((last.monoPat.get? (c.key,c.unit,sp.lo,sp.hi)).orElse
    fun _ => last.patTy.get? (c.unit,sp.lo,sp.hi)) = some _ at read
  unfold Cx.patTyRec
  cases mono : c.st.monoPat.get? (c.key,c.unit,sp.lo,sp.hi) with
  | some => exact ⟨_,rfl⟩
  | none =>
    have plain : last.monoPat.get? (c.key,c.unit,sp.lo,sp.hi) = none :=
      Classical.byContradiction fun h => keep.2 _ h mono
    rw [plain] at read
    cases ordinary : c.st.patTy.get? (c.unit,sp.lo,sp.hi) with
    | some => exact ⟨_,rfl⟩
    | none =>
      exact (keep.1 _ (by rw [show last.patTy.get? _ = some _ from read]; simp) ordinary).elim

theorem EndpointValue.patternEntry (seen : EndpointValue c cut x) :
    ∃ last, BinderPath.Entry {c with st := last} x false ∧ Index.PatternSlots last c.st := by
  obtain ⟨_,_,_,_,_,body,dest,reg⟩ := seen.body
  obtain ⟨_,_,_,_,last,_,writer,suffix⟩ := reg.exit
  exact ⟨last,⟨_,_,_,_,_,body,reg.valid,dest,⟨reg.active,reg.home,reg.owner,by simp⟩,suffix⟩,
    writer.patterns⟩

theorem checkedEndpointBinders {g m loc}
    (known : BinderPath.CheckedPatterns {c with st := last} bs false)
    (keep : Index.PatternSlots last c.st)
    (hc : Check.checkModel g m true = .ok c.st)
    (gap : Requirements.BinderGap c bs loc) : False := by
  have sites : BinderPath.Present c bs :=
    fun _ _ _ hit => earlierPattern keep (known.sites hit).present
  obtain ⟨history⟩ := checkedHistory hc
  exact sites.patternOnly (Index.recorded history) gap (fun hit _ _ why => known.known hit why)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
