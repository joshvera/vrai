import Pipeline.Surface.Tr.Whole.Records.BodyExprDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyExprResolution
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWantRun
import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan

/-! F0019, #440. The effective source and destination of a
conversion must come from compatible recordings. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {st a b z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d n : Nat} {x : SExpr} {w : Option Check.Ty} {y v : V} {s : Span}
  {src dst : Check.Ty}

/-- A specialized visit never falls back to an ordinary type at
its own span. For a queued formula use the ordinary recording frame. -/
theorem SavedAddress.noCrossedType {q}
    (saved : SavedAddress q x a st) (selected : BodyLimits.roots st = .ok rs)
    (specific : st.monoTy.get? (q.key,a.cur,x.sp.lo,x.sp.hi) ≠ none) :
    st.tyAt.get? (a.cur,x.sp.lo,x.sp.hi) = none := by
  cases on : (a.inMono || a.synthetic) with
  | false => exact (specific (saved.plain on).1).elim
  | true =>
    cases inst : a.inMono with
    | false => exact saved.fallback inst on
    | true =>
      by_cases ordinary : st.tyAt.get? (a.cur,x.sp.lo,x.sp.hi) = none
      · exact ordinary
      have overlap := Registry.formulaOnly selected (saved.overlap inst ordinary)
      have frames := ordinaryFrames st fun u pos =>
        let values := Ordinary.pairValues (a := ⟨u,none,pos,none,none⟩) rfl
        RecordingFrame.Rules.ofIntrinsic Ordinary.passive values (Ordinary.intrinsic Ordinary.passive values)
      exact overlap.absent selected (.inl rfl) frames.1

theorem SavedAddress.conversion {g model q}
    (saved : SavedAddress q x a st) (history : History g model st)
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st)
    (unit : a.cur = c.unit) (key : c.key = q.key)
    (site : BodyLimits.site c x.sp = .ok ())
    (read : c.checkTy x.sp = .ok src) (want : c.wantAtRec c.unit x.sp = some dst) :
    BodyRecords.ConversionPair src dst := by
  have valid : BodyRecords.ConversionSources c.st := by
    rw [state]
    exact BodyRecords.checkedSources history
  apply (valid.pairOrCrossed site read want).resolve_right
  rintro ⟨specific,_,ordinary,_⟩
  rw [state,key,← unit] at specific
  rw [state,← unit] at ordinary
  exact ordinary (saved.noCrossedType selected specific)

/-- Read a nominal receiver before deciding whether its syntax is
self, a path, or a computed expression. The destination table cannot
supply a conversion for that nominal type. -/
theorem VisitPath.receiverPlain {f id j}
    (path : ValuePath rs c (d+3) b (.mk (.field x f) s) w (n+1))
    (selected : BodyLimits.roots st = .ok rs)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) (ty : y.ty = .def_ id)
    (base : c.tyAtRec c.unit x.sp = some y.ty)
    (scan : BodyLimits.Scanned j c n (.value x)) :
    c.wantAtRec c.unit x.sp = none := by
  cases want : c.wantAtRec c.unit x.sp with
  | none => rfl
  | some dst =>
    obtain ⟨_,_,checked⟩ := path.checkedModel
    obtain ⟨history⟩ := checkedHistory checked
    obtain ⟨_,_,_,_,_,root,lift⟩ := path.anchored.field
    obtain ⟨state,_,q,_,saved⟩ := root.committed history selected (lift (.here child))
    obtain ⟨_,unit,owner,_⟩ := exprPreserves child
    have key : c.key = q.key := Option.some.inj ((owner.trans path.owner).symm.trans saved.owner)
    have read : c.checkTy x.sp = .ok (.def_ id) := by
      rw [Cx.checkTy,base,ty]; rfl
    obtain ⟨j',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
    obtain ⟨sc,same,ok,_⟩ := BodyRecords.openScan scan
    have site := (BodyLimits.Failure.valueSite ok).1
    rw [same] at site
    have pair := saved.conversion history selected state (unit.trans (path.facts selected).caller)
      key site read want
    exact (BodyRecords.nominalSource pair.source).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
