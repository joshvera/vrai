import Pipeline.Surface.Tr.Whole.Records.BodyRecordStructScan
import Pipeline.Surface.Tr.Whole.Records.BodySiteFailure

/-! F0019, #440. The checker records a conversion only after an
intrinsic type write. Type and conversion lookups choose their
instance or ordinary address independently. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

-- A later nonnegative literal can replace the intrinsic type by Nat.
def ConversionSource (t : Check.Ty) : Prop :=
  t = .nat ∨ ∃ dst, Check.needsCoerce t dst = true

def CoveredWant (ty want : Option Check.Ty) (clash : Bool) : Prop :=
  want ≠ none → ∃ t, ty = some t ∧ (clash = false → ConversionSource t)

def ConversionSources (s : St) : Prop :=
  (∀ k, CoveredWant (s.tyAt.get? k) (s.wantAt.get? k)
    (s.typeClash.contains (.expression,none,k))) ∧
  (∀ k, CoveredWant (s.monoTy.get? k) (s.monoWant.get? k) (s.monoClash.contains k))

variable {s b z : St} {sp : Span} {c : Cx} {t : Check.Ty}

theorem nominalSource {id} : ¬ ConversionSource (.def_ id) := by
  rintro (bad | ⟨dst,bad⟩)
  · contradiction
  rw [Check.needsCoerce.eq_def] at bad
  split at bad <;> first | contradiction | (cases dst <;> contradiction)

/-- If an ineligible type has an effective conversion, it must read
the type from the instance and the conversion from the ordinary table. -/
theorem ConversionSources.crossed (valid : ConversionSources c.st)
    (site : BodyLimits.site c sp = .ok ()) (read : c.checkTy sp = .ok t)
    (no : ¬ ConversionSource t) (hit : c.wantAtRec c.unit sp ≠ none) :
    c.st.monoTy.get? (c.key,c.unit,sp.lo,sp.hi) ≠ none ∧
    c.st.monoWant.get? (c.key,c.unit,sp.lo,sp.hi) = none ∧
    c.st.tyAt.get? (c.unit,sp.lo,sp.hi) ≠ none ∧
    c.st.wantAt.get? (c.unit,sp.lo,sp.hi) ≠ none := by
  let k := (c.unit,sp.lo,sp.hi)
  have empty : c.st.monoWant.get? (c.key,k) = none := by
    apply Classical.byContradiction
    intro present
    obtain ⟨src,typed,allow⟩ := valid.2 _ present
    have srcOK := allow (BodyExpr.siteNoClash site)
    dsimp only [k] at typed
    simp only [Cx.checkTy,Cx.tyAtRec,typed,Option.orElse,pure,Except.pure] at read
    cases read
    exact no srcOK
  have ordinary : c.st.wantAt.get? k ≠ none := by
    rw [Cx.wantAtRec,empty] at hit
    exact hit
  obtain ⟨src,typed,allow⟩ := valid.1 _ ordinary
  refine ⟨?_,empty,by rw [typed]; simp,ordinary⟩
  intro miss
  have clean : c.st.typeClash.contains (.expression,none,k) = false := by
    apply Bool.eq_false_iff.mpr
    intro clash
    apply BodyLayout.SiteLimit.rejects (.conflict .expression (.inl rfl) ?_) site
    simp only [BodyLayout.TypeConflict,Std.HashMap.contains_eq_isSome_getElem?,
      ← Std.HashMap.get?_eq_getElem?,miss,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    exact clash
  have srcOK := allow clean
  dsimp only [k] at typed
  simp only [Cx.checkTy,Cx.tyAtRec,miss,Option.orElse,typed,pure,Except.pure] at read
  cases read
  exact no srcOK

theorem Visit.nominalOverlap {st : St} {rs : BodyLimits.RequestRoots st}
    {d e w raw mid result n Γ τ id}
    (here : Visit rs d b e w raw mid result z n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) (kind : Enclosing e.k)
    (valid : ConversionSources c.st) (ty : raw.ty = .def_ id)
    (hit : c.wantAtRec c.unit e.sp ≠ none) :
    BodyExpr.Registry.FormulaOverlap c.st c.key c.unit e.sp := by
  obtain ⟨specific,_,ordinary,_⟩ :=
    valid.crossed here.site (here.readDef selected kind ty) nominalSource hit
  exact here.typeOverlap selected kind specific ordinary

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
