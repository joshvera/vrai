import Pipeline.Surface.Tr.Whole.Records.BodyEndpointFallback

/-! F0019, #440. A range endpoint is checked against Int. The scanner
reads the first writer's intrinsic type, up to literal narrowing on a later
visit to the same address. Separate that fact from fallback selection. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.EndpointRun
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (Agrees cells)
open BodyLimits (ScanCx typed site)
open BodyStmt.TypeWrite (Clean slot)
variable {c : ScanCx} {key : String} {e : Expr} {d : Nat} {b z : St} {v : V}

/-- The Int expectation does not perform the literal-to-Nat rewrite. -/
private theorem intType (value : V) : (Check.coerce value .int).ty = value.ty := by
  have no : Check.needsCoerce value.ty .int = false := by
    cases value.ty <;> rw [Check.needsCoerce.eq_def] <;> rfl
  simp [Check.coerce,no]

theorem written (run : EndpointRun c key e d b z v) (clean : Clean z c.key e.sp) :
    slot z c.key e.sp = some v.ty := by
  obtain ⟨_,raw,_,_,trace⟩ := BodyExpr.traceExpr run.checked
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  have active := run.progress.record.trans run.active
  have first := BodyStmt.TypeWrite.inner trace.body inner
  rcases BodyStmt.TypeWrite.expected first (trace.accepts .int rfl) meet with before | after
  · rw [trace.resultEq]
    exact (before _ active clean).trans (congrArg some (intType raw).symm)
  exact after _ active clean

/-- At the physical address there is no fallback. A clean final read
rules out both an incompatible type write and a specialized clash. -/
theorem physicalAt
    (types : Index.PreservesTypes (cells z) (cells c.st))
    (unit : z.cur = c.unit)
    (owned : (z.inMono || z.synthetic) = true → z.within = some c.key)
    (written : Clean z c.key e.sp → slot z c.key e.sp = some v.ty)
    (clear : (cells c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,e.sp.lo,e.sp.hi)).2 = false) :
    Agrees v.ty (cells c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,e.sp.lo,e.sp.hi)).1 := by
  obtain ⟨early,save⟩ := types _ _ clear
  apply save
  rw [← unit] at early ⊢
  have clean : Clean z c.key e.sp := by
    intro on
    rw [ite_eq_left on] at early
    exact ⟨owned on,(Bool.or_eq_false_iff.mp early).2⟩
  have stamp := written clean
  unfold slot at stamp
  split <;> split at stamp <;> first | exact stamp | contradiction

theorem physical (run : EndpointRun c key e d b z v)
    (clear : (cells c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,e.sp.lo,e.sp.hi)).2 = false) :
    Agrees v.ty (cells c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,e.sp.lo,e.sp.hi)).1 :=
  physicalAt (e := e) run.types (run.progress.cur.trans run.unit) run.owned run.written clear

/-- A specialized visit selects its own entry. An ordinary visit reads
the fallback only if no specialized entry masks it. -/
theorem readSlot
    (hit : Index.occupied c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,e.sp.lo,e.sp.hi))
    (read : (cells c.st (if z.inMono || z.synthetic then some c.key else none)
      (c.unit,e.sp.lo,e.sp.hi)).2 = false →
      Agrees v.ty (cells c.st (if z.inMono || z.synthetic then some c.key else none)
        (c.unit,e.sp.lo,e.sp.hi)).1)
    (ok : site c.toCx e.sp = .ok ())
    (fallback : (z.inMono || z.synthetic) = false →
      c.st.monoTy.get? (c.key,c.unit,e.sp.lo,e.sp.hi) = none) :
    Agrees v.ty (typed c.toCx e.sp) := by
  have mono := BodyExpr.siteNoClash ok
  have clear : ¬ TypeConflict c.toCx e.sp .expression :=
    fun clash => (SiteLimit.conflict .expression (.inl rfl) clash).rejects ok
  simp only [TypeConflict,Std.HashMap.contains_eq_isSome_getElem?,
    ← Std.HashMap.get?_eq_getElem?] at clear
  unfold typed Cx.tyAtRec
  cases mode : (z.inMono || z.synthetic) with
  | false =>
    rw [fallback mode] at clear ⊢
    rw [mode] at read
    exact read (Bool.eq_false_iff.mpr clear)
  | true =>
    rw [mode] at hit read
    obtain ⟨ty,found⟩ := Option.ne_none_iff_exists'.mp hit
    rw [found] at clear ⊢
    have agree := read (Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr clear,mono⟩)
    simp only [cells,↓reduceIte,found] at agree
    exact agree

/-- Even the empty-text specialization uses the specialized table. -/
theorem specializedAgreement (run : EndpointRun c key e d b z v)
    (ok : site c.toCx e.sp = .ok ()) (on : (z.inMono || z.synthetic) = true) :
    Agrees v.ty (typed c.toCx e.sp) :=
  readSlot (z := z) (v := v) (e := e) run.occupied run.physical ok (fun off => nomatch on.symm.trans off)

variable {g : Graph} {m : String}

/-- The checker history rules out masking the ordinary table, without
assuming a fresh specialization key or restricting the input names. -/
theorem agreement (run : EndpointRun c key e d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (ok : site c.toCx e.sp = .ok ()) :
    Agrees v.ty (typed c.toCx e.sp) :=
  readSlot (z := z) (v := v) (e := e) run.occupied run.physical ok (run.noShadow hc)

/-- Literal narrowing is the only alternative. In particular a slot
already narrowed to Nat can never revert to a provisional Int. -/
theorem exactType (run : EndpointRun c key e d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (ok : site c.toCx e.sp = .ok ())
    (fixed : Check.narrowsToNat v.ty .nat ≠ true) :
    typed c.toCx e.sp = some v.ty := by
  rcases run.agreement hc ok with same | ⟨bad,_⟩
  · exact same
  exact False.elim (fixed bad)

theorem layoutType (run : EndpointRun c key e d b z v)
    (hc : Check.checkModel g m true = .ok c.st)
    (ok : site c.toCx e.sp = .ok ()) :
    ∃ t, typed c.toCx e.sp = some t ∧
      Front.lay c.st Front.layDepth t = Front.lay c.st Front.layDepth v.ty := by
  rcases run.agreement hc ok with same | ⟨can,nat⟩
  · exact ⟨_,same,rfl⟩
  refine ⟨_,nat,?_⟩
  generalize h : v.ty = t at can ⊢
  cases t <;> first | contradiction | rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.EndpointRun
