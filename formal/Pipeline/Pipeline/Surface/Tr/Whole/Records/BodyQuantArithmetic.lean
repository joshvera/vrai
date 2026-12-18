import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent

/-! F0019, #440. Arithmetic operands of a computed range bound.
Keep the scanner's saved annotation scope through every descent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open BodyLimits

variable {c base : Cx} {a : ScanCx} {n d u : Nat} {x y : SExpr} {sp : Span}
  {op : BinaryOp} {key : String} {adjust : Bool} {Φ : FnTyEnv} {Γ : TyEnv}

/-- An expected-type scan of a fixed-width literal can end at the site.
An ordinary integer must reach the value scan and pay for it. -/
private theorem operandValue (ordinary : bvAt a x.sp = none)
    (scan : Failure.expected d a n x = .ok ()) :
    1 < n ∧ domainWalk d a (n-1) x = .ok () := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Failure.expectedSucc] at scan
    split at scan
    · rename_i immediate
      have bits : ∃ s w, a.tyAtRec a.unit x.sp = some (.bv s w) := by
        unfold Failure.immediate typed at immediate
        split at immediate <;> first | contradiction | exact ⟨_,_,by assumption⟩
      obtain ⟨_,_,hit⟩ := bits
      obtain ⟨_,layout⟩ := BodyExpr.siteLayout scan hit
      obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout layout rfl
      simp only [bvAt,hit,Bind.bind,Option.bind,layout] at ordinary
      contradiction
    · refine ⟨?_,scan⟩
      cases d with
      | zero => contradiction
      | succ i =>
        have room := (Failure.valueSite scan).2
        omega

/-- Both operands use the same residual budget in the same saved
scope. The expression pays separately for a recorded conversion. -/
theorem arithmeticVisits (kind : BodyExpr.Arithmetic op)
    (left : bvAt a x.sp = none) (right : bvAt a y.sp = none)
    (scan : domainWalk d a n (.mk (.binary op x y) sp) = .ok ()) :
    let fuel := n - Failure.charge a sp
    0 < d ∧ 3 < fuel ∧ domainWalk (d-1) a (fuel-3) x = .ok () ∧
      domainWalk (d-1) a (fuel-3) y = .ok () := by
  cases d with
  | zero => contradiction
  | succ i =>
    unfold domainWalk Failure.visit at scan
    obtain ⟨_,_,rest⟩ := splitRun scan
    obtain ⟨_,_,body⟩ := splitRun rest
    let fuel := n - Failure.charge a sp
    have both : Failure.expected i a (fuel-2) x = .ok () ∧
        Failure.expected i a (fuel-2) y = .ok () := by
      cases kind <;> obtain ⟨_,one,two⟩ := splitRun body <;> exact ⟨one,two⟩
    obtain ⟨room,lhs⟩ := operandValue left both.1
    have rhs := (operandValue right both.2).2
    exact ⟨Nat.succ_pos _,by change 3 < fuel; omega,lhs,rhs⟩

/-- The translator clears locals and self, but reads the same owner
and unit as the scanner. Neither change can select another width. -/
private theorem endpointOperands (state : c.st = base.st)
    (kind : BodyExpr.Arithmetic op)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (left : bvAt (endpointCx c key u) x.sp = none)
    (right : bvAt (endpointCx c key u) y.sp = none)
    (scan : domainWalk d (boundScope base key u) n (.mk (.binary op x y) sp) = .ok ()) :
    3 < n ∧ domainWalk (d-1) (boundScope base key u) (n-3) x = .ok () ∧
      domainWalk (d-1) (boundScope base key u) (n-3) y = .ok () := by
  have width (s : Span) : bvAt (boundScope base key u) s = bvAt (endpointCx c key u) s := by
    simp only [bvAt,Cx.tyAtRec,boundScope,endpointCx,state]
  have off : Failure.charge (boundScope base key u) sp = 0 := by
    simp only [endpointCx,Cx.wantAtRec,state] at plain
    simp only [Failure.charge,boundScope,Cx.wantAtRec,plain]
    rfl
  have ok := arithmeticVisits kind ((width _).trans left) ((width _).trans right) scan
  simpa only [off,Nat.sub_zero] using ok.2

/-- The same two operand translations work for all four integer
operations checked by the arithmetic accumulator. -/
private theorem integerArithmetic {k : Nat} (kind : BodyExpr.Arithmetic op)
    (plain : c.wantAtRec c.unit sp = none)
    (left : bvAt c x.sp = none) (right : bvAt c y.sp = none)
    (lhs : ∃ t, trAt (k+1) Φ Γ c .int x = .ok t)
    (rhs : ∃ t, trAt (k+1) Φ Γ c .int y = .ok t) :
    ∃ t, tr (k+3) Φ Γ c (.mk (.binary op x y) sp) = .ok ⟨.int,t⟩ := by
  obtain ⟨p,l⟩ := lhs
  obtain ⟨q,r⟩ := rhs
  have no : (bvAt c x.sp <|> bvAt c y.sp) = none := by rw [left,right]; rfl
  cases kind <;> rw [tr,plain,trBinary] <;> simp only [no,l,r] <;> exact ⟨_,rfl⟩

/-- No initial fuel inequality or child term is needed when both
operands are plain literals. The scan supplies the allowance. -/
theorem EndpointWrite.literalArithmetic
    (w : EndpointWrite c key (.mk (.binary op x y) sp) u adjust)
    (state : c.st = base.st) (kind : BodyExpr.Arithmetic op)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (left : PlainEndpoint (endpointCx c key u) x)
    (right : PlainEndpoint (endpointCx c key u) y) :
    EndpointInput d n Φ Γ base c key := by
  apply w.computed state (by intro i s h; cases h)
  intro check scan σ layout
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr check
  cases Option.some.inj ((trace.intLayout (st := c.st)).symm.trans layout)
  obtain ⟨room,_,_⟩ := endpointOperands state kind plain left.2.2 right.2.2 scan
  obtain ⟨k,eq⟩ : ∃ k, n-4 = k+4 := ⟨n-8,by omega⟩
  rw [eq]
  exact integerArithmetic (k := k+1) kind plain left.2.2 right.2.2 left.term right.term

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
