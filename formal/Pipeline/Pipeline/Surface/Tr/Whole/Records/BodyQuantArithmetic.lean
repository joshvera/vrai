import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe
import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBinary
import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyExprNested
import Pipeline.Surface.Tr.Whole.Records.BodyStmtProjection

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
      obtain ⟨_,layout⟩ := BodyExpr.siteLayout (BodyLimits.splitRun scan).choose_spec.1 hit
      obtain ⟨_,_,rfl⟩ := BodyExpr.bitsLayout layout rfl
      simp only [bvAt,hit,Bind.bind,Option.bind,layout] at ordinary
      contradiction
    · refine ⟨?_,scan⟩
      cases d with
      | zero => contradiction
      | succ i =>
        have room := (Failure.valueSite scan).2
        omega

private theorem arithmeticExpected {i : Nat} (kind : BodyExpr.Arithmetic op)
    (scan : domainWalk (i+1) a n (.mk (.binary op x y) sp) = .ok ()) :
    let fuel := n - Failure.charge a sp
    Failure.expected i a (fuel-2) x = .ok () ∧ Failure.expected i a (fuel-2) y = .ok () := by
  unfold domainWalk Failure.visit at scan
  obtain ⟨_,_,rest⟩ := splitRun scan
  obtain ⟨_,_,body⟩ := splitRun rest
  cases kind <;> obtain ⟨_,one,two⟩ := splitRun body <;> exact ⟨one,two⟩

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
    let fuel := n - Failure.charge a sp
    have both := arithmeticExpected kind scan
    obtain ⟨room,lhs⟩ := operandValue left both.1
    have rhs := (operandValue right both.2).2
    exact ⟨Nat.succ_pos _,by change 3 < fuel; omega,lhs,rhs⟩

/-- Without a fixed width, subtraction inspects the left value's type
before choosing integer subtraction or set difference. Only the right
operand pays for an expected type. -/
theorem subtractionVisits (left : bvAt a x.sp = none) (right : bvAt a y.sp = none)
    (scan : domainWalk d a n (.mk (.binary .sub x y) sp) = .ok ()) :
    let fuel := n - Failure.charge a sp
    0 < d ∧ 3 < fuel ∧ domainWalk (d-1) a (fuel-2) x = .ok () ∧
      domainWalk (d-1) a (fuel-3) y = .ok () := by
  cases d with
  | zero => contradiction
  | succ i =>
    unfold domainWalk Failure.visit at scan
    obtain ⟨_,_,rest⟩ := splitRun scan
    obtain ⟨_,_,body⟩ := splitRun rest
    let fuel := n - Failure.charge a sp
    change (if probeBits a x y then
        Failure.expected i a (fuel-2) x >>= fun _ => Failure.expected i a (fuel-2) y
      else domainWalk i a (fuel-2) x >>= fun _ => Failure.expected i a (fuel-2) y) =
        .ok () at body
    rw [probeBits_eq,left,right,ite_eq_right (by decide)] at body
    obtain ⟨_,one,two⟩ := splitRun body
    obtain ⟨room,rhs⟩ := operandValue (d := i) (n := fuel-2) right two
    exact ⟨Nat.succ_pos _,by change 3 < fuel; omega,one,rhs⟩

/-- The translator clears locals and self, but reads the same owner
and unit as the scanner. Neither change can select another width. -/
private theorem endpointWidth (state : c.st = base.st) (s : Span) :
    bvAt (boundScope base key u) s = bvAt (endpointCx c key u) s := by
  simp only [bvAt,Cx.tyAtRec,boundScope,endpointCx,state]

private theorem endpointCharge (state : c.st = base.st)
    (plain : (endpointCx c key u).wantAtRec u sp = none) :
    Failure.charge (boundScope base key u) sp = 0 := by
  simp only [endpointCx,Cx.wantAtRec,state] at plain
  simp only [Failure.charge,boundScope,Cx.wantAtRec,plain]
  rfl

private theorem endpointOperands (state : c.st = base.st)
    (kind : BodyExpr.Arithmetic op)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (left : bvAt (endpointCx c key u) x.sp = none)
    (right : bvAt (endpointCx c key u) y.sp = none)
    (scan : domainWalk d (boundScope base key u) n (.mk (.binary op x y) sp) = .ok ()) :
    3 < n ∧ domainWalk (d-1) (boundScope base key u) (n-3) x = .ok () ∧
      domainWalk (d-1) (boundScope base key u) (n-3) y = .ok () := by
  have ok := arithmeticVisits kind ((endpointWidth state _).trans left)
    ((endpointWidth state _).trans right) scan
  simpa only [endpointCharge state plain,Nat.sub_zero] using ok.2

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

/-- Literal arithmetic can also occur as a nested operand, with
the smaller depth and budget supplied by the enclosing operation. -/
theorem literalArithmeticValue (state : c.st = base.st) (kind : BodyExpr.Arithmetic op)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (left : PlainEndpoint (endpointCx c key u) x)
    (right : PlainEndpoint (endpointCx c key u) y)
    (scan : domainWalk d (boundScope base key u) n (.mk (.binary op x y) sp) = .ok ()) :
    ∃ t, tr n Φ Γ (endpointCx c key u) (.mk (.binary op x y) sp) = .ok ⟨.int,t⟩ := by
  obtain ⟨room,_,_⟩ := endpointOperands state kind plain left.2.2 right.2.2 scan
  obtain ⟨k,eq⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  rw [eq]
  exact integerArithmetic (k := k+1) kind plain left.2.2 right.2.2 left.term right.term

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
  exact literalArithmeticValue state kind plain left right scan

/-- A computed operand supplies its value at the scan's exact budget.
A plain literal needs only the positive visit. -/
def OperandValue (d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : ScanCx) (c : Cx)
    (x : SExpr) : Prop :=
  domainWalk d a n x = .ok () → ¬ PlainEndpoint c x →
    ∃ t, tr n Φ Γ c x = .ok ⟨.int,t⟩

private theorem OperandValue.term (child : OperandValue d n Φ Γ a c x)
    (positive : 0 < n) (paid : domainWalk d a n x = .ok ()) :
    ∃ t, tr n Φ Γ c x = .ok ⟨.int,t⟩ := by
  by_cases literal : PlainEndpoint c x
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    exact literal.value
  · exact child paid literal

private theorem integerSubtraction {k : Nat} (plain : c.wantAtRec c.unit sp = none)
    (left : bvAt c x.sp = none) (right : bvAt c y.sp = none)
    (lhs : ∃ t, tr (k+1) Φ Γ c x = .ok ⟨.int,t⟩)
    (rhs : ∃ t, tr k Φ Γ c y = .ok ⟨.int,t⟩) :
    ∃ t, tr (k+3) Φ Γ c (.mk (.binary .sub x y) sp) = .ok ⟨.int,t⟩ := by
  obtain ⟨p,l⟩ := lhs
  obtain ⟨q,r⟩ := rhs
  have no : (bvAt c x.sp <|> bvAt c y.sp) = none := by rw [left,right]; rfl
  rw [tr,plain,trBinary]
  simp only [no,l,BodyExpr.intAt r]
  exact ⟨_,rfl⟩

private theorem subtractionValue
    (state : c.st = base.st)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (left : bvAt (endpointCx c key u) x.sp = none)
    (right : bvAt (endpointCx c key u) y.sp = none)
    (lhs : OperandValue (d-1) (n-2) Φ Γ (boundScope base key u) (endpointCx c key u) x)
    (rhs : OperandValue (d-1) (n-3) Φ Γ (boundScope base key u) (endpointCx c key u) y)
    (scan : domainWalk d (boundScope base key u) n (.mk (.binary .sub x y) sp) = .ok ()) :
    ∃ t, tr n Φ Γ (endpointCx c key u) (.mk (.binary .sub x y) sp) = .ok ⟨.int,t⟩ := by
  have visits := subtractionVisits ((endpointWidth state _).trans left)
    ((endpointWidth state _).trans right) scan
  simp only [endpointCharge state plain,Nat.sub_zero] at visits
  obtain ⟨_,room,one,two⟩ := visits
  have l := lhs.term (by omega) one
  rw [show n-2 = n-3+1 by omega] at l
  have term := integerSubtraction plain left right l (rhs.term (by omega) two)
  rwa [show n-3+3 = n by omega] at term

/-- The left integer value excludes set difference. The right value
is checked against Int by the translator at one unit less. -/
theorem EndpointWrite.subtraction
    (visit : EndpointWrite c key (.mk (.binary .sub x y) sp) u adjust)
    (state : c.st = base.st)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (left : bvAt (endpointCx c key u) x.sp = none)
    (right : bvAt (endpointCx c key u) y.sp = none)
    (lhs : OperandValue (d-1) (n-6) Φ Γ (boundScope base key u) (endpointCx c key u) x)
    (rhs : OperandValue (d-1) (n-7) Φ Γ (boundScope base key u) (endpointCx c key u) y) :
    EndpointInput d n Φ Γ base c key := by
  apply visit.computed state (by intro i s h; cases h)
  intro check scan σ layout
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr check
  cases Option.some.inj ((trace.intLayout (st := c.st)).symm.trans layout)
  exact subtractionValue state plain left right lhs rhs scan

open _root_.Surface.Check (St V)
open BodyExpr (CheckedPair PairPosition scalar ArithSpine)
variable {i j : Nat} {b z : St} {w : Option Check.Ty} {v : V}

/-- Keep the post-state of this occurrence. Only a non-plain
operand needs a child translation, at its actual scan allowance. -/
def OperandInput (d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : ScanCx) (c : Cx)
    (x : SExpr) (z : St) : Prop :=
  BodyStmt.TypeWrite.Survives c z x.sp ∧ OperandValue d n Φ Γ a c x

private theorem operandRecord (run : (Check.exprAt i x w).run b = .ok (v,z))
    (on : b.record = true) : z.record = true :=
  (((BodyHistory.Pass.step i).exprAt _ _).run (b := true) run).record.trans on

private theorem OperandInput.ordinary (input : OperandInput d n Φ Γ a c x z)
    (run : (Check.exprAt i x w).run b = .ok (v,z))
    (on : b.record = true) (ty : scalar v.ty = some .int) : bvAt c x.sp = none := by
  obtain ⟨t,read,compat,_⟩ := BodyStmt.TypeWrite.agreement run on input.1
  have layout : Front.lay c.st Front.layDepth t = some .int :=
    (BodyExpr.compatibleLayout compat).trans ((BodyExpr.scalarLayout ty c.st).trans rfl)
  simp only [bvAt,read,Bind.bind,Option.bind,layout]

private theorem OperandInput.term (input : OperandInput d n Φ Γ a c x z)
    (positive : 0 < n) (paid : domainWalk d a n x = .ok ()) :
    ∃ t, trAt (n+1) Φ Γ c .int x = .ok t := by
  obtain ⟨t,child⟩ := input.2.term positive paid
  exact ⟨t,BodyExpr.intAt child⟩

/-- The second operand starts in the first operand's post-state,
including when the checker visits a nonliteral right side first. -/
def PairInputs (i d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : ScanCx) (c : Cx)
    (b : St) (x y : SExpr) : Prop :=
  ∀ {side s e want v z}, PairPosition i b x y side s e want →
    (Check.exprAt i e want).run s = .ok (v,z) → scalar v.ty = some .int →
    OperandInput d n Φ Γ a c e z

private theorem pairTerms
    (state : c.st = base.st) (kind : BodyExpr.Arithmetic op)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (on : b.record = true) (pair : CheckedPair i b x y .int)
    (scan : domainWalk d (boundScope base key u) n (.mk (.binary op x y) sp) = .ok ())
    (children : PairInputs i (d-1) (n-3) Φ Γ (boundScope base key u) (endpointCx c key u) b x y) :
    ∃ t, tr n Φ Γ (endpointCx c key u) (.mk (.binary op x y) sp) = .ok ⟨.int,t⟩ := by
  have combine {p q : St}
      (left : OperandInput (d-1) (n-3) Φ Γ (boundScope base key u) (endpointCx c key u) x p)
      (right : OperandInput (d-1) (n-3) Φ Γ (boundScope base key u) (endpointCx c key u) y q)
      (lx : bvAt (endpointCx c key u) x.sp = none)
      (ry : bvAt (endpointCx c key u) y.sp = none) :
      ∃ t, tr n Φ Γ (endpointCx c key u) (.mk (.binary op x y) sp) = .ok ⟨.int,t⟩ := by
    obtain ⟨room,lhs,rhs⟩ := endpointOperands state kind plain lx ry scan
    have translated := integerArithmetic kind plain lx ry
      (left.term (by omega) lhs) (right.term (by omega) rhs)
    rwa [show n-3+3 = n by omega] at translated
  cases pair with
  | left order lhs _ rhs lt rt =>
    have left := children (.lhs order) lhs lt
    have right := children (.sibling order lhs) rhs rt
    exact combine left right (left.ordinary lhs on lt)
      (right.ordinary rhs (operandRecord lhs on) rt)
  | right order rhs lhs lt rt =>
    have right := children (.rhs order rhs) rhs rt
    have left := children (.inferred order rhs) lhs lt
    exact combine left right (left.ordinary lhs (operandRecord rhs on) lt)
      (right.ordinary rhs on rt)

/-- Both checker branches return the integer scalar. Retain the
body trace for the accumulator and the actual depth in either case. -/
private theorem checkedArithmetic {σ : Ty} (kind : BodyExpr.Arithmetic op)
    (check : (Check.exprAt j (.mk (.binary op x y) sp) (some .int)).run b = .ok (v,z))
    (layout : Front.lay c.st Front.layDepth v.ty = some σ) :
    σ = .int ∧
    ((BodyExpr.sameLeft op x ≠ true ∧ ∃ h, j = h+6 ∧ CheckedPair h b x y .int) ∨
     (BodyExpr.sameLeft op x = true ∧ ∃ h raw m, j = h+4 ∧
       BodyExpr.Trace (h+2) b (.mk (.binary op x y) sp) (some .int) raw m v z ∧
       ArithSpine op h .int (h+4) b (.mk (.binary op x y) sp) raw m)) := by
  obtain ⟨k,raw,m,depth,trace⟩ := BodyExpr.traceExpr check
  refine ⟨Option.some.inj (layout.symm.trans trace.intLayout),?_⟩
  cases k with
  | zero =>
    have impossible := trace.body
    rw [Check.exprBodyAt.eq_1] at impossible
    contradiction
  | succ k =>
    obtain ⟨t,ty,checked⟩ := BodyExpr.arithmeticRun kind trace.body
    have int : scalar raw.ty = some .int := trace.scalarEq.symm.trans trace.scalarExpected
    cases Option.some.inj (ty.symm.trans int)
    rcases checked with ⟨single,i,rfl,pair⟩ | ⟨chain,i,rfl,tree⟩
    · exact .inl ⟨single,i,depth,pair⟩
    · exact .inr ⟨chain,i,raw,m,depth,trace,tree⟩

/-- A non-flattened arithmetic endpoint checks a pair six checker
steps below exprAt. Each operand has spent four units on the domain
and three on the arithmetic expression. -/
theorem EndpointWrite.arithmeticPair
    (visit : EndpointWrite c key (.mk (.binary op x y) sp) u adjust)
    (state : c.st = base.st) (kind : BodyExpr.Arithmetic op)
    (single : BodyExpr.sameLeft op x ≠ true)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (children : PairInputs (visit.depth-6) (d-1) (n-7) Φ Γ
      (boundScope base key u) (endpointCx c key u)
      { visit.before with body := Check.freshBody (.const false) } x y) :
    EndpointInput d n Φ Γ base c key := by
  apply visit.computed state (by intro i s h; cases h)
  intro check scan σ layout
  obtain ⟨rfl,checked⟩ := checkedArithmetic (c := c) kind check layout
  rcases checked with ⟨_,i,depth,pair⟩ | ⟨chain,_⟩
  · rw [depth] at children
    refine pairTerms state kind plain ?_ pair scan ?_
    · exact visit.record
    · exact @children
  · exact False.elim (single chain)

/-- Only the first leaf and the right operands have expression
checks. At a skipped prefix the translation still reads its width
and coercion. Follow the actual accumulator into each right operand. -/
def ChainInputs (op : BinaryOp) (i : Nat) (Φ : FnTyEnv) (Γ : TyEnv)
    (a : ScanCx) (c : Cx) (b : St) (j d n : Nat) (e : SExpr) (v : V) (z : St) : Prop :=
  if j = i then OperandInput d n Φ Γ a c e z
  else match e with
    | .mk (.binary _ l r) s =>
      c.wantAtRec c.unit s = none ∧
      ∀ h p m q, ArithSpine op i .int h b l p m →
        (Check.exprAt i r (some .int)).run m = .ok (q,z) → scalar q.ty = some .int →
        (Check.binaryValuesAt i op p q s).run z = .ok (v,z) →
        (h ≠ i → bvAt c l.sp = none) ∧
        ChainInputs op i Φ Γ a c b h (d-1) (n-3) l p m ∧
        OperandInput (d-1) (n-3) Φ Γ a c r z
    | _ => False
termination_by structural e

private theorem chainTerms
    (state : c.st = base.st) (kind : BodyExpr.Arithmetic op)
    (on : b.record = true) (tree : ArithSpine op i .int j b x v z)
    (children : ChainInputs op i Φ Γ (boundScope base key u) (endpointCx c key u)
      b j d n x v z) :
    z.record = true ∧ (j = i → bvAt (endpointCx c key u) x.sp = none) ∧
    (domainWalk d (boundScope base key u) n x = .ok () →
      if j = i then ∃ t, trAt (n+1) Φ Γ (endpointCx c key u) .int x = .ok t
      else ∃ t, tr n Φ Γ (endpointCx c key u) x = .ok ⟨.int,t⟩) := by
  induction tree generalizing d n with
  | leaf _ run ty =>
    rw [ChainInputs.eq_def,ite_eq_left rfl] at children
    refine ⟨operandRecord run on,fun _ => children.ordinary run on ty,?_⟩
    intro scan
    rw [ite_eq_left rfl]
    apply children.term _ scan
    cases d with
    | zero => contradiction
    | succ _ =>
      have room := (Failure.valueSite scan).2
      omega
  | @branch j b m z l r p q v s left right ty combine ih =>
    have ne : i+4 ≠ i := by omega
    rw [ChainInputs.eq_def,ite_eq_right ne] at children
    obtain ⟨plain,more⟩ := children
    obtain ⟨skip,lp,rp⟩ := more j p m q left right ty combine
    obtain ⟨mid,read,term⟩ := ih on lp
    have lx : bvAt (endpointCx c key u) l.sp = none := by
      by_cases eq : j = i
      · exact read eq
      · exact skip eq
    have ry := rp.ordinary right mid ty
    refine ⟨operandRecord right mid,fun h => False.elim (ne h),?_⟩
    intro scan
    rw [ite_eq_right ne]
    obtain ⟨room,lhs,rhs⟩ := endpointOperands state kind plain lx ry scan
    have first := term lhs
    have asInt : ∃ t, trAt (n-3+1) Φ Γ (endpointCx c key u) .int l = .ok t := by
      split at first
      · exact first
      · obtain ⟨t,run⟩ := first
        exact ⟨t,BodyExpr.intAt run⟩
    have translated := integerArithmetic kind plain lx ry asInt (rp.term (by omega) rhs)
    rwa [show n-3+3 = n by omega] at translated

/-- The checker flattens a repeated operator on the left. Its
accumulator leaves all run at one checker depth, while the scanner
and translator descend through the original binary syntax. -/
theorem EndpointWrite.arithmeticChain
    (visit : EndpointWrite c key (.mk (.binary op x y) sp) u adjust)
    (state : c.st = base.st) (kind : BodyExpr.Arithmetic op)
    (chain : BodyExpr.sameLeft op x = true)
    (children : ∀ h raw m, visit.depth = h+4 →
      BodyExpr.Trace (h+2) { visit.before with body := Check.freshBody (.const false) }
        (.mk (.binary op x y) sp) (some .int) raw m visit.value visit.after →
      ArithSpine op h .int (h+4) { visit.before with body := Check.freshBody (.const false) }
        (.mk (.binary op x y) sp) raw m →
      ChainInputs op h Φ Γ (boundScope base key u) (endpointCx c key u)
        { visit.before with body := Check.freshBody (.const false) }
        (h+4) d (n-4) (.mk (.binary op x y) sp) raw m) :
    EndpointInput d n Φ Γ base c key := by
  apply visit.computed state (by intro i s h; cases h)
  intro check scan σ layout
  obtain ⟨rfl,checked⟩ := checkedArithmetic (c := c) kind check layout
  rcases checked with ⟨other,_⟩ | ⟨_,h,raw,m,depth,trace,tree⟩
  · exact False.elim (other chain)
  have inputs := children h raw m depth trace tree
  have term := (chainTerms state kind (b := { visit.before with
    body := Check.freshBody (.const false) }) visit.record tree inputs).2.2 scan
  rwa [ite_eq_right (show h+4 ≠ h by omega)] at term

/-- A subtraction producing an integer scalar cannot have selected
the fixed-width, decimal or set branch. -/
private theorem subtractionInt {p q : V}
    (run : (Check.binaryValuesAt i .sub p q sp).run b = .ok (v,z))
    (int : scalar v.ty = some .int) : scalar p.ty = some .int := by
  by_cases numeric : Check.isInt p.ty = true
  · cases eq : p.ty <;> rw [eq] at numeric <;> first | contradiction | rfl
  cases i with
  | zero => rw [Check.binaryValuesAt] at run; contradiction
  | succ i =>
    rw [Check.binaryValuesAt.eq_def] at run
    have keep : (BinaryOp.sub == BinaryOp.union || BinaryOp.sub == BinaryOp.concat) = false := rfl
    simp only [numeric,keep,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    repeat' first
      | solve | cases run; exact int
      | solve
        | obtain ⟨_,_,same,next⟩ := BodyHistory.bindRun run
          cases same
          simp only [numeric] at next
          cases next
          exact int
      | solve
        | obtain ⟨_,_,fail,_⟩ := BodyHistory.bindRun run
          obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun fail
          contradiction
      | split at run

private theorem subtractionBody
    (check : (Check.exprAt j (.mk (.binary .sub x y) sp) (some .int)).run b = .ok (v,z)) :
    ∃ k raw m, j = k+4 ∧
      BodyExpr.Trace (k+2) b (.mk (.binary .sub x y) sp) (some .int) raw m v z ∧
      scalar raw.ty = some .int ∧
      (if BodyExpr.sameLeft .sub x then Check.typedChainAt k .sub x y (some .int) sp
        else Check.defaultBinaryAt k .sub x y (some .int) sp).run b = .ok (raw,m) := by
  obtain ⟨k,raw,m,depth,trace⟩ := BodyExpr.traceExpr check
  have int : scalar raw.ty = some .int := trace.scalarEq.symm.trans trace.scalarExpected
  have body := trace.body
  cases k with
  | zero => rw [Check.exprBodyAt.eq_1] at body; contradiction
  | succ k =>
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    cases k with
    | zero => rw [Check.binaryAt] at body; contradiction
    | succ k =>
      refine ⟨k,raw,m,depth,trace,int,?_⟩
      rw [Check.binaryAt.eq_def] at body
      exact body

private theorem checkedSubtraction
    (single : BodyExpr.sameLeft .sub x ≠ true)
    (check : (Check.exprAt j (.mk (.binary .sub x y) sp) (some .int)).run b = .ok (v,z)) :
    ∃ i, j = i+6 ∧ CheckedPair i b x y .int := by
  obtain ⟨k,raw,m,depth,_,int,run⟩ := subtractionBody check
  rw [ite_eq_right single] at run
  cases k with
  | zero => rw [Check.defaultBinaryAt] at run; contradiction
  | succ k =>
    have pair : (Check.pairAt k x y >>= fun pq =>
        Check.binaryValuesAt k .sub pq.1 pq.2 sp).run b = .ok (raw,m) := by
      rw [Check.defaultBinaryAt.eq_def] at run
      exact run
    obtain ⟨⟨p,q⟩,a,first,next⟩ := BodyHistory.bindRun pair
    cases k with
    | zero => rw [Check.pairAt] at first; contradiction
    | succ i =>
      exact ⟨i,depth,BodyExpr.pairRun first (subtractionInt next int)⟩

/-- Keep the two post-states in syntax order. The checker can visit the
right first, whereas the translator always gives the left the larger
budget. A repeated operand must still use the appropriate position. -/
def SubtractionInputs (i d n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : ScanCx) (c : Cx)
    (b : St) (x y : SExpr) : Prop :=
  let inputs := fun l r =>
    OperandInput d (n-2) Φ Γ a c x l ∧ OperandInput d (n-3) Φ Γ a c y r
  (∀ {p l q r}, BodyExpr.LeftFirst b x y →
    (Check.exprAt i x none).run b = .ok (p,l) →
    (Check.exprAt i y (some (Check.siblingTy p.ty))).run l = .ok (q,r) →
    scalar p.ty = some .int → scalar q.ty = some .int → inputs l r) ∧
  (∀ {p l q r want}, BodyExpr.RightFirst b x y q want →
    (Check.exprAt i y none).run b = .ok (q,r) →
    (Check.exprAt i x want).run r = .ok (p,l) →
    scalar p.ty = some .int → scalar q.ty = some .int → inputs l r)

private theorem subtractionOperands (on : b.record = true) (pair : CheckedPair i b x y .int)
    (children : SubtractionInputs i d n Φ Γ a c b x y) :
    bvAt c x.sp = none ∧ bvAt c y.sp = none ∧
    OperandValue d (n-2) Φ Γ a c x ∧ OperandValue d (n-3) Φ Γ a c y := by
  cases pair with
  | left order lhs _ rhs lt rt =>
    obtain ⟨l,r⟩ := children.1 order lhs rhs lt rt
    exact ⟨l.ordinary lhs on lt,r.ordinary rhs (operandRecord lhs on) rt,l.2,r.2⟩
  | right order rhs lhs lt rt =>
    obtain ⟨l,r⟩ := children.2 order rhs lhs lt rt
    exact ⟨l.ordinary lhs (operandRecord rhs on) lt,r.ordinary rhs on rt,l.2,r.2⟩

private theorem binaryOriginal {e : SExpr} {exclusive : Bool}
    (payload : BodyLayout.PayloadOf e exclusive (.mk (.binary op x y) sp) adjust) :
    e = .mk (.binary op x y) sp := by cases payload; rfl

/-- A non-chain subtraction with an integer expectation checks both
operands as integer scalars. Only their actual writes have to survive. -/
theorem EndpointWrite.subtractionPair
    (visit : EndpointWrite c key (.mk (.binary .sub x y) sp) u adjust)
    (state : c.st = base.st) (single : BodyExpr.sameLeft .sub x ≠ true)
    (plain : (endpointCx c key u).wantAtRec u sp = none)
    (children : SubtractionInputs (visit.depth-6) (d-1) (n-4) Φ Γ
      (boundScope base key u) (endpointCx c key u)
      { visit.before with body := Check.freshBody (.const false) } x y) :
    EndpointInput d n Φ Γ base c key := by
  have check := visit.check
  rw [binaryOriginal visit.payload] at check
  obtain ⟨i,depth,pair⟩ := checkedSubtraction single check
  rw [depth] at children
  have on : ({ visit.before with body := Check.freshBody (.const false) } : St).record = true :=
    visit.record
  obtain ⟨left,right,l,r⟩ := subtractionOperands on pair children
  exact visit.subtraction state plain left right l r

open BodyHistory (bindRun)
open _root_.Surface.Check (St V)
variable {p : V}

private def differenceTail (i : Nat) (p : V) (xs : List (SExpr × Span)) : Check.M V := do
  let mut acc := p
  for (e,s) in xs do
    let (l,r) ← Check.pairRhsAt i acc e
    acc ← Check.binaryValuesAt i .sub l r s
  return acc

private theorem nextDifference {xs}
    (h : (differenceTail i p ((x,sp)::xs)).run b = .ok (v,z)) :
    ∃ l r a q m, (Check.pairRhsAt i p x).run b = .ok ((l,r),a) ∧
      (Check.binaryValuesAt i .sub l r sp).run a = .ok (q,m) ∧
      (differenceTail i q xs).run m = .ok (v,z) := by
  unfold differenceTail at *
  simp only [List.forIn_cons,bind_assoc,pure_bind] at h
  obtain ⟨⟨l,r⟩,a,run,rest⟩ := bindRun h
  obtain ⟨q,m,next,tail⟩ := bindRun rest
  exact ⟨l,r,a,q,m,run,next,tail⟩

private def differenceStart (i : Nat) (args : SExpr × List (SExpr × Span)) : Check.M V := do
  let (e,xs) := args
  let (f,s) := xs.head!
  let (l,r) ← Check.pairAt i e f
  let acc ← Check.binaryValuesAt i .sub l r s
  differenceTail i acc xs.tail

private theorem differenceRun
    (h : (Check.typedChainAt (i+1) .sub x y (some .int) sp).run b = .ok (v,z)) :
    (differenceStart i (Check.chain .sub x y sp)).run b = .ok (v,z) := by
  rw [Check.typedChainAt.eq_def] at h
  exact h

private theorem firstDifference {xs}
    (h : (differenceStart i (x,(y,sp)::xs)).run b = .ok (v,z)) :
    ∃ l r a q m, (Check.pairAt i x y).run b = .ok ((l,r),a) ∧
      (Check.binaryValuesAt i .sub l r sp).run a = .ok (q,m) ∧
      (differenceTail i q xs).run m = .ok (v,z) := by
  unfold differenceStart at h
  obtain ⟨⟨l,r⟩,a,run,rest⟩ := bindRun h
  obtain ⟨q,m,next,tail⟩ := bindRun rest
  exact ⟨l,r,a,q,m,run,next,tail⟩

/-- The first difference checks a pair. Every subsequent step takes
the actual accumulator from the preceding subtraction. -/
inductive DifferenceRun (i : Nat) (b : St) : SExpr → V → St → Prop where
  | first {x y s l r a q m}
      (atomic : BodyExpr.sameLeft .sub x ≠ true)
      (pair : (Check.pairAt i x y).run b = .ok ((l,r),a))
      (combine : (Check.binaryValuesAt i .sub l r s).run a = .ok (q,m)) :
      DifferenceRun i b (.mk (.binary .sub x y) s) q m
  | next {x y s p z l r a q m}
      (prior : DifferenceRun i b x p z)
      (pair : (Check.pairRhsAt i p y).run z = .ok ((l,r),a))
      (combine : (Check.binaryValuesAt i .sub l r s).run a = .ok (q,m)) :
      DifferenceRun i b (.mk (.binary .sub x y) s) q m

private theorem differencePrefix (e : SExpr) (xs : List (SExpr × Span))
    (run : (differenceStart i (Check.chain.go .sub e xs)).run b = .ok (v,z)) :
    if BodyExpr.sameLeft .sub e then
      ∃ p a, DifferenceRun i b e p a ∧ (differenceTail i p xs).run a = .ok (v,z)
    else (differenceStart i (e,xs)).run b = .ok (v,z) := by
  induction e,xs using Check.chain.go.induct .sub with
  | case1 tail op l r s same ih =>
    rw [Check.chain.go.eq_def] at run
    simp only [same,↓reduceIte] at run
    have eq : op = .sub := by cases op <;> first | rfl | contradiction
    subst op
    rw [ite_eq_left (by rfl)]
    have prefixRun := ih run
    split at prefixRun
    · obtain ⟨p,a,prev,rest⟩ := prefixRun
      obtain ⟨_,_,_,_,_,pair,combine,more⟩ := nextDifference rest
      exact ⟨_,_,.next prev pair combine,more⟩
    · obtain ⟨_,_,_,_,_,pair,combine,more⟩ := firstDifference prefixRun
      exact ⟨_,_,.first (by assumption) pair combine,more⟩
  | case2 tail op l r s other =>
    rw [Check.chain.go.eq_def] at run
    simp only [other] at run
    rwa [ite_eq_right (show BodyExpr.sameLeft .sub (.mk (.binary op l r) s) ≠ true from other)]
  | case3 e tail other =>
    rw [Check.chain.go.eq_def] at run
    split at run
    · exact False.elim (other _ _ _ _ rfl)
    have no : BodyExpr.sameLeft .sub e ≠ true := by
      cases e with
      | mk k s =>
        intro yes
        cases k <;> try contradiction
        exact False.elim (other _ _ _ _ rfl)
    rwa [ite_eq_right no]

private theorem differenceTree
    (run : (Check.typedChainAt (i+1) .sub x y (some .int) sp).run b = .ok (v,z)) :
    DifferenceRun i b (.mk (.binary .sub x y) sp) v z := by
  have tree := differencePrefix (i := i) (b := b) (v := v) (z := z)
    (.mk (.binary .sub x y) sp) [] (by
      rw [Check.chain.go.eq_def]
      exact differenceRun run)
  rw [ite_eq_left (by rfl)] at tree
  obtain ⟨_,_,t,done⟩ := tree
  unfold differenceTail at done
  simp only [List.forIn_nil,pure_bind] at done
  cases done
  exact t

/-- Every prefix is visited by the scanner, including those for which
the checker skips the expression wrapper. Only such an intermediate
requires a separate width read. The initial pair runs one checker step
below the later operands. -/
def DifferenceInputs (i : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (a : ScanCx) (c : Cx)
    (b : St) (d n : Nat) (e : SExpr) (v : V) (z : St) : Prop :=
  match e with
  | .mk (.binary .sub x y) s =>
    c.wantAtRec c.unit s = none ∧
    if BodyExpr.sameLeft .sub x then
      bvAt c x.sp = none ∧
      ∀ p m l r h q t, DifferenceRun i b x p m →
        (Check.pairRhsAt i p y).run m = .ok ((l,r),h) →
        (Check.binaryValuesAt i .sub l r s).run h = .ok (v,z) →
        scalar p.ty = some .int →
        (Check.exprAt i y (some (Check.siblingTy p.ty))).run m = .ok (q,t) →
        scalar q.ty = some .int →
        DifferenceInputs i Φ Γ a c b (d-1) (n-2) x p m ∧
        OperandInput (d-1) (n-3) Φ Γ a c y t
    else SubtractionInputs (i-1) (d-1) n Φ Γ a c b x y
  | _ => False
termination_by structural e

private theorem DifferenceRun.record (tree : DifferenceRun i b x v z)
    (on : b.record = true) : z.record = true := by
  have step := BodyHistory.Pass.step i
  induction tree with
  | first _ pair combine =>
    have one := ((step.pairAt _ _).run (b := true) pair).record
    exact ((step.binaryValuesAt _ _ _ _).run (b := true) combine).record.trans (one.trans on)
  | next _ pair combine ih =>
    have one := ((step.pairRhsAt _ _).run (b := true) pair).record
    exact ((step.binaryValuesAt _ _ _ _).run (b := true) combine).record.trans (one.trans ih)

private theorem differenceTerms (state : c.st = base.st)
    (on : b.record = true) (tree : DifferenceRun i b x v z) (int : scalar v.ty = some .int)
    (children : DifferenceInputs i Φ Γ (boundScope base key u) (endpointCx c key u)
      b d n x v z)
    (scan : domainWalk d (boundScope base key u) n x = .ok ()) :
    ∃ t, tr n Φ Γ (endpointCx c key u) x = .ok ⟨.int,t⟩ := by
  induction tree generalizing d n with
  | first atomic pair combine =>
    rw [DifferenceInputs.eq_1,ite_eq_right atomic] at children
    cases i with
    | zero => rw [Check.pairAt] at pair; contradiction
    | succ i =>
      have checked := BodyExpr.pairRun pair (subtractionInt combine int)
      obtain ⟨left,right,l,r⟩ := subtractionOperands on checked children.2
      exact subtractionValue state children.1 left right l r scan
  | @next x y s p m l r a v z prior pair combine ih =>
    have chain : BodyExpr.sameLeft .sub x = true := by cases prior <;> rfl
    rw [DifferenceInputs.eq_1,ite_eq_left chain] at children
    obtain ⟨plain,width,more⟩ := children
    obtain ⟨pt,q,t,_,rhs,ty⟩ := BodyExpr.scalarRhs pair (subtractionInt combine int)
    obtain ⟨left,right⟩ := more p m l r a q t prior pair combine pt rhs ty
    have ordinary := right.ordinary rhs (prior.record on) ty
    exact subtractionValue state plain width ordinary (fun paid _ => ih pt left paid) right.2 scan

/-- A typed subtraction chain checks its first pair at depth minus
six and the remaining right operands at depth minus five. Recover
the checks from this endpoint's writer before requesting children. -/
theorem EndpointWrite.subtractionChain
    (visit : EndpointWrite c key (.mk (.binary .sub x y) sp) u adjust)
    (state : c.st = base.st) (chain : BodyExpr.sameLeft .sub x = true)
    (children : ∀ i raw m, visit.depth = i+5 →
      BodyExpr.Trace (i+3) { visit.before with body := Check.freshBody (.const false) }
        (.mk (.binary .sub x y) sp) (some .int) raw m visit.value visit.after →
      DifferenceRun i { visit.before with body := Check.freshBody (.const false) }
        (.mk (.binary .sub x y) sp) raw m →
      DifferenceInputs i Φ Γ (boundScope base key u) (endpointCx c key u)
        { visit.before with body := Check.freshBody (.const false) }
        d (n-4) (.mk (.binary .sub x y) sp) raw m) :
    EndpointInput d n Φ Γ base c key := by
  apply visit.computed state (by intro i s h; cases h)
  intro check scan σ layout
  obtain ⟨k,raw,m,depth,trace,int,run⟩ := subtractionBody check
  cases Option.some.inj ((trace.intLayout (st := c.st)).symm.trans layout)
  rw [ite_eq_left chain] at run
  cases k with
  | zero => rw [Check.typedChainAt] at run; contradiction
  | succ i =>
    have tree := differenceTree run
    exact differenceTerms state (b := { visit.before with body := Check.freshBody (.const false) })
      visit.record tree int (children i raw m depth trace tree) scan

section
open BodyHistory BodyLayout
variable {g : Graph} {model : String}

/-- Keep the intrinsic integer check and the interval that connects it
to the saved endpoint scope. A recursive operand can have a different
expectation from its parent. -/
def EndpointInteger (a : ScanCx) (x : SExpr) : Prop :=
  ∃ i b w v z, (Check.exprBodyAt i x w).run b = .ok (v,z) ∧
    scalar v.ty = some .int ∧
    ∃ last, ValueRun i b x w last ∧ EndpointRegion a b last

theorem EndpointInteger.ofRun (region : EndpointRegion a b z)
    (run : (Check.exprAt i x w).run b = .ok (v,z))
    (int : scalar v.ty = some .int) : EndpointInteger a x := by
  obtain ⟨j,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have full : ValueRun j b x w z := ⟨_,.inl run⟩
  exact ⟨_,_,_,_,_,trace.body,trace.scalarEq.symm.trans int,_,full,region⟩

theorem EndpointInteger.ordinary (seen : EndpointInteger a x)
    (hc : Check.checkModel g model true = .ok a.st)
    (clean : site a x.sp = .ok ()) : bvAt a x.sp = none := by
  obtain ⟨_,_,_,raw,_,body,int,_,visit,region⟩ := seen
  have layout : Front.lay a.st Front.layDepth raw.ty = some .int :=
    (BodyExpr.scalarLayout int a.st).trans rfl
  rcases region.agreement visit hc clean body with read | ⟨_,read⟩
  · unfold typed at read
    simp only [bvAt,read,Bind.bind,Option.bind,layout]
  · unfold typed at read
    rw [bvAt,read]
    rfl

/-- The scan excludes conflicting recordings. Integer narrowing changes
neither the layout nor the branch of the literal translator. -/
theorem EndpointInteger.literal (seen : EndpointInteger (boundScope base key u) x)
    (hc : Check.checkModel g model true = .ok c.st) (state : c.st = base.st)
    (shape : Check.untypedLiteral x = true)
    (plain : (endpointCx c key u).wantAtRec u x.sp = none)
    (paid : domainWalk d (boundScope base key u) n x = .ok ()) :
    PlainEndpoint (endpointCx c key u) x := by
  cases d with
  | zero => contradiction
  | succ =>
    exact ⟨shape,plain,(endpointWidth state _).symm.trans
      (seen.ordinary (hc.trans (congrArg Except.ok state)) (Failure.valueSite paid).1)⟩

/-- Use the stored key to recover the checked expression. A folded
exclusive endpoint is an integer literal and has no such inverse. -/
theorem computedInput (hc : Check.checkModel g model true = .ok c.st)
    (state : c.st = base.st) (hit : c.st.boundExprs.get? key = some (x,u,adjust))
    (other : ∀ i s, x ≠ .mk (.int i) s)
    (child : EndpointInteger (boundScope base key u) x →
      domainWalk d (boundScope base key u) (n-4) x = .ok () →
      ∃ t, tr (n-4) Φ Γ (endpointCx c key u) x = .ok ⟨.int,t⟩) :
    EndpointInput d n Φ Γ base c key := by
  intro e j flag found paid _
  cases Option.some.inj (found.symm.trans hit)
  have stored : base.st.boundExprs.get? key = some (x,u,adjust) := by rw [← state]; exact hit
  obtain ⟨_,_,_,_,run⟩ := endpointRun (c := ⟨base,Thunk.mk fun _ => none⟩)
    (hc.trans (congrArg Except.ok state)) stored other
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run.checked
  obtain ⟨v,term⟩ := child (.ofRun run.region run.checked trace.scalarExpected) paid
  have seen : EndpointVisit d (n-4) base key := ⟨x,u,adjust,stored,paid⟩
  have room := seen.room
  rw [show n-3 = n-4+1 by omega]
  exact ⟨v,BodyExpr.intAt term⟩

private theorem integerSiblings {m : St} {p : V} (reg : EndpointRegion a b z)
    (first : (Check.exprAt i x none).run b = .ok (v,m))
    (last : (Check.exprAt i y w).run m = .ok (p,z))
    (hint : w = none ∨ w = some v.ty ∨ w = some (Check.siblingTy v.ty))
    (one : scalar v.ty = some .int) (two : scalar p.ty = some .int) :
    EndpointInteger a x ∧ EndpointInteger a y := by
  obtain ⟨_,mid,good⟩ := (Index.step i).exprAt _ _ Index.Good.none
    (Index.Extent.refl _) reg.valid first
  have dest : Index.Good (Index.extent m) w := by
    rcases hint with rfl | rfl | rfl
    · exact Index.Good.none
    · exact Index.Good.some (Index.Good.val good)
    · exact Index.Good.some (Index.Good.siblingTy (Index.Good.val good))
  obtain ⟨_,firstRun⟩ := ValueRun.full first
  obtain ⟨_,lastRun⟩ := ValueRun.full last
  obtain ⟨pre,owner⟩ := firstRun.progressOwner
  exact ⟨.ofRun (reg.before (Index.Extent.trail (lastRun.growth mid dest).1)) first one,
    .ofRun (reg.after pre owner mid) last two⟩

/-- Match the scalar derivation against the pair's actual exit.
Left-first inference stops at the inner write on the right. In this
case the scalar expected-value wrapper is an identity. -/
theorem integerPair {p q : V} (reg : EndpointRegion a b z)
    (run : (Check.pairAt (i+1) x y).run b = .ok ((p,q),z))
    (int : scalar p.ty = some .int) : EndpointInteger a x ∧ EndpointInteger a y := by
  have pair := BodyExpr.pairOrder run
  cases BodyExpr.pairRun run int with
  | left order lhs inner rhs lt rt =>
    obtain ⟨_,_,first,last⟩ := pair.leftRuns order
    rw [lhs] at first
    cases first
    obtain ⟨_,_,_,rfl,_⟩ := BodyExpr.traceExpr lhs
    rw [Check.pairRhsAt.eq_def] at last
    obtain ⟨_,_,seen,post⟩ := bindRun last
    cases inner.symm.trans seen
    rw [EndpointRegion.pairState post] at reg
    exact integerSiblings reg lhs rhs (.inr (.inr rfl)) lt rt
  | right order rhs lhs lt rt =>
    obtain ⟨_,last⟩ := pair.rightRun order rhs
    rw [lhs] at last
    cases last
    refine (integerSiblings reg rhs lhs ?_ rt lt).symm
    cases order with
    | context => exact .inr (.inl rfl)
    | literal _ _ hint => rw [hint]; split <;> simp

theorem EndpointInteger.operands
    (seen : EndpointInteger a (.mk (.binary op x y) sp))
    (kind : BodyExpr.Arithmetic op) (single : BodyExpr.sameLeft op x ≠ true) :
    EndpointInteger a x ∧ EndpointInteger a y := by
  obtain ⟨i,b,w,raw,m,body,int,_,visit,r⟩ := seen
  have reg := r.body visit body
  cases i with
  | zero => rw [Check.exprBodyAt.eq_1] at body; contradiction
  | succ i =>
    obtain ⟨_,_,pair | chain⟩ := BodyExpr.arithmeticRun kind body
    · obtain ⟨_,_,rfl,_⟩ := pair
      have form : BodyExpr.UsesPair op x w := .inl (.inr ⟨kind,single⟩)
      obtain ⟨_,_,_,both,finish⟩ := form.body body
      obtain ⟨rfl,_,left,out⟩ := BodyExpr.arithmeticValues kind finish
      exact integerPair reg both (left.trans (out.symm.trans int))
    · exact False.elim (single chain.1)

/-- Even an expected-site scan that initially looks like a width
shortcut checks the operand's site. Read both sites before choosing
the ordinary integer visits. -/
theorem EndpointInteger.widths (seen : EndpointInteger a (.mk (.binary op x y) sp))
    (hc : Check.checkModel g model true = .ok a.st)
    (kind : BodyExpr.Arithmetic op) (single : BodyExpr.sameLeft op x ≠ true)
    (scan : domainWalk d a n (.mk (.binary op x y) sp) = .ok ()) :
    bvAt a x.sp = none ∧ bvAt a y.sp = none := by
  cases d with
  | zero => contradiction
  | succ =>
    obtain ⟨lhs,rhs⟩ := arithmeticExpected kind scan
    obtain ⟨left,right⟩ := seen.operands kind single
    exact ⟨left.ordinary hc (BodyStmt.expectedSite lhs),
      right.ordinary hc (BodyStmt.expectedSite rhs)⟩

/-- Arithmetic checked by successive pairs. A left prefix flattened
by the checker has no visit at its own span and belongs to the
accumulator case instead. -/
inductive ArithmeticTree (plain : Span → Prop) : SExpr → Prop where
  | literal {x : SExpr} (shape : Check.untypedLiteral x = true)
      (read : plain x.sp) : ArithmeticTree plain x
  | pair {op : BinaryOp} {x y : SExpr} {s : Span}
      (kind : BodyExpr.Arithmetic op) (single : BodyExpr.sameLeft op x ≠ true)
      (read : plain s) (left : ArithmeticTree plain x) (right : ArithmeticTree plain y) :
      ArithmeticTree plain (.mk (.binary op x y) s)

theorem ArithmeticTree.value
    (tree : ArithmeticTree (fun s => (endpointCx c key u).wantAtRec u s = none) x)
    (hc : Check.checkModel g model true = .ok c.st) (state : c.st = base.st)
    (seen : EndpointInteger (boundScope base key u) x)
    (scan : domainWalk d (boundScope base key u) n x = .ok ()) :
    ∃ t, tr n Φ Γ (endpointCx c key u) x = .ok ⟨.int,t⟩ := by
  induction tree generalizing d n with
  | literal shape read =>
    have lit := seen.literal hc state shape read scan
    cases d with
    | zero => contradiction
    | succ =>
      have room := (Failure.valueSite scan).2
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt room))
      exact lit.value
  | pair kind single read _ _ left right =>
    obtain ⟨lx,ry⟩ := seen.widths (hc.trans (congrArg Except.ok state)) kind single scan
    rw [endpointWidth state _] at lx ry
    obtain ⟨room,first,last⟩ := endpointOperands state kind read lx ry scan
    obtain ⟨one,two⟩ := seen.operands kind single
    obtain ⟨p,lhs⟩ := left one first
    obtain ⟨q,rhs⟩ := right two last
    have value := integerArithmetic kind read lx ry
      ⟨p,BodyExpr.intAt lhs⟩ ⟨q,BodyExpr.intAt rhs⟩
    rwa [show n-3+3 = n by omega] at value

/-- No recursive translation, slot survival or width hypotheses are
needed for a stored pair tree. Coercion reads are separate from the
types protected by the endpoint interval. -/
theorem arithmeticInput (hc : Check.checkModel g model true = .ok c.st)
    (state : c.st = base.st)
    (hit : c.st.boundExprs.get? key = some (.mk (.binary op x y) sp,u,adjust))
    (tree : ArithmeticTree (fun s => (endpointCx c key u).wantAtRec u s = none)
      (.mk (.binary op x y) sp)) :
    EndpointInput d n Φ Γ base c key :=
  computedInput hc state hit (by intro _ _ h; cases h) (tree.value hc state)

end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
