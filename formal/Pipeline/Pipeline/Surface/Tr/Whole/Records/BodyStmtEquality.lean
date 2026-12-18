import Pipeline.Surface.Tr.Whole.Records.BodyStmtSiblings

/-! F0019, #440. Equality and inequality take the same layout on
both sides, with fixed-width dispatch selected from the recording. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (NumericRead)
open BodyHistory (bindRun)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {depth d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

def Equality (op : BinaryOp) := op = .eq ∨ op = .ne

theorem equalityRun (kind : Equality op)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ i p h, d = i+3 ∧ v.ty = .bool ∧ (Check.pairAt (i+1) l r).run b = .ok ((p,h),z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.binaryAt] at run; contradiction
  | succ d =>
    have direct : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z) := by
      rw [Check.binaryAt.eq_def] at run
      rcases kind with rfl | rfl <;> exact run
    cases d with
    | zero => rw [Check.defaultBinaryAt] at direct; contradiction
    | succ d =>
      have pair : (Check.pairAt d l r >>= fun pq =>
          Check.binaryValuesAt d op pq.1 pq.2 s).run b = .ok (v,z) := by
        rw [Check.defaultBinaryAt.eq_def] at direct
        rcases kind with rfl | rfl <;> exact direct
      obtain ⟨⟨p,h⟩,a,first,last⟩ := bindRun pair
      cases d with
      | zero => rw [Check.pairAt] at first; contradiction
      | succ i =>
        change (Check.binaryValuesAt (i+1) op p h s).run a = .ok (v,z) at last
        rw [Check.binaryValuesAt.eq_def] at last
        rcases kind with rfl | rfl <;> cases bit : Check.isBv p.ty <;>
          cases decimal : Check.isDecimal p.ty <;>
          simp only [bit,decimal,Bool.false_eq_true,↓reduceIte] at last <;>
          cases last <;> exact ⟨_,_,_,rfl,rfl,first⟩

def InferredLeft (op : BinaryOp) :=
  Equality op ∨ op = .sub ∨ op = .union ∨ op = .intersect ∨ op = .concat

theorem inferredScan (kind : InferredLeft op)
    (ok : visit (i+1) q n (.value (.mk (.binary op l r) s)) = .ok ()) :
    let m := n - charge q s - 2
    0 < m ∧ (input q (bits q l r) m l).run i = .ok () ∧ expected i q m r = .ok () := by
  have form : Form (.binary op l r) := by
    apply Form.binary
    rcases kind with (rfl|rfl)|rfl|rfl|rfl|rfl <;> decide
  have eq : plan q (valueBudget q n s) (.binary op l r) =
      .two (bits q l r) (n - charge q s - 2) l r := by
    rcases kind with (rfl|rfl)|rfl|rfl|rfl|rfl <;> rfl
  have right : expected i q (n - charge q s - 2) r = .ok () := by
    apply Edge.passes (child := .expected q (n - charge q s - 2) r) form _ ok
    rw [eq]
    exact .right
  refine ⟨expectedRoom right,?_,right⟩
  apply Edge.passes form _ ok
  rw [eq]
  exact .left

theorem dispatch (scanner : q.toCx = scanCx { c with met := none })
    (rl : NumericRead c l.sp σ) (rr : NumericRead c r.sp σ) :
    ((bvAt c l.sp <|> bvAt c r.sp) = none ∧ bits q l r = false) ∨
    ∃ sign width, σ = .bv sign width ∧
      (bvAt c l.sp <|> bvAt c r.sp) = some (sign,width) ∧ bits q l r = true := by
  have same : bits q l r = [l,r].any fun v =>
      (c.tyAtRec c.unit v.sp >>= lay c.st layDepth) matches some (.bv ..) := by
    unfold bits
    rw [scanner]
    rfl
  unfold NumericRead at rl rr
  rw [same,bvAt,bvAt,rl,rr]
  simp only [List.any_cons,rl,rr]
  cases σ <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem equalityTerms (kind : Equality op) (scanner : q.toCx = scanCx { c with met := none })
    (rl : NumericRead c l.sp σ) (rr : NumericRead c r.sp σ)
    (left : OperandTerm (bits q l r) c Γ n l σ) (right : ∃ a, trAt n .empty Γ c σ r = .ok a) :
    ∃ a, trBinary (n+1) .empty Γ c op l r = .ok ⟨.bool,a⟩ := by
  obtain ⟨y,rhs⟩ := right
  rcases dispatch scanner rl rr with ⟨plain,flag⟩ | ⟨sign,width,rfl,fixed,flag⟩
  · rw [flag] at left
    obtain ⟨x,lhs⟩ := left
    rcases kind with rfl | rfl <;> rw [trBinary] <;>
      simp only [plain,lhs,Bind.bind,Except.bind,rhs] <;> exact ⟨_,rfl⟩
  · rw [flag] at left
    obtain ⟨x,lhs⟩ := left
    rcases kind with rfl | rfl <;> rw [trBinary] <;>
      simp only [fixed,lhs,rhs] <;> exact ⟨_,rfl⟩

def EqualityChildren (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (l r : SExpr) : Prop :=
  ∀ {z p h}, (Check.pairAt (d+1) l r).run b = .ok ((p,h),z) →
    SiblingChildren (.inferred r) a Γ depth n d b l r z

theorem rhsEquality (kind : Equality op) (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary op l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : EqualityChildren depth { c with met := mark } Γ (n - charge c s - 2) (d-6) b l r) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary op l r) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,_,q,scanner,_,ok⟩ := operandScan mark fresh frame seen
  obtain ⟨room,left,right⟩ := inferredScan (i := depth) (.inl kind) ok
  have cost : charge q s = charge c s := by rw [scanner]; rfl
  rw [cost] at room left right
  apply wrap (c := a) skip room
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨j,p,h,rfl,ty,pair⟩ := equalityRun kind body
    rw [ty] at intrinsic
    cases intrinsic
    obtain ⟨_,_,rl,rr,lhs,rhs⟩ := siblingTerms (side := .inferred r) (siblings pair) caller scanner left right (children pair)
    exact equalityTerms kind scanner rl rr lhs rhs

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
