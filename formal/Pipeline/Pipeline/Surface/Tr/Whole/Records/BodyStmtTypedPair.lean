import Pipeline.Surface.Tr.Whole.Records.BodyStmtTyped

/-! F0019, #440. The checker either pushes a collection expectation to both operands
or infers their shared layout through pairAt. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (NumericRead)
open BodyLayout.Operand.Chain (Typed)
open BodyHistory (bindRun)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {depth d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

def keeps (w : Option Check.Ty) := (w.map Check.isSetOrSeq).getD false

def initial (d : Nat) (op : BinaryOp) (w : Option Check.Ty) (l r : SExpr) : Check.M (V × V) := do
  if keeps w then
    let p ← Check.exprAt d l (w.map (Check.operandTy op))
    let h ← Check.exprAt d r (some (Check.operandTy op p.ty))
    pure (p,h)
  else Check.pairAt d l r

theorem operandLayout (kind : Typed op) (st : St) (t : Check.Ty) :
    lay st layDepth (Check.operandTy op t) = lay st layDepth t := by
  cases kind <;> simp only [Check.operandTy] <;> try rfl
  all_goals
    cases t <;> try rfl
    all_goals rename_i item; cases item <;> rfl

def InitialChildren (c : Cx) (Γ : TyEnv) (i n d : Nat) (op : BinaryOp) (w : Option Check.Ty)
    (b : St) (l r : SExpr) (p h : V) (z : St) : Prop :=
  (keeps w = false → SiblingChildren (.inferred r) c Γ i n (d-1) b l r z) ∧
  (keeps w = true → ∀ {u},
    (Check.exprAt d l (w.map (Check.operandTy op))).run b = .ok (p,u) →
    (Check.exprAt d r (some (Check.operandTy op p.ty))).run u = .ok (h,z) →
    OperandChild c Γ i n d b l (w.map (Check.operandTy op)) p u (.inferred r) ∧
    OperandChild c Γ i n d u r (some (Check.operandTy op p.ty)) h z .right)

theorem initialTerms (kind : Typed op) (run : (initial d op w l r).run b = .ok ((p,h),z))
    (frame : BodyExpr.Frame c.st b Γ c) (scanner : q.toCx = scanCx { c with met := none })
    (left : (input q (bits q l r) n l).run i = .ok ()) (right : expected i q n r = .ok ())
    (layout : lay c.st layDepth p.ty = some σ)
    (children : InitialChildren c Γ i n d op w b l r p h z) :
    NumericRead c l.sp σ ∧ NumericRead c r.sp σ ∧ OperandTerm (bits q l r) c Γ n l σ ∧
      ∃ a, trAt n .empty Γ c σ r = .ok a := by
  unfold initial at run
  cases keep : keeps w with
  | false =>
    rw [ite_eq_right (by simp [keep])] at run
    cases d with
    | zero => rw [Check.pairAt] at run; contradiction
    | succ d =>
      obtain ⟨τ,ty,terms⟩ := siblingTerms (side := .inferred r) (siblings run)
        frame scanner left right (children.1 keep)
      cases ty.symm.trans layout
      exact terms
  | true =>
    rw [ite_eq_left keep] at run
    obtain ⟨_,_,lhs,more⟩ := bindRun run
    obtain ⟨_,_,rhs,done⟩ := bindRun more
    cases done
    obtain ⟨a,h⟩ := children.2 keep lhs rhs
    obtain ⟨_,lt,rl,tl⟩ := operandTerm (side := .inferred r) frame (.full lhs) scanner left a
    obtain ⟨_,rt,rr,tr⟩ := operandTerm (side := .right) (i := i) (n := n)
      (frame.transport (BodyExpr.exprPreserves lhs)) (.full rhs) scanner right h
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr rhs
    rw [trace.expectedLayout,operandLayout kind] at rt
    cases lt.symm.trans layout
    cases rt.symm.trans lt
    exact ⟨rl,rr,tl,tr⟩

theorem firstRun (kind : Typed op)
    (run : (Check.defaultBinaryAt (d+1) op l r w s).run b = .ok (v,z)) :
    ∃ p h a, (initial d op w l r).run b = .ok ((p,h),a) ∧
      (Check.binaryValuesAt d op p h s).run a = .ok (v,z) := by
  rw [Check.defaultBinaryAt.eq_def] at run
  have step : (initial d op w l r >>= fun pq =>
      Check.binaryValuesAt d op pq.1 pq.2 s).run b = .ok (v,z) := by
    cases kind <;> cases k : (w.map Check.isSetOrSeq).getD false <;>
      simp only [initial,keeps,k,Bool.true_and,Bool.false_eq_true,↓reduceIte,
        bind_assoc,pure_bind] at run ⊢ <;> exact run
  obtain ⟨⟨p,h⟩,a,pair,last⟩ := bindRun step
  exact ⟨_,_,_,pair,last⟩

theorem typedRun (kind : Typed op)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ j, d = j+2 ∧
      (if BodyExpr.sameLeft op l then Check.typedChainAt (j+1) op l r w s
       else Check.defaultBinaryAt (j+1) op l r w s).run b = .ok (v,z) := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.binaryAt] at body; contradiction
  | succ d =>
    rw [Check.binaryAt.eq_def] at body
    have run : (if BodyExpr.sameLeft op l then Check.typedChainAt d op l r w s
        else Check.defaultBinaryAt d op l r w s).run b = .ok (v,z) := by
      cases kind <;> exact body
    cases d with
    | zero =>
      split at run
      · rw [Check.typedChainAt] at run; contradiction
      · rw [Check.defaultBinaryAt] at run; contradiction
    | succ d => exact ⟨_,rfl,run⟩

def DirectChildren (c : Cx) (Γ : TyEnv) (i n d : Nat) (op : BinaryOp) (w : Option Check.Ty)
    (b : St) (l r : SExpr) : Prop :=
  ∀ {p h z}, (initial d op w l r).run b = .ok ((p,h),z) →
    InitialChildren c Γ i n d op w b l r p h z

theorem directTerms (kind : Typed op)
    (run : (Check.defaultBinaryAt (d+1) op l r w s).run b = .ok (v,z))
    (frame : BodyExpr.Frame c.st b Γ c) (scanner : q.toCx = scanCx { c with met := none })
    (left : (input q (bits q l r) n l).run i = .ok ()) (right : expected i q n r = .ok ())
    (layout : lay c.st layDepth v.ty = some σ)
    (children : DirectChildren c Γ i n d op w b l r) :
    ∃ a, trBinary (n+1) .empty Γ c op l r = .ok ⟨σ,a⟩ := by
  obtain ⟨p,h,a,pair,next⟩ := firstRun kind run
  cases d with
  | zero => rw [Check.binaryValuesAt] at next; contradiction
  | succ d =>
    obtain ⟨ty,allowed⟩ := (typedResult kind next).2 layout
    obtain ⟨rl,rr,lhs,rhs⟩ := initialTerms kind pair frame scanner left right ty (children pair)
    exact typedTerms allowed scanner (.inl rl) rr lhs rhs

theorem rhsDirect (kind : Typed op) (single : BodyExpr.sameLeft op l ≠ true)
    (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary op l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : DirectChildren { c with met := mark } Γ depth (n - charge c s - 2) (d-5) op w b l r) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary op l r) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,_,q,scanner,_,ok⟩ := operandScan mark fresh frame seen
  obtain ⟨room,left,right⟩ := inferredScan (i := depth) (inferred kind) ok
  have cost : charge q s = charge c s := by rw [scanner]; rfl
  rw [cost] at room left right
  apply wrap (c := a) skip room
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨j,rfl,eq⟩ := typedRun kind body
    rw [ite_eq_right single] at eq
    rw [← frame.finalState] at intrinsic
    exact directTerms kind eq caller scanner left right intrinsic children

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
