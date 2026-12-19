import Pipeline.Surface.Tr.Whole.Records.BodyStmtBinary

/-! F0019, #440. Follow the checker order for comparisons, bit
operations and arithmetic pairs. A right-first check can determine
the width of a literal on the left. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (Logical Arithmetic ScalarOp Paired NumericRead scalar)
open Front (lay layDepth)

variable {st b z : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {depth d n i : Nat}
  {v : V} {σ τ : Ty} {w : Option Check.Ty} {t : Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

open BodyExpr (CheckedPair PairPosition ScalarOutput)

def PairChildren (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (l r : SExpr) : Prop :=
  ∀ {side u x w}, PairPosition d b l r side u x w → NumberChild a Γ depth n d u x w

private theorem pairTerms (pair : CheckedPair d b l r t)
    (frame : BodyExpr.Frame c.st b Γ c) (scanner : q.toCx = scanCx { c with met := none })
    (left : expected depth q n l = .ok ()) (right : expected depth q n r = .ok ())
    (children : PairChildren depth c Γ n d b l r) :
    ∃ σ, lay c.st layDepth t = some σ ∧ NumericRead c l.sp σ ∧ NumericRead c r.sp σ ∧
      ∃ a b, trAt n .empty Γ c σ l = .ok a ∧ trAt n .empty Γ c σ r = .ok b := by
  cases pair with
  | left order lhs _ rhs lt rt =>
    obtain ⟨σ,layout,rl,a,first⟩ := number frame lhs scanner left lt (children (.lhs order))
    obtain ⟨τ,other,rr,b,last⟩ := number (frame.transport (BodyExpr.exprPreserves lhs)) rhs
      scanner right rt (children (.sibling order lhs))
    cases Option.some.inj (layout.symm.trans other)
    exact ⟨_,layout,rl,rr,a,b,first,last⟩
  | right order rhs lhs lt rt =>
    obtain ⟨σ,layout,rr,b,first⟩ := number frame rhs scanner right rt (children (.rhs order rhs))
    obtain ⟨τ,other,rl,a,last⟩ := number (frame.transport (BodyExpr.exprPreserves rhs)) lhs
      scanner left lt (children (.inferred order rhs))
    cases Option.some.inj (layout.symm.trans other)
    exact ⟨_,layout,rl,rr,a,b,last,first⟩

def Result (op : BinaryOp) (t out : Check.Ty) : Prop :=
  (∃ cmp, ScalarOp op cmp ∧ ScalarOutput cmp t out) ∨ (Arithmetic op ∧ scalar out = some t)

theorem pairRun (kind : Paired op l)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ i t, d = i+3 ∧ CheckedPair i b l r t ∧ Result op t v.ty := by
  rcases kind with ⟨cmp,kind⟩ | ⟨kind,one⟩
  · obtain ⟨i,t,depth,out,pair⟩ := BodyExpr.scalarRun kind run
    exact ⟨i,t,depth,pair,.inl ⟨cmp,kind,out⟩⟩
  · obtain ⟨t,ty,⟨_,i,depth,pair⟩ | ⟨bad,_⟩⟩ := BodyExpr.arithmeticRun kind run
    · exact ⟨i,t,depth,pair,.inr ⟨kind,ty⟩⟩
    · contradiction

theorem shape {u} (source : scalar u = some t) (layout : lay c.st layDepth t = some σ) :
    (t = .int ∧ σ = .int) ∨ ∃ sign width, σ = .bv sign width := by
  cases u <;> cases source <;> try contradiction
  all_goals first
    | exact .inl ⟨rfl,(Option.some.inj (show some Ty.int = some σ from layout)).symm⟩
    | exact .inr (BodyExpr.bitsLayout layout rfl)

set_option maxHeartbeats 1200000 in
theorem numericTerms {u out} {a b : Tm .empty Γ σ}
    (source : scalar u = some t) (result : Result op t out)
    (layout : lay c.st layDepth t = some σ) (target : lay c.st layDepth out = some τ)
    (rl : NumericRead c l.sp σ ∨ bvAt c l.sp = none) (rr : NumericRead c r.sp σ)
    (lhs : trAt n .empty Γ c σ l = .ok a) (rhs : trAt n .empty Γ c σ r = .ok b) :
    ∃ z, trBinary (n+1) .empty Γ c op l r = .ok ⟨τ,z⟩ := by
  have output : (∃ cmp, ScalarOp op cmp ∧ τ = (if cmp then .bool else σ) ∧
      (cmp = false → Check.isBv t = true)) ∨ (Arithmetic op ∧ τ = σ) := by
    rcases result with ⟨cmp,kind,result⟩ | ⟨kind,result⟩
    · left
      refine ⟨cmp,kind,?_⟩
      cases cmp with
      | true =>
        change out = .bool at result
        subst out
        exact ⟨(Option.some.inj (show some Ty.bool = some τ from target)).symm,nofun⟩
      | false =>
        change Check.isBv t = true ∧ out = t at result
        rw [result.2] at target
        exact ⟨Option.some.inj (target.symm.trans layout),fun _ => result.1⟩
    · right
      rw [BodyExpr.scalarLayout result] at target
      exact ⟨kind,Option.some.inj (target.symm.trans layout)⟩
  unfold NumericRead at rl rr
  rcases shape (c := c) source layout with ⟨rfl,rfl⟩ | ⟨sign,width,rfl⟩
  · have dispatch : (bvAt c l.sp <|> bvAt c r.sp) = none := by
      rcases rl with read | off
      · rw [bvAt,bvAt,read,rr]; rfl
      · rw [off,bvAt,rr]; rfl
    rcases output with ⟨cmp,kind,rfl,only⟩ | ⟨kind,rfl⟩
    · cases cmp with
      | false => exact False.elim (Bool.false_ne_true (only rfl))
      | true => cases kind <;> rw [trBinary] <;> simp only [dispatch,lhs,rhs] <;> exact ⟨_,rfl⟩
    · cases kind <;> rw [trBinary] <;> simp only [dispatch,lhs,rhs] <;> exact ⟨_,rfl⟩
  · have dispatch : (bvAt c l.sp <|> bvAt c r.sp) = some (sign,width) := by
      rcases rl with read | off
      · rw [bvAt,read]; rfl
      · rw [off,bvAt,rr]; rfl
    rcases output with ⟨cmp,kind,rfl,_⟩ | ⟨kind,rfl⟩ <;>
      cases kind <;> rw [trBinary] <;> simp only [dispatch,lhs,rhs] <;> exact ⟨_,rfl⟩

theorem rhsPair (kind : Paired op l) (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary op l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : PairChildren depth { c with met := mark } Γ (n - charge c s - 2) (d-6) b l r) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary op l r) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,_,q,scanner,_,ok⟩ := operandScan mark fresh frame seen
  have form : Both op := kind.elim (fun cmp => .inr (.inl cmp)) (fun ar => .inr (.inr ar.1))
  obtain ⟨room,left,right⟩ := operands (i := depth) form ok
  have cost : charge q s = charge c s := by rw [scanner]; rfl
  rw [cost] at room left right
  apply wrap (c := a) skip room
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨j,t,rfl,pair,result⟩ := pairRun kind body
    have source : ∃ u, scalar u = some t := by cases pair <;> exact ⟨_,by assumption⟩
    obtain ⟨u,ty⟩ := source
    obtain ⟨_,lay,rl,rr,_,_,lhs,rhs⟩ := pairTerms pair caller scanner left right children
    rw [← frame.finalState] at intrinsic
    exact numericTerms ty result lay intrinsic (.inl rl) rr lhs rhs

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
