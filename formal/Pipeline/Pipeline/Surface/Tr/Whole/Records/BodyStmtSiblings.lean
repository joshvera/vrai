import Pipeline.Surface.Tr.Whole.Records.BodyStmtChains

/-! F0019, #440. Recover both orders of pairAt without assuming a scalar
type. The sibling on the right goes through exprInnerAt directly. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned ScanCx)
open BodyLimits.Failure (visit expected charge valueSite)
open BodyLayout ValueOperands
open BodyExpr (NumericRead)
open BodyHistory (bindRun)
open Front (lay layDepth)

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

private theorem probe {test} (run : (Check.needsContext x).run b = .ok (test,z)) : z = b := by
  have one : (BodyExpr.seedIndex [x] [0]).run b =
      .ok (if test then none else some 0,z) := by
    unfold BodyExpr.seedIndex
    rw [List.findM?,StateT.run_bind]
    simp only [show [x][0]! = x from rfl,
      StateT.run_bind,run,BodyHistory.okBind]
    cases test <;> rfl
  exact (BodyExpr.seedIndexRun one).1

private theorem compatible (run : (Check.pairCheckedV v y s).run b = .ok ((p,h),z)) :
    Check.compatible y.ty (Check.siblingTy v.ty) = true ∧ z = b := by
  unfold Check.pairCheckedV at run
  obtain ⟨⟨⟩,_,ok,done⟩ := bindRun run
  unfold Check.expectTy at ok
  split at ok
  · cases ok
    split at done <;> cases done <;> exact ⟨by assumption,rfl⟩
  · obtain ⟨_,_,_,rest⟩ := bindRun ok
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

inductive Siblings (d : Nat) (b : St) (l r : SExpr) (z : St) : Prop where
  | left {v y : V} {u : St} (order : BodyExpr.LeftFirst b l r)
      (lhs : (Check.exprAt d l none).run b = .ok (v,u))
      (rhs : (Check.exprInnerAt (d-1) r (some (Check.siblingTy v.ty))).run u = .ok (y,z))
      (same : Check.compatible y.ty (Check.siblingTy v.ty) = true)
  | right {v y : V} {u : St} {w} (order : BodyExpr.RightFirst b l r y w)
      (rhs : (Check.exprAt d r none).run b = .ok (y,u))
      (lhs : (Check.exprAt d l w).run u = .ok (v,z))
      (same : ∀ st n, lay st n v.ty = lay st n y.ty)

private theorem hinted (order : BodyExpr.RightFirst b l r y (some y.ty))
    (rhs : (Check.exprAt d r none).run b = .ok (y,u))
    (lhs : (Check.exprAt d l (some y.ty)).run u = .ok (v,z)) : Siblings d b l r z := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr lhs
  exact .right order rhs lhs (fun _ _ => trace.expectedLayout)

theorem siblings (run : (Check.pairAt (d+1) l r).run b = .ok ((p,h),z)) :
    Siblings d b l r z := by
  rw [Check.pairAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,first,more⟩ := bindRun run
  cases probe first
  split at more
  · rename_i lit
    obtain ⟨_,_,rhs,more⟩ := bindRun more
    split at more
    · rename_i has
      obtain ⟨_,_,lhs,done⟩ := bindRun more
      cases done
      exact hinted (.literal first lit (by rw [ite_eq_left has])) rhs lhs
    · rename_i no
      obtain ⟨_,_,lhs,done⟩ := bindRun more
      obtain ⟨ok,rfl⟩ := compatible done
      exact .right (.literal first lit (by rw [ite_eq_right no])) rhs lhs
        (fun _ _ => ((BodyExpr.compatibleLayout ok).trans BodyExpr.siblingLayout).symm)
  · rename_i other
    obtain ⟨_,_,a,more⟩ := bindRun more
    cases probe a
    obtain ⟨_,_,again,more⟩ := bindRun more
    cases probe again
    rw [first] at again
    cases again
    split at more
    · rename_i ctx
      obtain ⟨_,_,rhs,more⟩ := bindRun more
      obtain ⟨_,_,lhs,done⟩ := bindRun more
      cases done
      exact hinted (.context a first other ctx) rhs lhs
    · rename_i no
      obtain ⟨_,_,lhs,more⟩ := bindRun more
      cases d with
      | zero => rw [Check.pairRhsAt] at more; contradiction
      | succ d =>
        rw [Check.pairRhsAt.eq_def] at more
        obtain ⟨_,_,rhs,done⟩ := bindRun more
        obtain ⟨ok,rfl⟩ := compatible done
        exact .left ⟨_,_,a,first,other,no⟩ lhs rhs ok

theorem innerRead (run : (Check.exprInnerAt d x w).run b = .ok (v,z))
    (active : b.record = true) (slot : TypeWrite.Survives c z x.sp) :
    c.tyAtRec c.unit x.sp = some v.ty := by
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ d =>
    obtain ⟨_,body⟩ := BodyExpr.innerRun run
    have record := (((BodyHistory.Pass.step (d+1)).exprInnerAt x w).run (b := true) run).record
    exact slot.2.trans (TypeWrite.inner body run _ (record.trans active) slot.1)

/-- Plain comparison translates the left operand without a target.
The fixed-width path supplies a target to both operands. -/
def OperandTerm (atType : Bool) (c : Cx) (Γ : TyEnv) (n : Nat) (x : SExpr) (σ : Ty) : Prop :=
  if atType then ∃ a, trAt n .empty Γ c σ x = .ok a
  else ∃ a, tr n .empty Γ c x = .ok ⟨σ,a⟩

inductive CheckChild (d : Nat) (b : St) (x : SExpr) (w : Option Check.Ty) (v : V) (z : St) : Prop where
  | full (run : (Check.exprAt d x w).run b = .ok (v,z))
  | inner (run : (Check.exprInnerAt d x w).run b = .ok (v,z))

def OperandChild (c : Cx) (Γ : TyEnv) (i n d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (v : V) (z : St) (atType : ScanCx → Bool) : Prop :=
  ∀ {q}, BodyExpr.Frame c.st b Γ c → CheckChild d b x w v z →
    ScanCx.toCx q = scanCx { c with met := none } → (input q (atType q) n x).run i = .ok () →
    TypeWrite.Survives c z x.sp ∧
    ∀ {σ}, lay c.st layDepth v.ty = some σ → OperandTerm (atType q) c Γ n x σ

theorem operandTerm {atType} (frame : BodyExpr.Frame c.st b Γ c) (check : CheckChild d b x w v z)
    (scanner : q.toCx = scanCx { c with met := none })
    (scan : (input q (atType q) n x).run i = .ok ())
    (child : OperandChild c Γ i n d b x w v z atType) :
    ∃ σ, lay c.st layDepth v.ty = some σ ∧ NumericRead c x.sp σ ∧ OperandTerm (atType q) c Γ n x σ := by
  obtain ⟨slot,terms⟩ := child frame check scanner scan
  have site : BodyLimits.site q x.sp = .ok () := by
    cases bit : atType q <;> rw [bit] at scan
    · cases i with
      | zero => contradiction
      | succ i => exact (valueSite (d := i) (n := n) scan).1
    · exact expectedSite (i := i) (n := n) scan
  rw [scanner] at site
  have read : ∃ t, c.tyAtRec c.unit x.sp = some t ∧ Check.compatible t v.ty = true := by
    cases check with
    | full run =>
      obtain ⟨t,look,ok,_⟩ := TypeWrite.agreement run frame.recording slot
      exact ⟨t,look,ok⟩
    | inner run => exact ⟨_,innerRead run frame.recording slot,TypeWrite.compatibleSelf _⟩
  obtain ⟨t,look,ok⟩ := read
  obtain ⟨σ,seen⟩ := BodyExpr.siteLayout (c := scanCx { c with met := none }) site look
  change lay c.st layDepth t = some σ at seen
  have layout := (BodyExpr.compatibleLayout ok).symm.trans seen
  refine ⟨σ,layout,?_,terms layout⟩
  unfold NumericRead
  rw [look]
  exact seen

def SiblingChildren (c : Cx) (Γ : TyEnv) (i n d : Nat) (b : St) (l r : SExpr) (z : St) : Prop :=
  (∀ {v y u}, BodyExpr.LeftFirst b l r →
    (Check.exprAt d l none).run b = .ok (v,u) →
    (Check.exprInnerAt (d-1) r (some (Check.siblingTy v.ty))).run u = .ok (y,z) →
    OperandChild c Γ i n d b l none v u (fun q => bits q l r) ∧
    OperandChild c Γ i n (d-1) u r (some (Check.siblingTy v.ty)) y z (fun _ => true)) ∧
  (∀ {v y u w}, BodyExpr.RightFirst b l r y w →
    (Check.exprAt d r none).run b = .ok (y,u) →
    (Check.exprAt d l w).run u = .ok (v,z) →
    OperandChild c Γ i n d b r none y u (fun _ => true) ∧
    OperandChild c Γ i n d u l w v z (fun q => bits q l r))

theorem siblingTerms (tree : Siblings d b l r z) (frame : BodyExpr.Frame c.st b Γ c)
    (scanner : q.toCx = scanCx { c with met := none })
    (left : (input q (bits q l r) n l).run i = .ok ()) (right : expected i q n r = .ok ())
    (children : SiblingChildren c Γ i n d b l r z) :
    ∃ σ, NumericRead c l.sp σ ∧ NumericRead c r.sp σ ∧
      OperandTerm (bits q l r) c Γ n l σ ∧ ∃ a, trAt n .empty Γ c σ r = .ok a := by
  cases tree with
  | left order lhs rhs same =>
    obtain ⟨a,h⟩ := children.1 order lhs rhs
    obtain ⟨σ,lt,rl,tl⟩ := operandTerm frame (.full lhs) scanner left a
    obtain ⟨τ,rt,rr,tr⟩ := operandTerm (atType := fun _ => true) (i := i) (n := n)
      (frame.transport (BodyExpr.exprPreserves lhs))
      (.inner rhs) scanner right h
    rw [BodyExpr.compatibleLayout same,BodyExpr.siblingLayout,lt] at rt
    cases rt
    exact ⟨_,rl,rr,tl,tr⟩
  | right order rhs lhs same =>
    obtain ⟨h,a⟩ := children.2 order rhs lhs
    obtain ⟨τ,rt,rr,tr⟩ := operandTerm (atType := fun _ => true) (i := i) (n := n)
      frame (.full rhs) scanner right h
    obtain ⟨σ,lt,rl,tl⟩ := operandTerm (frame.transport (BodyExpr.exprPreserves rhs))
      (.full lhs) scanner left a
    rw [same,rt] at lt
    cases lt
    exact ⟨_,rl,rr,tl,tr⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
