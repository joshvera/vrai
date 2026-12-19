import Pipeline.Surface.Tr.Whole.Records.BodyStmtPairs

/-! F0019, #440. A chain has one initial operand followed by checked
right siblings. The flattened left branches have no exprAt result. -/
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

variable {j : Nat} {u : St}

def Kind (op : BinaryOp) (t : Check.Ty) :=
  (Logical op ∧ t = .bool) ∨ (Arithmetic op ∧ scalar t = some t)

/-- An initial numeric operand is checked without an expectation.
Every subsequent operand has the accumulator type as its expectation. -/
inductive Operand (first : Bool) (d : Nat) (t : Check.Ty) (b : St) (x : SExpr) (z : St) : Prop where
  | logic {v : V} (ty : t = .bool)
      (run : (Check.exprAt d x (some .bool)).run b = .ok (v,z))
  | numeric {v : V} {w : Option Check.Ty} (want : w = if first then none else some t)
      (run : (Check.exprAt d x w).run b = .ok (v,z)) (ty : scalar v.ty = some t)

inductive Chain (op : BinaryOp) (d : Nat) (t : Check.Ty) (b : St) : Nat → SExpr → St → Prop where
  | first {x : SExpr} {z : St} (atomic : op = .implies ∨ BodyExpr.sameLeft op x ≠ true)
      (item : Operand true d t b x z) : Chain op d t b d x z
  | step {j : Nat} {l r : SExpr} {u z : St} {s : Span}
      (ordinary : op = .implies → j = d)
      (left : Chain op d t b j l u) (right : Operand false d t u r z) :
      Chain op d t b (d+4) (.mk (.binary op l r) s) z

theorem logicalChain (tree : BodyExpr.Spine op d j b x z) : Chain op d .bool b j x z := by
  induction tree with
  | @leaf b e v z atomic run =>
    refine .first ?_ (.logic rfl run)
    refine atomic.imp_right ?_
    intro other hit
    obtain ⟨k,s⟩ := e
    unfold BodyExpr.sameLeft at hit
    simp only [_root_.Surface.Expr.k] at hit
    split at hit
    · rename_i op' l r
      have eq : op' = op := by cases op' <;> cases op <;> first | rfl | contradiction
      cases eq
      exact other _ _ _ rfl
    · contradiction
  | branch ordinary _ run ih => exact .step ordinary ih (.logic rfl run)

theorem arithmeticChain (kind : Arithmetic op) (tree : BodyExpr.ArithSpine op d t j b x v z) : Chain op d t b j x z := by
  induction tree with
  | leaf atomic run ty => exact .first (.inr atomic) (.numeric rfl run ty)
  | branch _ run ty _ ih => exact .step (by cases kind <;> nofun) ih (.numeric rfl run ty)

def LeafChild (first : Bool) (a : Cx) (Γ : TyEnv) (i n d : Nat) (b : St) (x : SExpr) (t : Check.Ty) : Prop :=
  ∀ {v z w q}, BodyExpr.Frame a.st b Γ a → (Check.exprAt d x w).run b = .ok (v,z) →
    (w = if first && t != .bool then none else some t) → ScanCx.toCx q = scanCx { a with met := none } →
    expected i q n x = .ok () →
    (t ≠ .bool → TypeWrite.Survives a z x.sp) ∧
    ∀ {σ}, lay a.st layDepth v.ty = some σ → ∃ u, trAt n .empty Γ a σ x = .ok u

/-- Each recursive edge is a skipped left branch. Its type and
conversion readings need separate history evidence. -/
def Children (a : Cx) (Γ : TyEnv) (d : Nat) (op : BinaryOp) (t : Check.Ty) (b : St) :
    Nat → Nat → SExpr → St → Prop
  | 0, _, _, _ => True
  | i+1, n, x, z =>
    ∀ {l r s j u}, x = .mk (.binary op l r) s → Chain op d t b j l u →
      (op = .implies → j = d) → Operand false d t u r z →
      LeafChild false a Γ i (n-2) d u r t ∧
      (j = d → LeafChild true a Γ i (n-2) d b l t) ∧
      (j ≠ d → a.wantAtRec a.unit l.sp = none ∧ (t ≠ .bool → bvAt a l.sp = none) ∧
        Children a Γ d op t b i (n-3) l u)

theorem leafTerm {initial} (item : Operand initial d t b x z) (frame : BodyExpr.Frame c.st b Γ c)
    (scanner : q.toCx = scanCx { c with met := none }) (ok : expected i q n x = .ok ())
    (layout : lay c.st layDepth t = some σ) (child : LeafChild initial c Γ i n d b x t) :
    BodyExpr.Frame c.st z Γ c ∧ (t ≠ .bool → NumericRead c x.sp σ) ∧
      ∃ a, trAt n .empty Γ c σ x = .ok a := by
  cases item with
  | logic ty run =>
    subst t
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
    exact ⟨frame.transport (BodyExpr.exprPreserves run),fun h => (h rfl).elim,
      (child frame run (by simp) scanner ok).2 (trace.expectedLayout.trans layout)⟩
  | numeric want run ty =>
    have ne : t ≠ .bool := by
      rintro rfl
      generalize _root_.Surface.Check.V.ty _ = t at ty
      cases t <;> cases ty
    obtain ⟨slot,terms⟩ := child frame run (by simpa [ne] using want) scanner ok
    have actual := (BodyExpr.scalarLayout ty c.st).trans layout
    exact ⟨frame.transport (BodyExpr.exprPreserves run),fun _ => rhsNumericRead run frame (slot ne) actual,
      terms actual⟩

theorem logicTerms {a b : Tm .empty Γ .bool} (kind : Logical op)
    (left : trAt n .empty Γ c .bool l = .ok a) (right : trAt n .empty Γ c .bool r = .ok b) :
    ∃ t, trBinary (n+1) .empty Γ c op l r = .ok ⟨.bool,t⟩ := by
  rcases kind with rfl | rfl | rfl <;> rw [trBinary] <;>
    cases (bvAt c l.sp <|> bvAt c r.sp) with
    | none => simp only [left,right] <;> exact ⟨_,rfl⟩
    | some bits => cases bits; simp only [left,right] <;> exact ⟨_,rfl⟩

private theorem nested {j} (tree : Chain op d t b j x z) (branch : j ≠ d)
    (plain : c.wantAtRec c.unit x.sp = none) (scanner : q.toCx = scanCx { c with met := none })
    (ok : expected i q n x = .ok ()) :
    visit i q (n-1) (.value x) = .ok () ∧ charge q x.sp = 0 := by
  cases tree with
  | first => contradiction
  | @step j l r u z s _ left right =>
    refine ⟨?_,by rw [scanner]; change charge c _ = _; simp [charge,plain]⟩
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl _) (expectedRoom ok))
    | succ n =>
      rw [BodyLimits.Failure.expectedSucc] at ok
      have slow : BodyLimits.Failure.immediate q (.mk (.binary op l r) s) = false := by
        unfold BodyLimits.Failure.immediate
        split <;> first | rfl | contradiction
      rw [slow] at ok
      exact ok

private theorem chainTerm (kind : Kind op t) (tree : Chain op d t b j x z)
    (branch : j ≠ d) (frame : BodyExpr.Frame c.st b Γ c)
    (scanner : q.toCx = scanCx { c with met := none })
    (ok : visit i q n (.value x) = .ok ()) (layout : lay c.st layDepth t = some σ)
    (skip : c.wantAtRec c.unit x.sp = none ∨ c.met = some (c.unit,x.sp.lo,x.sp.hi))
    (children : Children c Γ d op t b i (n - charge q x.sp) x z) :
    BodyExpr.Frame c.st z Γ c ∧ ∃ a, tr (n - charge q x.sp) .empty Γ c x = .ok ⟨σ,a⟩ := by
  induction tree generalizing i n with
  | first => contradiction
  | @step j l r u z s ordinary left right ih =>
    cases i with
    | zero => contradiction
    | succ i =>
      have both : Both op := kind.elim (fun h => .inl h.1) (fun h => .inr (.inr h.1))
      obtain ⟨room,lScan,rScan⟩ := operands both ok
      rw [Children] at children
      obtain ⟨last,first,earlier⟩ := children rfl left ordinary right
      let m := n - charge q s - 2
      have prior : BodyExpr.Frame c.st u Γ c ∧
          (t ≠ .bool → NumericRead c l.sp σ ∨ bvAt c l.sp = none) ∧
          ∃ a, trAt m .empty Γ c σ l = .ok a := by
        by_cases actual : j = d
        · have support : LeafChild true c Γ i m d b l t := first actual
          subst j
          cases left with
          | first _ item =>
            obtain ⟨mid,read,term⟩ := leafTerm item frame scanner lScan layout support
            exact ⟨mid,fun h => .inl (read h),term⟩
        obtain ⟨plain,noBits,more⟩ := earlier actual
        obtain ⟨scan,free⟩ := nested left actual plain scanner lScan
        have cont : Children c Γ d op t b i (m-1-charge q l.sp) l u := by
          rw [free,Nat.sub_zero]
          exact more
        obtain ⟨mid,a,term⟩ := ih actual scan (.inl plain) cont
        rw [free,Nat.sub_zero] at term
        refine ⟨mid,fun ne => .inr (noBits ne),?_⟩
        rw [show m = (n-charge q s-2-1)+1 by unfold m; omega]
        cases left with
        | first => contradiction
        | step =>
          cases σ <;> simp [trAt.eq_def,term,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]
      obtain ⟨mid,rl,a,lhs⟩ := prior
      obtain ⟨final,rr,h,rhs⟩ := leafTerm right mid scanner rScan layout last
      refine ⟨final,wrap skip room ?_⟩
      rcases kind with ⟨logical,rfl⟩ | ⟨arith,ty⟩
      · cases layout
        exact logicTerms logical lhs rhs
      · have ne : t ≠ .bool := by rintro rfl; cases ty
        exact numericTerms ty (.inr ⟨arith,ty⟩) layout layout (rl ne) (rr ne) lhs rhs

def ChainChildren (depth : Nat) (a : Cx) (Γ : TyEnv) (n d : Nat) (b : St) (op : BinaryOp) (l r : SExpr)
    (s : Span) (σ : Ty) : Prop :=
  ∀ {t z}, Kind op t → lay a.st layDepth t = some σ →
    Chain op d t b (d+4) (.mk (.binary op l r) s) z →
    Children a Γ d op t b (depth+1) n (.mk (.binary op l r) s) z

theorem rhsChain (other : ¬ Paired op l) (kind : Logical op ∨ Arithmetic op) (fresh : c.met = none)
    (skip : c.wantAtRec c.unit s = none ∨ mark = some (c.unit,s.lo,s.hi))
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z))
    (frame : BodyExpr.Frame st b Γ c)
    (seen : Scanned (depth+1) (scanCx c) n (.value (.mk (.binary op l r) s)))
    (layout : lay st layDepth v.ty = some σ)
    (children : ChainChildren depth { c with met := mark } Γ (n - charge c s) (d-4) b op l r s σ) :
    ∃ t, tr (n - charge c s) .empty Γ { c with met := mark }
      (.mk (.binary op l r) s) = .ok ⟨σ,t⟩ := by
  let a := { c with met := mark }
  obtain ⟨caller,_,q,scanner,_,ok⟩ := operandScan mark fresh frame seen
  have cost : charge q s = charge c s := by rw [scanner]; rfl
  obtain ⟨i,raw,mid,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  have intrinsic := trace.intrinsicLayout.trans layout
  rw [← frame.finalState] at intrinsic
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    have data : ∃ j t, i = j+1 ∧ Kind op t ∧ lay a.st layDepth t = some σ ∧
        Chain op j t b (j+4) (.mk (.binary op l r) s) mid := by
      rcases kind with logic|arith
      · obtain ⟨j,depth,ty,tree⟩ := BodyExpr.logicRun logic body
        rw [ty] at intrinsic
        exact ⟨j,_,depth,.inl ⟨logic,rfl⟩,intrinsic,logicalChain tree⟩
      · obtain ⟨t,ty,⟨single,_⟩ | ⟨_,j,depth,tree⟩⟩ := BodyExpr.arithmeticRun arith body
        · exact (other (.inr ⟨arith,single⟩)).elim
        have fixed : scalar t = some t := by
          generalize raw.ty = u at ty
          cases u <;> cases ty <;> rfl
        rw [BodyExpr.scalarLayout ty] at intrinsic
        exact ⟨j,t,depth,.inr ⟨arith,fixed⟩,intrinsic,arithmeticChain arith tree⟩
    obtain ⟨j,t,rfl,mode,lay,tree⟩ := data
    have term := chainTerm (c := a) (i := (depth+1)) mode tree (by omega) caller scanner ok lay skip
      (by change Children a Γ j op t b (depth+1) (n - charge q s) _ mid
          rw [cost]
          exact children mode lay tree)
    simpa only [_root_.Surface.Expr.sp,cost] using term.2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
