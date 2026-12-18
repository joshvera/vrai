import Pipeline.Surface.Tr.Whole.Records.BodyEndpointArithmetic

/-! F0019, #440. An arithmetic fold checks its operands, not the
intermediate expressions. Recover an integer visit for each actual
operand, keeping the state after the last operand for the next step. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory Operand
open _root_.Surface.Check (St V)
open BodyLimits (ScanCx)
open StatementSlot (Position)
open BodyExpr (scalar ArithSpine)
open BodyHistory.Index (extent)

variable {c : ScanCx} {cut b a z : St} {l r x y e : Expr} {s t : Span} {d i : Nat}
  {v p q : V} {w : Option Check.Ty} {op : BinaryOp}

namespace EndpointRegion

/-- Move the end of the interval back over a fully checked right
operand. Its type may come from an earlier accumulator. -/
theorem integerLast (reg : EndpointRegion c cut b z) (pre : Pass.Progress true b a)
    (owner : PathVisit.owner a = PathVisit.owner b) (mid : Index.State (extent a) a)
    (run : (Check.exprAt d r w).run a = .ok (v,z)) (dest : Index.Good (extent a) w)
    (ty : scalar v.ty = some .int) :
    IntegerVisit c cut r ∧ EndpointRegion c cut b a := by
  obtain ⟨_,last⟩ := ValueRun.full run
  exact ⟨(reg.after pre owner mid).integer run dest ty,
    reg.before (Index.Extent.trail (last.growth mid dest).1) last.progressOwner.1.during⟩

theorem arithmeticOperand (reg : EndpointRegion c cut b z)
    (tree : ArithSpine op d .int i b e v z)
    (shape : e = .mk (.binary op l r) s) (pos : Position True op l r x) :
    IntegerVisit c cut x := by
  induction tree generalizing l r s with
  | leaf stop =>
    cases shape
    exact False.elim (stop (by cases op <;> rfl))
  | @branch j b a z left right p y v sp prev run ty _ ih =>
    cases shape
    have first := intervalSpine (arithmeticVisits prev)
    have owner := PathVisit.inactiveOwner (b := b) (z := a) fun {_} off h =>
      first.safe (Or.inr (fun on => (off on).elim)) h
    obtain ⟨hit,earlier⟩ := reg.integerLast first.progress owner (first.indices reg.valid)
      run (wantScalar _ ty) ty
    cases pos with
    | last => exact hit
    | first atomic =>
      cases prev with
      | leaf _ check scalar => exact earlier.integer check Index.Good.none scalar
      | branch => exact False.elim (atomic trivial _ _ _ rfl)
    | prior _ inside => exact ih earlier rfl inside

/-- Scalar sibling inference inserts no write between the inner
check and the pair join. Its reconstructed full visit ends at z. -/
private theorem siblingExit (run : (Check.pairRhsAt d v r).run a = .ok ((p,q),z))
    (ty : scalar p.ty = some .int) :
    scalar v.ty = some .int ∧ ∃ y,
      (Check.exprAt d r (some (Check.siblingTy v.ty))).run a = .ok (y,z) ∧
      scalar y.ty = some .int := by
  obtain ⟨prev,y,u,inner,full,result⟩ := BodyExpr.scalarRhs run ty
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ d =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨_,_,check,post⟩ := bindRun run
    rw [show d+1-1 = d from rfl] at inner
    rw [inner] at check
    cases check
    cases pairState post
    exact ⟨prev,y,full,result⟩

private theorem scalarInt {ty : Check.Ty} (h : scalar ty = some .int) :
    Check.isInt ty = true := by
  cases ty <;> first | rfl | cases h

/-- Subtraction's typed fold pairs the previous result with the new
right operand. Work backwards through that join to recover both integer
types, including the expectation from the prior accumulator. -/
theorem subtractionStep (reg : EndpointRegion c cut b z) (good : Index.Good (extent b) w)
    (run : (Check.typedChainAt (d+1) .sub (.mk (.binary .sub l r) t) y w s).run b = .ok (v,z))
    (integer : Check.isInt v.ty = true) :
    IntegerVisit c cut y ∧ ∃ a acc,
      (Check.typedChainAt (d+1) .sub l r w t).run b = .ok (acc,a) ∧
      Check.isInt acc.ty = true ∧ EndpointRegion c cut b a := by
  obtain ⟨a,acc,u,⟨p,q⟩,lhs,rhs,post⟩ := Chain.peel run
  obtain ⟨rfl,ty⟩ := IntegerOp.sub.values post integer
  obtain ⟨_,mid,base⟩ := (Index.step (d+1)).typedChainAt _ _ _ _ _ good
    (Index.Extent.refl _) reg.valid lhs
  have pre := ((Pass.step (d+1)).typedChainAt _ _ _ _ _).progress (b := true) lhs
  have owner := PathVisit.inactiveOwner (b := b) (z := a) fun {_} off h =>
    ((Slots.step (d+1)).typedChainAt _ _ _ _ _ (Or.inr (fun on => (off on).elim))
      (Or.inr (fun on => (off on).elim)) h lhs).1
  unfold Chain.operand at rhs
  split at rhs
  · obtain ⟨_,_,check,done⟩ := bindRun rhs
    cases done
    have dest := Index.Good.some (Index.Good.operand (op := BinaryOp.sub) (Index.Good.val base))
    obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr check
    have next := trace.scalarExpected
    have right : scalar q.ty = some .int := by
      rw [next]
      cases eq : acc.ty <;> rw [eq] at ty <;> first | rfl | cases ty
    obtain ⟨hit,prior⟩ := reg.integerLast pre owner mid check dest right
    exact ⟨hit,_,_,lhs,scalarInt ty,prior⟩
  obtain ⟨prev,_,check,right⟩ := siblingExit rhs ty
  have dest := Index.Good.some (Index.Good.siblingTy (Index.Good.val base))
  obtain ⟨hit,prior⟩ := reg.integerLast pre owner mid check dest right
  exact ⟨hit,_,_,lhs,scalarInt prev,prior⟩

theorem subtractionOperand (reg : EndpointRegion c cut b z) (good : Index.Good (extent b) w)
    (run : (Check.typedChainAt (d+1) .sub l r w s).run b = .ok (v,z))
    (integer : Check.isInt v.ty = true) (pos : Position True .sub l r x) :
    IntegerVisit c cut x := by
  induction pos generalizing s v z with
  | first atomic =>
    rw [Chain.first .sub (atomic trivial)] at run
    exact (reg.integerDefault .sub run integer).1
  | @last l r =>
    by_cases same : ∃ x y t, l = .mk (.binary .sub x y) t
    · obtain ⟨_,_,_,rfl⟩ := same
      exact (reg.subtractionStep good run integer).1
    rw [Chain.first .sub (fun x y t eq => same ⟨x,y,t,eq⟩)] at run
    exact (reg.integerDefault .sub run integer).2
  | prior _ _ ih =>
    obtain ⟨_,_,_,pre,ty,part⟩ := reg.subtractionStep good run integer
    exact ih part pre ty

end EndpointRegion

/-- Only real operand visits get an IntegerVisit. A same-operator
prefix is checked as an accumulator, even in a long subtraction. -/
theorem IntegerVisit.atPosition (h : IntegerVisit c cut (.mk (.binary op l r) s))
    (kind : IntegerOp op) (pos : Position True op l r x) :
    IntegerVisit c cut x := by
  cases same : BodyExpr.sameLeft op l with
  | false =>
    obtain ⟨lhs,rhs⟩ := h.direct kind same
    cases pos with
    | first => exact lhs
    | last => exact rhs
    | prior => cases op <;> contradiction
  | true =>
    obtain ⟨_,_,_,v,_,_,run,good,reg,body,integer⟩ := h
    have slice := reg.body run body
    cases kind with
    | sub =>
      obtain ⟨_,chain⟩ := Chain.checked .sub body
      exact slice.subtractionOperand good chain integer pos
    | arithmetic arith =>
      obtain ⟨ty,shape,check⟩ := BodyExpr.arithmeticRun arith body
      have numeric : scalar v.ty = some .int := by
        cases eq : v.ty <;> rw [eq] at integer <;> first | rfl | contradiction
      cases Option.some.inj (shape.symm.trans numeric)
      rcases check with ⟨no,_⟩ | ⟨_,_,_,tree⟩
      · exact False.elim (no same)
      exact slice.arithmeticOperand tree rfl pos

/-- The only unvisited nodes of a flattened binary tree are its
proper, left-nested prefixes with the same operator. -/
inductive Accumulator (op : BinaryOp) : Expr → Span → Prop where
  | here {l r : Expr} {s : Span} : Accumulator op (.mk (.binary op l r) s) s
  | earlier {l r : Expr} {s t : Span} (prev : Accumulator op l t) :
      Accumulator op (.mk (.binary op l r) s) t

open BodyLimits.Failure (visit)
variable {g : Graph} {m : String} {n : Nat}

/-- Follow the scanner one binary node at a time, using the established
operand theorem only at actual visits. The recursive input to each
prefix is its own budget, including subtraction's left-value shortcut. -/
theorem IntegerOp.fold (kind : IntegerOp op)
    (hc : Check.checkModel g m true = .ok c.st)
    (operands : ∀ x, Position True op l r x → IntegerVisit c cut x)
    (top : Root c s) (prior : ∀ t, Accumulator op l t → Root c t)
    (ok : visit d c n (.value (.mk (.binary op l r) s)) = .ok ())
    (child : ∀ x j k, Position True op l r x → j < d → IntegerVisit c cut x →
      visit j c k (.value x) = .ok () → IntegerTerm c k x) :
    IntegerTerm c n (.mk (.binary op l r) s) := by
  induction d generalizing l r s n with
  | zero => contradiction
  | succ d ih =>
    have last := operands r .last
    have right := fun k => child r d k .last (Nat.lt_succ_self _) last
    by_cases same : ∃ a b t, l = .mk (.binary op a b) t
    · obtain ⟨a,b,t,rfl⟩ := same
      have root := prior t .here
      have left : Numeric c (.mk (.binary op a b) t) := by
        intro clean
        exact (root clean).imp_right And.left
      refine kind.term top left last hc ok ?_ right
      intro k seen
      refine ih (fun y p => operands y (.prior trivial p)) root
        (fun u earlier => prior u (.earlier earlier)) seen ?_
      intro y j f pos lt
      exact child y j f (.prior trivial pos) (Nat.lt_succ_of_lt lt)
    have first : Position True op l r l := .first (fun _ a b t eq => same ⟨a,b,t,eq⟩)
    have left := operands l first
    exact kind.term top (fun clean => .inl (left.recorded hc clean)) last hc ok
      (fun k => child l d k first (Nat.lt_succ_self _) left) right

theorem IntegerVisit.chain (h : IntegerVisit c cut (.mk (.binary op l r) s))
    (kind : IntegerOp op) (hc : Check.checkModel g m true = .ok c.st)
    (prior : ∀ t, Accumulator op l t → IntegerOp.Root c t)
    (ok : visit d c n (.value (.mk (.binary op l r) s)) = .ok ())
    (child : ∀ x j k, Position True op l r x → j < d → IntegerVisit c cut x →
      visit j c k (.value x) = .ok () → IntegerTerm c k x) :
    IntegerTerm c n (.mk (.binary op l r) s) :=
  kind.fold hc (fun _ => h.atPosition kind) (fun clean => .inl (h.recorded hc clean))
    prior ok child

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
