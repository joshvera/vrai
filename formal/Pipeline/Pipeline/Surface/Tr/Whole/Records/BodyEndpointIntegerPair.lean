import Pipeline.Surface.Tr.Whole.Records.BodyEndpointUnary

/-! F0019, #440. Follow integer operands through the two inference
orders. The reconstructed full right-hand check must end at the
actual pair exit before its recording can be used in the endpoint. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory
open _root_.Surface.Check (St V)
open BodyExpr (Arithmetic scalar)
open BodyLimits (ScanCx)
open BodyHistory.Index (extent)

variable {c : ScanCx} {cut b a z : St} {l r x : Expr} {s : Span} {d i : Nat}
  {v p q : V} {w : Option Check.Ty} {op : BinaryOp}

theorem EndpointRegion.integer (reg : EndpointRegion c cut b z)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (good : Index.Good (extent b) w) (ty : scalar v.ty = some .int) :
    IntegerVisit c cut x := by
  obtain ⟨j,raw,_,rfl,trace⟩ := BodyExpr.traceExpr run
  have body := trace.body
  cases j with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ j =>
    refine ⟨j,b,w,raw,_,z,⟨_,.inl run⟩,good,reg,body,?_⟩
    rw [trace.scalarEq] at ty
    cases eq : raw.ty <;> rw [eq] at ty <;> first | rfl | cases ty

theorem EndpointRegion.integerSiblings (reg : EndpointRegion c cut b z)
    (first : (Check.exprAt d l none).run b = .ok (p,a))
    (last : (Check.exprAt i r w).run a = .ok (q,z))
    (dest : Index.Good (extent a) w)
    (lt : scalar p.ty = some .int) (rt : scalar q.ty = some .int) :
    IntegerVisit c cut l ∧ IntegerVisit c cut r := by
  obtain ⟨_,one⟩ := ValueRun.full first
  obtain ⟨_,two⟩ := ValueRun.full last
  obtain ⟨pre,owner⟩ := one.progressOwner
  have mid := (one.growth reg.valid Index.Good.none).2
  have trail := Index.Extent.trail (two.growth mid dest).1
  exact ⟨(reg.before trail two.progressOwner.1.during).integer first Index.Good.none lt,
    (reg.after pre owner mid).integer last dest rt⟩

private theorem leftExit (order : BodyExpr.LeftFirst b l r)
    (pair : (Check.pairAt (d+1) l r).run b = .ok ((p,q),z))
    (lhs : (Check.exprAt d l none).run b = .ok (v,a))
    {y u} (inner : (Check.exprInnerAt (d-1) r (some (Check.siblingTy v.ty))).run a = .ok (y,u)) :
    z = u := by
  obtain ⟨_,_,left,right,noLit,noCtx⟩ := order
  unfold BodyExpr.literalFirst at noLit
  rw [Check.pairAt.eq_def] at pair
  simp only [StateT.run_bind,right,okBind,noLit,Bool.false_eq_true,↓reduceIte,left,noCtx,lhs] at pair
  cases d with
  | zero => rw [Check.pairRhsAt] at pair; contradiction
  | succ d =>
    rw [Check.pairRhsAt.eq_def] at pair
    obtain ⟨_,_,run,post⟩ := bindRun pair
    rw [show d+1-1 = d from rfl] at inner
    rw [inner] at run
    cases run
    exact EndpointRegion.pairState post

private theorem rightExit (order : BodyExpr.RightFirst b l r v w)
    (pair : (Check.pairAt (d+1) l r).run b = .ok ((p,q),z))
    (rhs : (Check.exprAt d r none).run b = .ok (v,a))
    {y u} (lhs : (Check.exprAt d l w).run a = .ok (y,u)) :
    z = u := by
  rw [Check.pairAt.eq_def] at pair
  cases order with
  | literal probe yes hint =>
    unfold BodyExpr.literalFirst at yes
    subst w
    cases bv : Check.isBv v.ty <;>
      simp only [bv,Bool.false_eq_true,↓reduceIte] at lhs
    · simp only [StateT.run_bind,probe,okBind,yes,↓reduceIte,rhs,bv,Bool.false_eq_true,lhs] at pair
      exact EndpointRegion.pairState pair
    · simp only [StateT.run_bind,probe,okBind,yes,↓reduceIte,rhs,bv,lhs] at pair
      cases pair; rfl
  | context left right noLit yes =>
    unfold BodyExpr.literalFirst at noLit
    simp only [StateT.run_bind,right,okBind,noLit,Bool.false_eq_true,↓reduceIte,left,yes,rhs,lhs] at pair
    cases pair; rfl

theorem EndpointRegion.integerPair (reg : EndpointRegion c cut b z)
    (pair : (Check.pairAt d l r).run b = .ok ((p,q),z)) (numeric : scalar p.ty = some .int) :
    IntegerVisit c cut l ∧ IntegerVisit c cut r := by
  cases d with
  | zero => rw [Check.pairAt] at pair; contradiction
  | succ d =>
    cases BodyExpr.pairRun pair numeric with
    | left order lhs inner rhs lt rt =>
      cases leftExit order pair lhs inner
      have good := ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) reg.valid lhs).2.2
      exact reg.integerSiblings lhs rhs
        (Index.Good.some (Index.Good.siblingTy (Index.Good.val good))) lt rt
    | right order rhs lhs lt rt =>
      cases rightExit order pair rhs lhs
      have good := ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) reg.valid rhs).2.2
      refine (reg.integerSiblings rhs lhs ?_ rt lt).symm
      cases order with
      | context => exact Index.Good.some (Index.Good.val good)
      | literal _ _ hint =>
        rw [hint]; split
        · exact Index.Good.some (Index.Good.val good)
        · exact Index.Good.none

/-- Subtraction can return a set as well as a number. An integer result
excludes the set and fixed-width branches before descending to the pair. -/
private theorem subtractValues
    (run : (Check.binaryValuesAt d .sub p q s).run b = .ok (v,z))
    (integer : Check.isInt v.ty = true) : z = b ∧ scalar p.ty = some .int := by
  cases d with
  | zero => rw [Check.binaryValuesAt] at run; contradiction
  | succ d =>
    rw [Check.binaryValuesAt.eq_def] at run
    cases shape : p.ty <;>
      simp only [shape,Check.isBv,Check.bvBinary,Check.isDecimal,Check.isInt,
        Bool.false_eq_true,↓reduceIte,pure_bind] at run
    all_goals first
      | solve | cases run; exact ⟨rfl,rfl⟩
      | solve | cases run; contradiction
      | obtain ⟨_,_,bad,_⟩ := bindRun run
        obtain ⟨_,_,_,bad⟩ := bindRun bad
        contradiction

inductive IntegerOp : BinaryOp → Prop where
  | arithmetic {op : BinaryOp} (kind : Arithmetic op) : IntegerOp op
  | sub : IntegerOp .sub

theorem IntegerOp.values (kind : IntegerOp op)
    (run : (Check.binaryValuesAt d op p q s).run b = .ok (v,z))
    (integer : Check.isInt v.ty = true) : z = b ∧ scalar p.ty = some .int := by
  cases kind with
  | sub => exact subtractValues run integer
  | arithmetic kind =>
    obtain ⟨same,t,lt,out⟩ := BodyExpr.arithmeticValues kind run
    have ty : scalar v.ty = some .int := by
      cases eq : v.ty <;> rw [eq] at integer <;> first | rfl | contradiction
    exact ⟨same,lt.trans (out.symm.trans ty)⟩

private theorem keptImpossible
    (kept : (w.map Check.isSetOrSeq).getD false = true)
    (run : (Check.exprAt d l (w.map (Check.operandTy op))).run b = .ok (p,a))
    (numeric : scalar p.ty = some .int) : False := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  cases w with
  | none => contradiction
  | some t =>
    have eq := trace.scalarExpected
    rw [numeric] at eq
    cases t <;> first | contradiction | cases op <;>
      first | contradiction | rename_i el; cases el <;> contradiction

theorem EndpointRegion.integerDefault (reg : EndpointRegion c cut b z)
    (kind : IntegerOp op)
    (run : (Check.defaultBinaryAt d op l r w s).run b = .ok (v,z))
    (integer : Check.isInt v.ty = true) :
    IntegerVisit c cut l ∧ IntegerVisit c cut r := by
  cases d with
  | zero => rw [Check.defaultBinaryAt] at run; contradiction
  | succ i =>
    rw [Check.defaultBinaryAt.eq_def] at run
    dsimp only at run
    have branch {p : Prop} [Decidable p] {f g : Check.M V}
        (h : (if p then f else g).run b = .ok (v,z)) :
        (p ∧ f.run b = .ok (v,z)) ∨ g.run b = .ok (v,z) := by
      split at h
      · exact .inl ⟨by assumption,h⟩
      · exact .inr h
    rcases branch run with ⟨keeps,run⟩ | run
    · obtain ⟨_,_,lhs,rest⟩ := bindRun run
      obtain ⟨_,_,_,rest⟩ := bindRun rest
      obtain ⟨_,_,done,post⟩ := bindRun rest
      cases done
      simp only [Bool.and_eq_true] at keeps
      exact False.elim (keptImpossible keeps.2 lhs (kind.values post integer).2)
    · obtain ⟨⟨p,q⟩,_,pair,post⟩ := bindRun run
      obtain ⟨rfl,ty⟩ := kind.values post integer
      exact reg.integerPair pair ty

theorem IntegerVisit.direct (h : IntegerVisit c cut (.mk (.binary op l r) s))
    (kind : IntegerOp op) (plain : BodyExpr.sameLeft op l = false) :
    IntegerVisit c cut l ∧ IntegerVisit c cut r := by
  obtain ⟨_,_,_,_,_,_,run,_,reg,body,integer⟩ := h
  have direct : Operand.Direct op l := by
    cases kind with
    | sub => exact plain
    | arithmetic arith => cases arith <;> exact plain
  obtain ⟨_,check⟩ := direct.defaultRun body
  exact (reg.body run body).integerDefault kind check integer

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
