import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs

/-! F0019, #440. Recover both checking orders for a single arithmetic
operation and the accumulator of every left-flattened arithmetic chain. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {op : BinaryOp} {s a z : St} {l r x : SExpr} {d : Nat} {v y p q : V}
  {sp : Span} {w : Option Check.Ty} {t : Check.Ty}

inductive Arithmetic : BinaryOp → Prop where
  | add : Arithmetic .add
  | mul : Arithmetic .mul
  | div : Arithmetic .div
  | rem : Arithmetic .rem

def sameLeft (op : BinaryOp) (l : SExpr) : Bool :=
  match l.k with | .binary op' _ _ => op' == op | _ => false

/-- A single arithmetic operation reaches pairAt only in the absence
of a left chain of the same operator. -/
def Paired (op : BinaryOp) (l : SExpr) : Prop :=
  (∃ cmp, ScalarOp op cmp) ∨ (Arithmetic op ∧ sameLeft op l ≠ true)

private theorem arithmeticInt (op : BinaryOp) (l r : V) :
    scalar (Check.arithmeticTy op l r) = some .int := by
  unfold Check.arithmeticTy
  dsimp only
  split <;> split <;> rfl

set_option maxHeartbeats 1800000 in
theorem arithmeticValues (kind : Arithmetic op)
    (h : (Check.binaryValuesAt d op p q sp).run s = .ok (v,z)) :
    z = s ∧ ∃ t, scalar p.ty = some t ∧ scalar v.ty = some t := by
  cases d with
  | zero => rw [Check.binaryValuesAt] at h; contradiction
  | succ d =>
    rw [Check.binaryValuesAt.eq_def] at h
    by_cases bits : Check.isBv p.ty = true
    · have ty : scalar p.ty = some p.ty := by
        cases eq : p.ty <;> rw [eq] at bits <;> first | rfl | contradiction
      cases kind <;> simp only [bits,↓reduceIte] at h <;> cases h <;> exact ⟨rfl,_,ty,ty⟩
    have decimal : Check.isDecimal p.ty = true → ∃ t, scalar p.ty = some t := by
      intro yes
      cases eq : p.ty <;> rw [eq] at yes <;> first | contradiction | exact ⟨_,rfl⟩
    have int : Check.isInt p.ty = true → scalar p.ty = some .int := by
      intro yes
      cases eq : p.ty <;> rw [eq] at yes <;> first | contradiction | rfl
    cases kind <;> simp only [bits,Bool.false_eq_true,↓reduceIte] at h
    all_goals
      repeat' first
        | solve
          | obtain ⟨_,_,fail,_⟩ := bindRun h
            obtain ⟨_,_,_,bad⟩ := bindRun fail
            contradiction
        | solve
          | cases h
            refine ⟨rfl,.int,int (by assumption),?_⟩
            dsimp only
            apply arithmeticInt
        | solve
          | cases h
            obtain ⟨_,ty⟩ := decimal (by assumption)
            exact ⟨rfl,_,ty,ty⟩
        | split at h

private def operand (p : V) (x : SExpr) : Check.M Check.Ty :=
  if Check.isBv p.ty || Check.isDecimal p.ty then pure p.ty else do
    Check.expectTy p.ty .int x.sp
    pure .int

private def remaining (op : BinaryOp) (d : Nat) (t : Check.Ty) (p : V)
    (xs : List (SExpr × Span)) : Check.M V := do
  let mut acc := p
  for (e,s) in xs do
    let rv ← Check.exprAt d e (some t)
    acc ← Check.binaryValuesAt d op acc rv s
  return acc

private def flattened (op : BinaryOp) (d : Nat)
    (pair : SExpr × List (SExpr × Span)) : Check.M V := do
  let (cur,tail) := pair
  let first ← Check.exprAt d cur none
  let t ← if Check.isBv first.ty || Check.isDecimal first.ty then pure first.ty else do
    Check.expectTy first.ty .int cur.sp
    pure Check.Ty.int
  remaining op d t first tail

private theorem nextOperand {xs}
    (h : (remaining op d t p ((x,sp)::xs)).run s = .ok (v,z)) :
    ∃ y a u b, (Check.exprAt d x (some t)).run s = .ok (y,a) ∧
      (Check.binaryValuesAt d op p y sp).run a = .ok (u,b) ∧
      (remaining op d t u xs).run b = .ok (v,z) := by
  unfold remaining at *
  simp only [List.forIn_cons,bind_assoc,pure_bind] at h
  obtain ⟨y,a,run,rest⟩ := bindRun h
  obtain ⟨u,b,next,tail⟩ := bindRun rest
  exact ⟨y,a,u,b,run,next,tail⟩

private theorem operandRun (h : (operand p x).run s = .ok (t,z)) :
    z = s ∧ scalar p.ty = some t ∧ scalar t = some t := by
  unfold operand at h
  split at h
  · rename_i ok
    cases h
    cases eq : p.ty <;> rw [eq] at ok <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,expect,done⟩ := bindRun h
  unfold Check.expectTy at expect
  split at expect
  · rename_i compatible
    cases expect
    cases done
    cases eq : p.ty <;> rw [eq] at compatible <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨_,_,_,rest⟩ := bindRun expect
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

/-- The checker fixes t from the first leaf. Each branch retains the
actual accumulator and the state after checking the right sibling.
Only leaves enter exprAt, at depth d. -/
inductive ArithSpine (op : BinaryOp) (d : Nat) (t : Check.Ty) :
    Nat → St → SExpr → V → St → Prop where
  | leaf {s a : St} {x : SExpr} {p : V} (atomic : sameLeft op x ≠ true)
      (run : (Check.exprAt d x none).run s = .ok (p,a)) (ty : scalar p.ty = some t) :
      ArithSpine op d t d s x p a
  | branch {j : Nat} {s a z : St} {l r : SExpr} {p y v : V} {sp : Span}
      (left : ArithSpine op d t j s l p a)
      (right : (Check.exprAt d r (some t)).run a = .ok (y,z))
      (ty : scalar y.ty = some t)
      (combine : (Check.binaryValuesAt d op p y sp).run z = .ok (v,z)) :
      ArithSpine op d t (d+4) s (.mk (.binary op l r) sp) v z

private def PrefixRun (op : BinaryOp) (d j : Nat) (s : St) (x : SExpr)
    (tail : List (SExpr × Span)) (v : V) (z : St) : Prop :=
  ∃ p a t, ArithSpine op d t j s x p a ∧ scalar p.ty = some t ∧
    scalar t = some t ∧ (remaining op d t p tail).run a = .ok (v,z)

private theorem firstOperand {tail} (atomic : sameLeft op x ≠ true)
    (h : (flattened op d (x,tail)).run s = .ok (v,z)) : ∃ j, PrefixRun op d j s x tail v z := by
  unfold flattened at h
  obtain ⟨p,a,run,rest⟩ := bindRun h
  have cont : (operand p x >>= fun t => remaining op d t p tail).run a = .ok (v,z) := by
    unfold operand
    dsimp only at rest
    split at rest
    · rename_i yes; rw [ite_eq_left yes]; exact rest
    · rename_i no; rw [ite_eq_right no,bind_assoc]; exact rest
  obtain ⟨t,b,test,last⟩ := bindRun cont
  obtain ⟨rfl,ty,normalized⟩ := operandRun test
  exact ⟨_,_,_,_,.leaf atomic run ty,ty,normalized,last⟩

private theorem appendOperand {tail} (kind : Arithmetic op)
    (prev : ∃ j, PrefixRun op d j s l ((r,sp)::tail) v z) :
    PrefixRun op d (d+4) s (.mk (.binary op l r) sp) tail v z := by
  obtain ⟨j,p,a,t,left,ty,normalized,rest⟩ := prev
  obtain ⟨y,b,u,c,right,combine,last⟩ := nextOperand rest
  obtain ⟨rfl,_,input,output⟩ := arithmeticValues kind combine
  rw [ty] at input
  cases input
  obtain ⟨_,_,_,_,trace⟩ := traceExpr right
  exact ⟨_,_,_,.branch left right (trace.scalarExpected.trans normalized) combine,
    output,normalized,last⟩

private theorem unflattenArithmetic (kind : Arithmetic op) (e : SExpr) (tail : List (SExpr × Span))
    (h : (flattened op d (Check.chain.go op e tail)).run s = .ok (v,z)) :
    ∃ j, PrefixRun op d j s e tail v z := by
  induction e,tail using Check.chain.go.induct op with
  | case1 tail op' l r sp same ih =>
    rw [Check.chain.go.eq_def] at h
    simp only [same,↓reduceIte] at h
    have eq : op' = op := by cases op' <;> cases op <;> first | rfl | contradiction
    subst op'
    exact ⟨_,appendOperand kind (ih h)⟩
  | case2 tail op' l r sp other =>
    rw [Check.chain.go.eq_def] at h
    simp only [other] at h
    exact firstOperand other h
  | case3 e tail other =>
    rw [Check.chain.go.eq_def] at h
    split at h
    · exact False.elim (other _ _ _ _ rfl)
    refine firstOperand ?_ h
    cases e with
    | mk k s =>
      intro yes
      cases k <;> try contradiction
      exact False.elim (other _ _ _ _ rfl)

private theorem arithmeticChain (kind : Arithmetic op)
    (h : (flattened op d (Check.chain op l r sp)).run s = .ok (v,z)) :
    ∃ t, scalar v.ty = some t ∧ ArithSpine op d t (d+4) s (.mk (.binary op l r) sp) v z := by
  obtain ⟨_,_,_,tree,ty,_,last⟩ :=
    appendOperand kind (unflattenArithmetic kind l [(r,sp)] h)
  simp only [remaining,List.forIn_nil,pure_bind] at last
  cases last
  exact ⟨_,ty,tree⟩

private theorem arithmeticPair (kind : Arithmetic op)
    (h : (Check.defaultBinaryAt d op l r w sp).run s = .ok (v,z)) :
    ∃ i t, d = i+2 ∧ scalar v.ty = some t ∧ CheckedPair i s l r t := by
  cases d with
  | zero => rw [Check.defaultBinaryAt] at h; contradiction
  | succ i =>
    have run : (Check.pairAt i l r >>= fun pq =>
        Check.binaryValuesAt i op pq.1 pq.2 sp).run s = .ok (v,z) := by
      rw [Check.defaultBinaryAt.eq_def] at h
      cases kind <;> exact h
    obtain ⟨⟨p,q⟩,a,pair,next⟩ := bindRun run
    cases i with
    | zero => rw [Check.pairAt] at pair; contradiction
    | succ i =>
      obtain ⟨_,_,ty,out⟩ := arithmeticValues kind next
      exact ⟨_,_,rfl,out,pairRun pair ty⟩

theorem arithmeticRun (kind : Arithmetic op)
    (h : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) w).run s = .ok (v,z)) :
    ∃ t, scalar v.ty = some t ∧
      ((sameLeft op l ≠ true ∧ ∃ i, d = i+3 ∧ CheckedPair i s l r t) ∨
       (sameLeft op l = true ∧ ∃ i, d = i+1 ∧
         ArithSpine op i t (i+4) s (.mk (.binary op l r) sp) v z)) := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k] at h
  cases d with
  | zero => rw [Check.binaryAt] at h; contradiction
  | succ n =>
    have run : (if sameLeft op l then flattened op n (Check.chain op l r sp)
        else Check.defaultBinaryAt n op l r w sp).run s = .ok (v,z) := by
      rw [Check.binaryAt.eq_def] at h
      cases kind <;> exact h
    split at run
    · obtain ⟨_,ty,tree⟩ := arithmeticChain kind run
      exact ⟨_,ty,.inr ⟨by assumption,_,rfl,tree⟩⟩
    · obtain ⟨_,_,rfl,ty,both⟩ := arithmeticPair kind run
      exact ⟨_,ty,.inl ⟨by assumption,_,rfl,both⟩⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
