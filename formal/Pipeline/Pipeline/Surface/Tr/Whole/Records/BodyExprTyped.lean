import Pipeline.Surface.Tr.Whole.Records.BodyExprArithmetic

/-! F0019, #440. Recover the initial pair and the accumulator checks
for subtraction, union, intersection and sequence concatenation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {op : BinaryOp} {s a z : St} {l r x : SExpr} {d : Nat} {v y p q : V}
  {sp : Span} {w : Option Check.Ty}

inductive TypedOp : BinaryOp → Prop where
  | sub : TypedOp .sub
  | union : TypedOp .union
  | intersect : TypedOp .intersect
  | concat : TypedOp .concat

namespace TypedOp

def first (op : BinaryOp) (d : Nat) (w : Option Check.Ty) (l r : SExpr) : Check.M (V × V) :=
  if (w.map Check.isSetOrSeq).getD false then do
    let a ← Check.exprAt d l (w.map (Check.operandTy op))
    let b ← Check.exprAt d r (some (Check.operandTy op a.ty))
    pure (a,b)
  else Check.pairAt d l r

def next (op : BinaryOp) (d : Nat) (w : Option Check.Ty) (v : V) (r : SExpr) : Check.M (V × V) :=
  if (w.map Check.isSetOrSeq).getD false then do
    let b ← Check.exprAt d r (some (Check.operandTy op v.ty))
    pure (v,b)
  else Check.pairRhsAt d v r

/-- The first pair may be inferred in either order. Every further
operand uses the checked accumulator, even after a sibling join. -/
inductive Spine (op : BinaryOp) (d : Nat) (w : Option Check.Ty) :
    St → SExpr → V → St → Prop where
  | start {s a z : St} {l r : SExpr} {sp : Span} {p q v : V} (atomic : sameLeft op l ≠ true)
      (pair : (first op d w l r).run s = .ok ((p,q),a))
      (combine : (Check.binaryValuesAt d op p q sp).run a = .ok (v,z)) :
      Spine op d w s (.mk (.binary op l r) sp) v z
  | extend {s b a z : St} {l r : SExpr} {sp : Span} {prev p q v : V} (left : Spine op d w s l prev b)
      (pair : (next op d w prev r).run b = .ok ((p,q),a))
      (combine : (Check.binaryValuesAt d op p q sp).run a = .ok (v,z)) :
      Spine op d w s (.mk (.binary op l r) sp) v z

private def rest (op : BinaryOp) (d : Nat) (w : Option Check.Ty) (v : V)
    (xs : List (SExpr × Span)) : Check.M V := do
  let mut acc := v
  for (e,s) in xs do
    let (l,r) ← next op d w acc e
    acc ← Check.binaryValuesAt d op l r s
  return acc

private def runChain (op : BinaryOp) (d : Nat) (w : Option Check.Ty)
    (xs : SExpr × List (SExpr × Span)) : Check.M V := do
  let (cur,tail) := xs
  let (r,sp) := tail.head!
  let (a,b) ← first op d w cur r
  let v ← Check.binaryValuesAt d op a b sp
  rest op d w v tail.tail

private def Prefix (op : BinaryOp) (d : Nat) (w : Option Check.Ty) (s : St) (x : SExpr)
    (tail : List (SExpr × Span)) (v : V) (z : St) : Prop :=
  ∃ p a, Spine op d w s x p a ∧ (rest op d w p tail).run a = .ok (v,z)

private theorem beginPair {tail} (atomic : sameLeft op l ≠ true)
    (h : (runChain op d w (l,(r,sp)::tail)).run s = .ok (v,z)) :
    Prefix op d w s (.mk (.binary op l r) sp) tail v z := by
  unfold runChain at h
  obtain ⟨⟨p,q⟩,a,pair,more⟩ := bindRun h
  obtain ⟨_,_,combine,last⟩ := bindRun more
  exact ⟨_,_,.start atomic pair combine,last⟩

private theorem extendPair {tail}
    (h : Prefix op d w s l ((r,sp)::tail) v z) :
    Prefix op d w s (.mk (.binary op l r) sp) tail v z := by
  obtain ⟨_,_,left,more⟩ := h
  unfold rest at more
  simp only [List.forIn_cons,bind_assoc,pure_bind] at more
  obtain ⟨⟨_,_⟩,_,pair,more⟩ := bindRun more
  obtain ⟨_,_,combine,last⟩ := bindRun more
  exact ⟨_,_,.extend left pair combine,last⟩

private theorem unflatten (e : SExpr) (tail : List (SExpr × Span))
    (h : (runChain op d w (Check.chain.go op e tail)).run s = .ok (v,z)) :
    ∀ r sp xs, tail = (r,sp)::xs → Prefix op d w s (.mk (.binary op e r) sp) xs v z := by
  induction e,tail using Check.chain.go.induct op with
  | case1 tail op' l r sp same ih =>
    rw [Check.chain.go.eq_def] at h
    simp only [same,↓reduceIte] at h
    have eq : op' = op := by cases op' <;> cases op <;> first | rfl | contradiction
    subst op'
    rintro _ _ _ rfl
    exact extendPair (ih h r sp _ rfl)
  | case2 tail op' l r sp other =>
    rintro _ _ _ rfl
    rw [Check.chain.go.eq_def] at h
    simp only [other] at h
    exact beginPair other h
  | case3 e tail other =>
    rintro _ _ _ rfl
    rw [Check.chain.go.eq_def] at h
    split at h
    · exact False.elim (other _ _ _ _ rfl)
    refine beginPair ?_ h
    cases e with
    | mk k s =>
      intro yes
      cases k <;> try contradiction
      exact False.elim (other _ _ _ _ rfl)

/-- Both binary dispatches consume the same two checker levels.
The single operation uses exactly the first pair of the chain. -/
theorem recover (kind : TypedOp op)
    (h : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) w).run s = .ok (v,z)) :
    ∃ i, d = i+2 ∧ Spine op i w s (.mk (.binary op l r) sp) v z := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k] at h
  cases d with
  | zero => rw [Check.binaryAt] at h; contradiction
  | succ n =>
    have run : (if sameLeft op l then Check.typedChainAt n op l r w sp
        else Check.defaultBinaryAt n op l r w sp).run s = .ok (v,z) := by
      rw [Check.binaryAt.eq_def] at h
      cases kind <;> exact h
    cases n with
    | zero =>
      split at run
      · rw [Check.typedChainAt] at run; contradiction
      · rw [Check.defaultBinaryAt] at run; contradiction
    | succ i =>
      refine ⟨i,rfl,?_⟩
      split at run
      · rw [Check.typedChainAt.eq_def] at run
        dsimp only at run
        have flat : (runChain op i w (Check.chain op l r sp)).run s = .ok (v,z) := by
          cases kept : (w.map Check.isSetOrSeq).getD false <;>
            simp only [runChain,rest,first,next,kept,Bool.false_eq_true,↓reduceIte,bind_assoc] at run ⊢ <;>
            exact run
        obtain ⟨_,_,tree,last⟩ := unflatten l [(r,sp)] flat r sp [] rfl
        simp only [rest,List.forIn_nil,pure_bind] at last
        cases last
        exact tree
      · have pair : (first op i w l r >>= fun pq =>
            Check.binaryValuesAt i op pq.1 pq.2 sp).run s = .ok (v,z) := by
          rw [Check.defaultBinaryAt.eq_def] at run
          dsimp only at run
          cases kind <;> cases kept : (w.map Check.isSetOrSeq).getD false <;>
            simp only [first,kept,Bool.true_and,Bool.false_eq_true,↓reduceIte,bind_assoc] at run ⊢ <;>
            exact run
        obtain ⟨⟨_,_⟩,_,both,combine⟩ := bindRun pair
        exact .start (by assumption) both combine

open TypedTLA

/-- Target operations supported at the common layout of a pair. -/
inductive Form : BinaryOp → Ty → Prop where
  | minus : Form .sub .int
  | diff {t} : Form .sub (.set t)
  | union {t} : Form .union (.set t)
  | inter {t} : Form .intersect (.set t)
  | append {t} : Form .concat (.seq t)
  | bvSub {sign width} : Form .sub (.bv sign width)
  | bvOr {sign width} : Form .union (.bv sign width)
  | bvAnd {sign width} : Form .intersect (.bv sign width)

set_option maxHeartbeats 2400000 in
theorem values (kind : TypedOp op)
    (run : (Check.binaryValuesAt d op p q sp).run s = .ok (v,z)) :
    z = s ∧ LayoutEq v.ty p.ty ∧ ∀ st τ,
      Front.lay st Front.layDepth p.ty = some τ → Form op τ := by
  cases d with
  | zero => rw [Check.binaryValuesAt] at run; contradiction
  | succ d =>
    rw [Check.binaryValuesAt.eq_def] at run
    dsimp only at run
    cases kind <;> cases ty : p.ty <;> rw [ty] at run
    all_goals
      simp only [Check.isBv,Check.bvBinary,Check.isDecimal,Check.isInt,↓reduceIte,
        Bool.false_eq_true,pure_bind] at run
    all_goals
      first
      | solve
        | obtain ⟨_,_,fail,_⟩ := bindRun run
          obtain ⟨_,_,_,bad⟩ := bindRun fail
          contradiction
      | skip
    all_goals
      repeat' split at run
    all_goals
      cases run
      refine ⟨rfl,?_,?_⟩
      · intro st n; first | rfl | exact siblingLayout | cases n <;> rfl
      · intro st τ layout
        rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay.eq_def] at layout
        dsimp only at layout
        first
        | solve | split at layout <;> cases layout <;> constructor
        | solve | cases layout <;> constructor
        | obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp layout
          cases eq
          constructor

/-- The asymmetric probe widens Nat, including in a set, without
changing the layout consumed by the operation. -/
theorem operandLayout (op : BinaryOp) (t : Check.Ty) :
    LayoutEq (Check.operandTy op t) t := by
  intro st n
  have probe : Front.lay st n (Check.probeTy t) = Front.lay st n t := by
    rw [Check.probeTy.eq_def]
    split
    · cases n <;> rfl
    · cases n with
      | zero => rfl
      | succ n =>
        rw [Front.lay,Front.lay]
        cases n <;> rfl
    · rfl
  cases op <;> first | rfl | exact probe

/-- A sibling follows either the actual left check of the first
pair or the accumulator of a nonempty prefix. Only the former
passes through pairAt and spends another level. -/
inductive Sibling (op : BinaryOp) (w : Option Check.Ty) (s : St) (l r : SExpr) :
    Nat → Nat → V → St → Prop where
  | head {i v a} (atomic : sameLeft op l ≠ true)
      (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
      (order : LeftFirst s l r) (lhs : (Check.exprAt i l none).run s = .ok (v,a)) :
      Sibling op w s l r (i+1) i v a
  | later {i v a} (infer : (w.map Check.isSetOrSeq).getD false ≠ true)
      (prev : Spine op i w s l v a) : Sibling op w s l r i i v a

end TypedOp

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
