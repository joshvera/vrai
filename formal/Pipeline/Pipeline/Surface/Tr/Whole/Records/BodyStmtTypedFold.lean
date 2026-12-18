import Pipeline.Surface.Tr.Whole.Records.BodyStmtTypedPair

/-! F0019, #440. Recover checked prefixes from typedChainAt. Only the first two
expressions can swap order. Each later operand sees the accumulator. -/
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

variable {st b z u : St} {Γ : TyEnv} {c : Cx} {q : ScanCx} {d n i : Nat}
  {v y p h : V} {σ τ : Ty} {w : Option Check.Ty} {s : Span}
  {x l r : SExpr} {op : BinaryOp} {mark : Option (Nat × Nat × Nat)}

namespace Fold

def nextPair (d : Nat) (op : BinaryOp) (w : Option Check.Ty) (v : V) (x : SExpr) :
    Check.M (V × V) := do
  if keeps w then
    let y ← Check.exprAt d x (some (Check.operandTy op v.ty))
    pure (v,y)
  else Check.pairRhsAt d v x

private def remaining (d : Nat) (op : BinaryOp) (w : Option Check.Ty)
    (v : V) (xs : List (SExpr × Span)) : Check.M V := do
  let mut acc := v
  for (x,s) in xs do
    let (p,h) ← nextPair d op w acc x
    acc ← Check.binaryValuesAt d op p h s
  return acc

private def flattened (d : Nat) (op : BinaryOp) (w : Option Check.Ty)
    (ls : SExpr × List (SExpr × Span)) : Check.M V := do
  let (p,h) ← initial d op w ls.1 ls.2.head!.1
  let v ← Check.binaryValuesAt d op p h ls.2.head!.2
  remaining d op w v ls.2.tail

inductive Spine (d : Nat) (op : BinaryOp) (w : Option Check.Ty) (b : St) :
    SExpr → V → St → Prop where
  | first {l r : SExpr} {s : Span} {v : V} {z : St} (single : BodyExpr.sameLeft op l ≠ true)
      (run : (Check.defaultBinaryAt (d+1) op l r w s).run b = .ok (v,z)) :
      Spine d op w b (.mk (.binary op l r) s) v z
  | step {l r : SExpr} {s : Span} {y p h v : V} {a u z : St}
      (left : Spine d op w b l y a)
      (right : (nextPair d op w y r).run a = .ok ((p,h),u))
      (last : (Check.binaryValuesAt d op p h s).run u = .ok (v,z)) :
      Spine d op w b (.mk (.binary op l r) s) v z

private def Prefix (d : Nat) (op : BinaryOp) (w : Option Check.Ty) (b : St)
    (l r : SExpr) (s : Span) (tail : List (SExpr × Span)) (v : V) (z : St) :=
  ∃ y a, Spine d op w b (.mk (.binary op l r) s) y a ∧
    (remaining d op w y tail).run a = .ok (v,z)

private theorem start {tail} (kind : Typed op) (single : BodyExpr.sameLeft op l ≠ true)
    (run : (flattened d op w (l,(r,s)::tail)).run b = .ok (v,z)) :
    Prefix d op w b l r s tail v z := by
  have eq : flattened d op w (l,(r,s)::tail) =
      (Check.defaultBinaryAt (d+1) op l r w s >>= fun y => remaining d op w y tail) := by
    rw [Check.defaultBinaryAt.eq_def]
    cases kind <;> cases k : (w.map Check.isSetOrSeq).getD false <;>
      simp only [flattened,initial,keeps,List.head!,List.tail_cons,k,Bool.true_and,
        Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind]
  rw [eq] at run
  obtain ⟨_,_,first,more⟩ := bindRun run
  exact ⟨_,_,.first single first,more⟩

private theorem push {tail x y t}
    (prev : Prefix d op w b x y t ((r,s)::tail) v z) :
    Prefix d op w b (.mk (.binary op x y) t) r s tail v z := by
  obtain ⟨_,_,tree,run⟩ := prev
  simp only [remaining,List.forIn_cons,bind_assoc,pure_bind] at run
  obtain ⟨⟨p,h⟩,_,right,more⟩ := bindRun run
  obtain ⟨_,_,last,done⟩ := bindRun more
  exact ⟨_,_,.step tree right last,done⟩

private theorem unfoldLeft (kind : Typed op) (l : SExpr) (xs : List (SExpr × Span))
    (run : (flattened d op w (Check.chain.go op l xs)).run b = .ok (v,z)) :
    ∀ r s tail, xs = (r,s)::tail → Prefix d op w b l r s tail v z := by
  induction l,xs using Check.chain.go.induct op with
  | case1 tail op' x y t same ih =>
    rw [Check.chain.go.eq_def] at run
    simp only [same,↓reduceIte] at run
    have eq : op' = op := by cases op' <;> cases op <;> first | rfl | contradiction
    subst op'
    rintro r s more rfl
    exact push (ih run _ _ _ rfl)
  | case2 tail op' x y t other =>
    rw [Check.chain.go.eq_def] at run
    simp only [other] at run
    rintro r s more rfl
    exact start kind other run
  | case3 e tail other =>
    rw [Check.chain.go.eq_def] at run
    split at run
    · exact False.elim (other _ _ _ _ rfl)
    rintro r s more rfl
    refine start kind ?_ run
    obtain ⟨k,t⟩ := e
    intro hit
    cases k <;> try contradiction
    exact (other _ _ _ _ rfl).elim

theorem spine (kind : Typed op)
    (run : (Check.typedChainAt (d+1) op l r w s).run b = .ok (v,z)) :
    Spine d op w b (.mk (.binary op l r) s) v z := by
  have eq : Check.typedChainAt (d+1) op l r w s = flattened d op w (Check.chain op l r s) := by
    rw [Check.typedChainAt.eq_def]
    cases k : (w.map Check.isSetOrSeq).getD false <;>
      simp only [flattened,initial,remaining,nextPair,keeps,k,
        Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind]
  rw [eq] at run
  obtain ⟨_,_,tree,done⟩ := unfoldLeft kind l [(r,s)] run r s [] rfl
  simp only [remaining,List.forIn_nil,pure_bind] at done
  cases done
  exact tree

end Fold

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Binary
