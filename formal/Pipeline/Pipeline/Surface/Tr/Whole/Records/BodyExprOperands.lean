import Pipeline.Surface.Tr.Whole.Records.BodyExprRuns

/-! F0019, #440. Invert scalar operands, including left-flattened chains. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {op : BinaryOp} {d : Nat} {s z : St} {v : V} {w : Option Check.Ty}
  {l r x : SExpr} {sp : Span} {st : St}

theorem Trace.boolLayout {a y} (h : Trace d s x (some .bool) v a y z) :
    Front.lay st Front.layDepth y.ty = some .bool := by
  have ok := h.accepts _ rfl
  have ty : v.ty = .bool := by cases e : v.ty <;> rw [e] at ok <;> first | rfl | contradiction
  rw [h.resultEq]
  change Front.lay st Front.layDepth (Check.coerce v .bool).ty = _
  simp only [Check.coerce,ty,show Check.needsCoerce .bool .bool = false from rfl,
    Bool.not_false,↓reduceIte] <;> rfl

theorem Trace.intLayout {a y} (h : Trace d s x (some .int) v a y z) :
    Front.lay st Front.layDepth y.ty = some .int := by
  have ok := h.accepts _ rfl
  rw [h.resultEq]
  change Front.lay st Front.layDepth (Check.coerce v .int).ty = _
  have same : Check.needsCoerce v.ty .int = false := by cases v.ty <;> rfl
  simp only [Check.coerce,same,Bool.not_false,↓reduceIte]
  cases e : v.ty <;> rw [e] at ok <;> first | rfl | contradiction

/-- The checker never runs exprAt on a flattened intermediate node.
Its index retains the original binary depth for the next descent. -/
inductive Spine (op : BinaryOp) (d : Nat) : Nat → St → SExpr → St → Prop where
  | leaf {s e v a} (run : (Check.exprAt d e (some .bool)).run s = .ok (v,a)) :
      Spine op d d s e a
  | branch {i s l a r v z sp} (left : Spine op d i s l a)
      (right : (Check.exprAt d r (some .bool)).run a = .ok (v,z)) :
      Spine op d (d+4) s (.mk (.binary op l r) sp) z

private def remaining (d : Nat) (xs : List (SExpr × Span)) : Check.M V := do
  for (e,_) in xs do let _ ← Check.exprAt d e (some .bool)
  return { ty := .bool }

private def flattened (d : Nat) (pair : SExpr × List (SExpr × Span)) : Check.M V := do
  let _ ← Check.exprAt d pair.1 (some .bool)
  remaining d pair.2

private theorem nextOperand {tail} (h : (remaining d ((x,sp)::tail)).run s = .ok (v,z)) :
    ∃ y a, (Check.exprAt d x (some .bool)).run s = .ok (y,a) ∧
      (remaining d tail).run a = .ok (v,z) := by
  unfold remaining at *
  simp only [List.forIn_cons,bind_assoc,pure_bind] at h
  exact bindRun h

private theorem unflatten (e : SExpr) (tail : List (SExpr × Span))
    (h : (flattened d (Check.chain.go op e tail)).run s = .ok (v,z)) :
    ∃ i a, Spine op d i s e a ∧ (remaining d tail).run a = .ok (v,z) := by
  induction e,tail using Check.chain.go.induct op with
  | case1 tail op' l r sp same ih =>
    rw [Check.chain.go.eq_def] at h
    simp only [same,↓reduceIte] at h
    obtain ⟨_,_,left,rest⟩ := ih h
    obtain ⟨_,_,right,done⟩ := nextOperand rest
    have eq : op' = op := by cases op' <;> cases op <;> first | rfl | contradiction
    subst op'
    exact ⟨_,_,.branch left right,done⟩
  | case2 tail op' l r sp other =>
    rw [Check.chain.go.eq_def] at h
    simp only [other] at h
    obtain ⟨_,_,run,rest⟩ := bindRun h
    exact ⟨_,_,.leaf run,rest⟩
  | case3 e tail other =>
    rw [Check.chain.go.eq_def] at h
    split at h
    · exact False.elim (other _ _ _ _ rfl)
    obtain ⟨_,_,run,rest⟩ := bindRun h
    exact ⟨_,_,.leaf run,rest⟩

private theorem chainRun
    (h : (flattened d (Check.chain op l r sp)).run s = .ok (v,z)) :
    v.ty = .bool ∧ Spine op d (d+4) s (.mk (.binary op l r) sp) z := by
  obtain ⟨_,_,left,rest⟩ := unflatten (op := op) l [(r,sp)] h
  obtain ⟨_,_,right,done⟩ := nextOperand rest
  simp only [remaining,List.forIn_nil,pure_bind] at done
  cases done
  exact ⟨rfl,.branch left right⟩

def Logical (op : BinaryOp) : Prop := op = .and ∨ op = .or ∨ op = .implies

theorem logicRun (logic : Logical op)
    (h : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) w).run s = .ok (v,z)) :
    ∃ i, d = i+1 ∧ v.ty = .bool ∧ Spine op i (i+4) s (.mk (.binary op l r) sp) z := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k] at h
  cases d with
  | zero => rw [Check.binaryAt] at h; contradiction
  | succ i =>
    refine ⟨i,rfl,?_⟩
    rcases logic with rfl | rfl | rfl
    · rw [Check.binaryAt.eq_def] at h
      exact chainRun h
    · rw [Check.binaryAt.eq_def] at h
      exact chainRun h
    · rw [Check.binaryAt.eq_def] at h
      obtain ⟨_,_,left,rest⟩ := bindRun h
      obtain ⟨_,_,right,done⟩ := bindRun rest
      cases done
      exact ⟨rfl,.branch (.leaf left) right⟩

theorem notRun
    (h : (Check.exprBodyAt (d+1) (.mk (.unary .not x) sp) w).run s = .ok (v,z)) :
    ∃ a u, (Check.exprAt d x none).run s = .ok (a,u) ∧
      (Check.isBv a.ty = true ∨ (a.ty = .bool ∧ v.ty = .bool)) := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k,show (UnaryOp.not == .neg) = false from rfl,
    Bool.false_eq_true,Bool.false_and,Bool.or_false,↓reduceIte] at h
  obtain ⟨a,u,run,rest⟩ := bindRun h
  refine ⟨a,u,run,?_⟩
  split at rest
  · exact .inl (by assumption)
  obtain ⟨_,_,ok,done⟩ := bindRun rest
  unfold Check.expectTy at ok
  split at ok
  · rename_i accepts
    cases done
    refine .inr ⟨?_,rfl⟩
    cases eq : a.ty <;> rw [eq] at accepts <;> first | rfl | contradiction
  · obtain ⟨_,_,_,rest⟩ := bindRun ok
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
