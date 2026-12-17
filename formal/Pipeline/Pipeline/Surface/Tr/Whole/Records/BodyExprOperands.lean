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
  | leaf {s e v a} (atomic : op = .implies ∨ ∀ l r sp, e ≠ _root_.Surface.Expr.mk (.binary op l r) sp)
      (run : (Check.exprAt d e (some .bool)).run s = .ok (v,a)) :
      Spine op d d s e a
  | branch {i s l a r v z sp} (ordinary : op = .implies → i = d)
      (left : Spine op d i s l a)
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

private theorem unflatten (flat : op ≠ .implies) (e : SExpr) (tail : List (SExpr × Span))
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
    exact ⟨_,_,.branch (fun h => False.elim (flat h)) left right,done⟩
  | case2 tail op' l r sp other =>
    rw [Check.chain.go.eq_def] at h
    simp only [other] at h
    obtain ⟨_,_,run,rest⟩ := bindRun h
    refine ⟨_,_,.leaf (.inr ?_) run,rest⟩
    intro x y s eq
    cases eq
    apply other
    cases op <;> rfl
  | case3 e tail other =>
    rw [Check.chain.go.eq_def] at h
    split at h
    · exact False.elim (other _ _ _ _ rfl)
    obtain ⟨_,_,run,rest⟩ := bindRun h
    exact ⟨_,_,.leaf (.inr (other op)) run,rest⟩

private theorem chainRun (flat : op ≠ .implies)
    (h : (flattened d (Check.chain op l r sp)).run s = .ok (v,z)) :
    v.ty = .bool ∧ Spine op d (d+4) s (.mk (.binary op l r) sp) z := by
  obtain ⟨_,_,left,rest⟩ := unflatten flat l [(r,sp)] h
  obtain ⟨_,_,right,done⟩ := nextOperand rest
  simp only [remaining,List.forIn_nil,pure_bind] at done
  cases done
  exact ⟨rfl,.branch (fun h => False.elim (flat h)) left right⟩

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
      exact chainRun (by decide) h
    · rw [Check.binaryAt.eq_def] at h
      exact chainRun (by decide) h
    · rw [Check.binaryAt.eq_def] at h
      obtain ⟨_,_,left,rest⟩ := bindRun h
      obtain ⟨_,_,right,done⟩ := bindRun rest
      cases done
      exact ⟨rfl,.branch (fun _ => rfl) (.leaf (.inl rfl) left) right⟩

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

private theorem bvWanted {n : Int} {t : Check.Ty}
    (hit : (Check.bvWant n w sp).run s = .ok (some t,z)) :
    ∃ sign width, t = .bv sign width ∧ w = some t := by
  unfold Check.bvWant at hit
  split at hit
  · split at hit
    · cases hit; exact ⟨_,_,rfl,rfl⟩
    · obtain ⟨_,_,_,bad⟩ := bindRun hit
      obtain ⟨_,_,failed,_⟩ := bindRun bad
      contradiction
  · cases hit

theorem intRun {n : Int}
    (h : (Check.exprBodyAt (d+1) (.mk (.int n) sp) w).run s = .ok (v,z)) :
    v.ty = .int ∨ ∃ sign width, v.ty = .bv sign width ∧ w = some v.ty := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k] at h
  obtain ⟨opt,a,hit,rest⟩ := bindRun h
  cases opt with
  | none => cases rest; exact .inl rfl
  | some t =>
    cases rest
    exact .inr (bvWanted hit)

theorem bitRun {text : String}
    (h : (Check.exprBodyAt (d+1) (.mk (.bitVec text) sp) w).run s = .ok (v,z)) :
    ∃ sign width, v.ty = .bv sign width := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k] at h
  split at h
  · rename_i t suffix
    cases h
    unfold Check.bvLiteral? Check.bvType? at suffix
    generalize (text.dropWhile _).toString = name at suffix
    simp only [Option.bind_eq_some_iff] at suffix
    obtain ⟨_,_,hit⟩ := suffix
    split at hit <;> cases hit <;> exact ⟨_,_,rfl⟩
  · contradiction

theorem bitsLayout {t : Check.Ty} {τ : Ty} {sign width}
    (layout : Front.lay st Front.layDepth t = some τ) (ty : t = .bv sign width) :
    ∃ s w, τ = .bv s w := by
  subst t
  unfold Front.layDepth at layout
  rw [Front.lay.eq_def] at layout
  simp only [Bind.bind] at layout
  split at layout <;> cases layout <;> exact ⟨_,_,rfl⟩

/-- The special negative literal does not evaluate its positive
magnitude. On every other path the operand is checked without a want. -/
def Negative (d : Nat) (s : St) (x : SExpr) (v : V) : Prop :=
  (∃ n sign width, x.k = .int n ∧ v.ty = .bv sign width) ∨
    ∃ a u, (Check.exprAt d x none).run s = .ok (a,u) ∧
      ((v.ty = .int ∧ Check.isInt a.ty = true) ∨
       (v.ty = a.ty ∧ (Check.isBv a.ty || Check.isDecimal a.ty) = true))

private theorem ordinaryNegative {a u}
    (child : (Check.exprAt d x none).run s = .ok (a,u))
    (rest : (do
      if Check.isBv a.ty || Check.isDecimal a.ty then return { ty := a.ty }
      Check.expectTy a.ty .int x.sp
      let ov := Check.coerce a .int
      return { ty := .int, negLit := ov.lit.bind fun n => if n > 0 then some (-n) else none }
      : Check.M V).run u = .ok (v,z)) : Negative d s x v := by
  refine .inr ⟨a,u,child,?_⟩
  split at rest
  · cases rest; exact .inr ⟨rfl,by assumption⟩
  obtain ⟨_,_,ok,done⟩ := bindRun rest
  unfold Check.expectTy at ok
  split at ok
  · rename_i accepts
    cases done
    refine .inl ⟨rfl,?_⟩
    cases eq : a.ty <;> rw [eq] at accepts <;> first | rfl | contradiction
  · obtain ⟨_,_,_,rest⟩ := bindRun ok
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

theorem negativeRun
    (h : (Check.exprBodyAt (d+1) (.mk (.unary .neg x) sp) w).run s = .ok (v,z)) :
    Negative d s x v := by
  rw [Check.exprBodyAt.eq_def] at h
  simp only [_root_.Surface.Expr.k,show (UnaryOp.neg == .neg) = true from rfl,
    Bool.true_and,↓reduceIte] at h
  split at h
  · rename_i n pos
    obtain ⟨opt,_,hit,rest⟩ := bindRun h
    cases opt with
    | some t =>
      obtain ⟨sign,width,ty,_⟩ := bvWanted hit
      cases rest
      exact .inl ⟨n,sign,width,pos,ty⟩
    | none =>
      have unchanged {a : St} (probe : (Check.bvWant (-n) w sp).run s = .ok (none,a)) :
          s = a := by
        unfold Check.bvWant at probe
        split at probe
        · split at probe
          · cases probe
          · obtain ⟨_,_,_,bad⟩ := bindRun probe
            obtain ⟨_,_,failed,_⟩ := bindRun bad
            contradiction
        · cases probe; rfl
      cases unchanged hit
      obtain ⟨_,_,child,rest⟩ := bindRun rest
      exact ordinaryNegative child rest
  · obtain ⟨_,_,child,rest⟩ := bindRun h
    exact ordinaryNegative child rest

theorem negativeLayout {τ : Ty} (neg : Negative d s x v)
    (layout : Front.lay st Front.layDepth v.ty = some τ) :
    (τ = .int ∨ ∃ sign width, τ = .bv sign width) ∧
    ((∀ k, x.k ≠ .int k) → ∃ a u, (Check.exprAt d x none).run s = .ok (a,u) ∧
      Front.lay st Front.layDepth a.ty = some τ) := by
  rcases neg with ⟨n,_,_,eq,ty⟩ | ⟨a,u,run,⟨ty,integer⟩ | ⟨ty,other⟩⟩
  · exact ⟨.inr (bitsLayout layout ty),fun h => False.elim (h n eq)⟩
  · rw [ty] at layout
    have eq := (Option.some.inj (show some Ty.int = some τ from layout)).symm
    subst τ
    refine ⟨.inl rfl,fun _ => ⟨_,_,run,?_⟩⟩
    cases e : a.ty <;> rw [e] at integer <;> first | rfl | contradiction
  · rw [ty] at layout
    refine ⟨.inr ?_,fun _ => ⟨_,_,run,layout⟩⟩
    cases eq : a.ty <;> rw [eq] at other layout <;> try contradiction
    exact bitsLayout layout rfl

theorem Trace.bitLayout {y a τ text}
    (h : Trace d s (.mk (.bitVec text) sp) none v a y z)
    (layout : Front.lay st Front.layDepth y.ty = some τ) : ∃ sign width, τ = .bv sign width := by
  have run := h.body
  rw [h.resultEq] at layout
  cases d with
  | zero => rw [Check.exprBodyAt] at run; contradiction
  | succ d =>
    obtain ⟨_,_,bits⟩ := bitRun run
    exact bitsLayout layout bits

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
