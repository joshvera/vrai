import Pipeline.Surface.Tr.FragmentTailBody

/-! # Experimental F0019 / #248, translating local arithmetic in source order -/

namespace Pipeline.Surface.Tr.Fragment.LocalTail
open _root_.Surface _root_.Surface.Check TypedTLA Mixed CoveredBody
open Capture (at_int)
open LocalRef (env variableTerm)

variable {l r e : SExpr} {w u v lf rf : Writes} {n a b : Nat} {x : String} {cx : Cx}
  {outer : Span}

/-- The expression on the left remains the minuend even if the right
was checked first or the checker omitted an intermediate write. -/
inductive Term (x : String) (cx : Cx) : SExpr → Tm .empty (env x cx) .int → Prop where
  | use (p : LocalRef) (same : p.use.text = x) : Term x cx p.name (variableTerm x cx)
  | lit (v : Int) (sp : Span) : Term x cx (.mk (.int v) sp) (.intLit v)
  | negative (v : Int) (p sp : Span) :
      Term x cx (.mk (.unary .neg (.mk (.int v) p)) sp) (.intLit (-v))
  | add {l r i j} (sp) (left : Term x cx l i) (right : Term x cx r j) :
      Term x cx (.mk (.binary .add l r) sp) (.add i j)
  | sub {l r i j} (sp) (left : Term x cx l i) (right : Term x cx r j) :
      Term x cx (.mk (.binary .sub l r) sp) (.sub i j)

inductive Comparison (x : String) (cx : Cx) : SExpr → Tm .empty (env x cx) .bool → Prop where
  | lt {l r i j} (sp) (left : Term x cx l i) (right : Term x cx r j) :
      Comparison x cx (.mk (.binary .lt l r) sp) (.lt i j)
  | eq {l r i j} (sp) (left : Term x cx l i) (right : Term x cx r j) :
      Comparison x cx (.mk (.binary .eq l r) sp) (.eq i j)

def Access (x : String) (cx : Cx) (w : Writes) := Bound x w ∧ Names cx w.names

private theorem seq (hit : Access x cx (u.thenWrite v)) : Access x cx u ∧ Access x cx v := by
  obtain ⟨a,b⟩ := List.forall_mem_append.mp hit.1
  obtain ⟨c,d⟩ := List.forall_mem_append.mp hit.2
  exact ⟨⟨b,d⟩,a,c⟩

private theorem separate (hit : Access x cx (visits l r u v)) : Access x cx u ∧ Access x cx v := by
  unfold visits at hit
  split at hit
  · exact (seq hit).symm
  · exact seq hit

/-- The lookup facts for a flattened prefix can be used for its
unflattened AST. No assumption about the relative order of paths. -/
theorem Operand.direct (tree : Operand e w lf n) {op} (same : leftChain op e = true)
    (hit : Access x cx lf) : Access x cx w := by
  cases tree with
  | use | lit | negative => contradiction
  | more => exact hit
  | pair =>
    unfold first at hit
    split at hit
    · change Access _ _ (visits _ _ _ _)
      unfold visits
      split
      · obtain ⟨a,b⟩ := seq hit
        exact ⟨List.forall_mem_append.mpr ⟨a.1,b.1⟩,List.forall_mem_append.mpr ⟨a.2,b.2⟩⟩
      · exact hit
    · exact hit

theorem Operand.translate (tree : Operand e w lf n) (plain : NamedLt.Plain cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (hit : Access x cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t, Term x cx e t ∧ tr fuel .empty (env x cx) (cx.bind x) e = .ok ⟨.int,t⟩ := by
  have no : NamedLt.Plain (cx.bind x).st := plain
  have bv : ∀ p, Syntax.Inside outer p → bvAt (cx.bind x) p = none := safe
  induction tree generalizing fuel with
  | use p =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    have same : p.use.text = x := hit.1 _ (.head _)
    exact ⟨_,.use p same,p.local_read x d plain same hit.2⟩
  | lit v sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨_,.lit _ _,?_⟩
    rw [tr,no.want]
    simp only [bv _ ok.span]
    rfl
  | negative v p sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨_,.negative _ _ _,?_⟩
    rw [tr,no.want]
    simp only [bv _ ok.span]
    rfl
  | @pair l r u v lf rf a b op sp arith single left right il ir
  | @more l r u v lf rf a b op sp arith single left right il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    have hits : Access x cx u ∧ Access x cx v := by
      first
      | exact separate (l := l) (r := r) hit
      | have lr := seq (u := lf) (v := v) hit
        exact ⟨left.direct single lr.1,lr.2⟩
    obtain ⟨j,tj,rhs⟩ := ir b hits.2 d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨i,ti,lhs⟩ := il a hits.1 d (by omega)
      refine ⟨_,.add _ ti tj,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (env x cx) (cx.bind x) .add l r = _
      rw [trBinary]
      simp only [bv _ (within a),bv _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,ti,lhs⟩ := il a hits.1 (d+1) (by omega)
      refine ⟨_,.sub _ ti tj,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (env x cx) (cx.bind x) .sub l r = _
      rw [trBinary]
      simp only [bv _ (within a),bv _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem Test.translate (test : Test x e w n) (plain : NamedLt.Plain cx.st)
    (ok : Syntax.Located outer e) (safe : ∀ p, Syntax.Inside outer p → bvAt cx p = none)
    (hit : Access x cx w) (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t, Comparison x cx e t ∧ tr fuel .empty (env x cx) (cx.bind x) e = .ok ⟨.bool,t⟩ := by
  have no : NamedLt.Plain (cx.bind x).st := plain
  have bv : ∀ p, Syntax.Inside outer p → bvAt (cx.bind x) p = none := safe
  cases test with
  | @compare l r u v lf rf a b op sp cmp left right =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := operands ok
    obtain ⟨hl,hr⟩ := separate (l := l) (r := r) (u := u) (v := v) hit
    obtain ⟨j,tj,rhs⟩ := right.translate plain b safe hr d (by omega)
    rcases cmp with rfl | ⟨rfl,_⟩
    · obtain ⟨i,ti,lhs⟩ := left.translate plain a safe hl d (by omega)
      refine ⟨_,.lt _ ti tj,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (env x cx) (cx.bind x) .lt l r = _
      rw [trBinary]
      simp only [bv _ (within a),bv _ (within b),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨i,ti,lhs⟩ := left.translate plain a safe hl (d+1) (by omega)
      refine ⟨_,.eq _ ti tj,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (env x cx) (cx.bind x) .eq l r = _
      rw [trBinary]
      simp only [bv _ (within a),bv _ (within b),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

namespace Form
variable (f : Form) {s : Schema} {h : Header} {hs : List Header} {id : Nat}
  {st last : St} {ps qs : TypeWrites} {xs : LocalWrites}

theorem block_term {t : Tm .empty (Pipeline.Model.selfTy .int) .int}
    {q : Tm .empty (env f.binder.text cx) .bool}
    (init : tr 997 .empty (Pipeline.Model.selfTy .int) cx f.value = .ok ⟨.int,t⟩)
    (tail : tr 997 .empty (env f.binder.text cx) (cx.bind f.binder.text) f.test = .ok ⟨.bool,q⟩) :
    trBlockAt 1000 .empty (Pipeline.Model.selfTy .int) cx .bool [f.binding] f.test =
      .ok (Tm.letIn (cx.name f.binder.text) t q) := by
  rw [trBlockAt,trBlock.eq_def]
  simp only [binding,trLetValue,init,Bind.bind,Except.bind,trBlock.eq_def,tail]
  rfl

theorem predicate (tree : GroupedOperand f.value ps qs xs a) (test : Test f.binder.text f.test w n)
    (shape : h.2.body = f.body) (ready : LoopReady s id (h :: hs) st)
    (body : Positions.BodyAt h (finishParams (w.types ++ ps) (w.names ++ xs) id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    let c := NamedLt.bound h last
    ∃ t q, GroupedTerm f.value t ∧ Comparison f.binder.text c f.test q ∧
      statePredFn last .int (fun _ => none) (h.2,0,headerKey h) =
        .ok (Tm.letIn (c.name f.binder.text) t q) := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,depth,small,same⟩ := f.inputs tree test shape input placed sig
  obtain ⟨loc,_,scope⟩ := f.locations shape placed
  obtain ⟨label,fields,_⟩ := scalar.layout
  specialize same label fields
  obtain ⟨ranges,paths⟩ := f.ranges tree test shape placed
  have safe := fun p => written_no_bv ranges ready body plain scalar (p := p)
  have types := (written_types ranges ready body).1
  obtain ⟨hit,names⟩ := List.forall_mem_append.mp (written_names paths ready body).1
  obtain ⟨t,ordered,init⟩ := grouped_translate tree plain scalar a loc safe
    (.inl (List.forall_mem_append.mp types).2) names 997 (by omega)
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  obtain ⟨q,order,tail⟩ := test.translate no scope safe ⟨same,hit⟩ 997 (by omega)
  have run := f.block_term init tail
  have count : h.2.selfParam.toList.length + h.2.params.length = 1 := by
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [parameterTypes, absent, empty] at arity
    · rename_i self empty
      rw [self, empty]; rfl
    · rename_i _ _ _ absent one
      rw [absent, one]; rfl
    · contradiction
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState,NamedLt.context,plain.effects]; rfl
  unfold NamedLt.context at checked
  refine ⟨t,q,ordered,order,?_⟩
  simp only [statePredFn,count,beq_self_eq_true,↓reduceIte,shape,Form.body,checked,Bind.bind,Except.bind]
  exact run

end Form
end Pipeline.Surface.Tr.Fragment.LocalTail
