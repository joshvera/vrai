import Pipeline.Surface.Tr.FragmentParamReads
import Pipeline.Surface.Tr.FoldOverflow

/-! # Experimental F0019 / #248, reading integer operands in source order -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check TypedTLA CoveredBody
open Capture (selfTerm at_int)

variable {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}
  {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}

variable {xs : LocalWrites}

theorem within {outer} (ok : Syntax.Located outer e) : Syntax.Inside outer e.sp := by
  cases e
  exact ok.span

theorem operands {outer op l r sp}
    (ok : Syntax.Located outer (.mk (.binary op l r) sp)) :
    Syntax.Located outer l ∧ Syntax.Located outer r := by
  cases l
  cases r
  exact ⟨ok.binary.1,ok.binary.2.1⟩

theorem separate {α : Type} {p : α → Prop} {l r : SExpr} {a b}
    (both : ∀ w ∈ orderedPair l r a b, p w) :
    (∀ w ∈ a, p w) ∧ (∀ w ∈ b, p w) := by
  unfold orderedPair at both
  split at both
  · exact List.forall_mem_append.mp both
  · exact (List.forall_mem_append.mp both).symm

private theorem base_term {ref : FieldCopy.Base} (valid : BaseOK h ref)
    (plain : NamedLt.Plain (NamedLt.bound h last).st) (names : Names (NamedLt.bound h last) ref.paths)
    (d : Nat) (base : Span) :
    tr (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) (.mk ref.kind base) =
      .ok ⟨.int,selfTerm⟩ := by
  cases ref with
  | receiver =>
    obtain ⟨_,present⟩ := Option.isSome_iff_exists.mp valid
    rw [FieldCopy.Base.kind,tr,plain.want]
    simp only [NamedLt.bound,Cx.bindState,present]
    rfl
  | named use path =>
    obtain ⟨absent,x,ty,pos,one,same⟩ := valid
    have res : (NamedLt.bound h last).res path = .ok (.local_ use.text) := by
      have hit : (NamedLt.bound h last).resAtRec (NamedLt.bound h last).unit path =
          some (.local_ use.text) := names _ (.head _)
      rw [Cx.res,hit]; rfl
    rw [FieldCopy.Base.kind,tr,plain.want]
    simp only [trPath,Bind.bind,Except.bind,res]
    simp only [NamedLt.bound,Cx.bindState,absent,one,Cx.bindVar,same,List.lookup,beq_self_eq_true]
    rfl

/-- The source tree determines the order of every arithmetic node,
independently of the checker's visit order and omitted span writes. -/
inductive OperandTerm : _root_.Surface.Expr → Tm .empty (Pipeline.Model.selfTy .int) .int → Prop where
  | lit (v sp) : OperandTerm (.mk (.int v) sp) (.intLit v)
  | negative (v p sp) : OperandTerm (.mk (.unary .neg (.mk (.int v) p)) sp) (negIntLit v)
  | field (ref : FieldCopy.Base) (p f sp) :
      OperandTerm (.mk (.field (.mk ref.kind p) f) sp) selfTerm
  | add {l r x y} (sp) (a : OperandTerm l x) (b : OperandTerm r y) :
      OperandTerm (.mk (.binary .add l r) sp) (.add x y)
  | sub {l r x y} (sp) (a : OperandTerm l x) (b : OperandTerm r y) :
      OperandTerm (.mk (.binary .sub l r) sp) (.sub x y)

theorem pair_reads {cx id sp op l r ls rs}
    (saved : Reads id cx ((sp,.number)::orderedPair l r ls rs) ∨ Reads id cx (firstMarks op l r ls rs)) :
    Reads id cx ls ∧ Reads id cx rs := by
  rcases saved with all | flat
  · exact separate (List.forall_mem_cons.mp all).2
  · unfold firstMarks at flat
    split at flat
    · exact (List.forall_mem_append.mp flat).symm
    · exact separate flat

/-- Recover the operands in source order even when pairAt reversed
their visits. Subtraction uses tr on the left and trAt on the right. -/
theorem operand_translate (tree : ArithOperand e ps qs xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨
      (∃ op, leftChain op e = true) ∧ Reads id (NamedLt.bound h last) qs)
    (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .int, OperandTerm e t ∧
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.int,t⟩ := by
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have no : NamedLt.Plain (NamedLt.bound h last).st := state.symm ▸ plain
  induction tree generalizing fuel with
  | lit v sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨Tm.intLit v,.lit _ _,?_⟩
    rw [tr,no.want]
    simp only [safe _ ok.span]
    rfl
  | negative v p sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨negIntLit v,.negative _ _ _,?_⟩
    rw [tr,no.want]
    simp only [safe _ ok.span]
    rfl
  | field ref base f sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
    obtain ⟨valid,slot⟩ := input.field ok scalar
    have layout : Witness.Action.FieldLayout id (NamedLt.bound h last) s.state f.text :=
      ⟨no,by rw [state]; exact slot⟩
    obtain saved | ⟨⟨_,bad⟩,_⟩ := saved
    · exact ⟨_,.field ref _ _ _,Witness.Action.project_field (d+2) sp layout rfl
        (saved _ (.tail _ (.head _))) (base_term valid no names d base)⟩
    · contradiction
  | @pair l r ls rs lf rf xs ys a b op sp arith single left right il ir
  | @more l r ls rs lf rf xs ys a b op sp arith single left right il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := input.split_pair (operand_closed left)
    obtain ⟨u,v⟩ := operands ok
    have splitReads :
        (Reads id (NamedLt.bound h last) ls ∨
          (∃ k, leftChain k l = true) ∧ Reads id (NamedLt.bound h last) lf) ∧
        Reads id (NamedLt.bound h last) rs := by
      have hit := saved.imp_right And.right
      first
      | obtain ⟨sl,sr⟩ := pair_reads hit
        exact ⟨.inl sl,sr⟩
      | obtain ⟨sr,sl⟩ := List.forall_mem_append.mp
          (hit.elim (fun ok => (List.forall_mem_cons.mp ok).2) (fun x => x))
        exact ⟨.inr ⟨⟨op,single⟩,sl⟩,sr⟩
    have locals : Names (NamedLt.bound h last) xs ∧ Names (NamedLt.bound h last) ys := by
      first | exact separate names | exact (List.forall_mem_append.mp names).symm
    obtain ⟨y,ty,rhs⟩ := ir b v (.inl splitReads.2) locals.2 d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨x,tx,lhs⟩ := il a u splitReads.1 locals.1 d (by omega)
      refine ⟨Tm.add x y,.add _ tx ty,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .add l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨x,tx,lhs⟩ := il a u splitReads.1 locals.1 (d+1) (by omega)
      refine ⟨Tm.sub x y,.sub _ tx ty,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .sub l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem int_translate (tree : IntOperand e ps xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps) (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .int,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.int,t⟩ := by
  obtain ⟨_,a⟩ := tree.arith
  obtain ⟨t,_,ok⟩ := operand_translate a plain scalar input ok safe (.inl saved) names fuel depth
  exact ⟨t,ok⟩

/-- A block retains its tail term without merging the arithmetic
on either side of the scope boundary. -/
inductive GroupedTerm : _root_.Surface.Expr → Tm .empty (Pipeline.Model.selfTy .int) .int → Prop where
  | plain {e t} (old : OperandTerm e t) : GroupedTerm e t
  | group {e t} (sp outer : Span) (child : GroupedTerm e t) :
      GroupedTerm (.mk (.block (.mk [] e outer)) sp) t
  | add {l r x y} (sp) (a : GroupedTerm l x) (b : GroupedTerm r y) :
      GroupedTerm (.mk (.binary .add l r) sp) (.add x y)
  | sub {l r x y} (sp) (a : GroupedTerm l x) (b : GroupedTerm r y) :
      GroupedTerm (.mk (.binary .sub l r) sp) (.sub x y)

theorem grouped_translate (tree : GroupedOperand e ps qs xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨
      (∃ op, leftChain op e = true) ∧ Reads id (NamedLt.bound h last) qs)
    (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .int, GroupedTerm e t ∧
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.int,t⟩ := by
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have no : NamedLt.Plain (NamedLt.bound h last).st := state.symm ▸ plain
  induction tree generalizing fuel with
  | plain a =>
    obtain ⟨t,ordered,run⟩ := operand_translate a plain scalar input ok safe saved names fuel depth
    exact ⟨t,.plain ordered,run⟩
  | group sp outer child ih =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+2 := ⟨fuel-2,by omega⟩
    obtain hit | ⟨⟨_,bad⟩,_⟩ := saved
    · obtain ⟨t,ordered,run⟩ := ih input.group ok.group
        (.inl (List.forall_mem_cons.mp hit).2) names d (by omega)
      refine ⟨t,.group sp outer ordered,?_⟩
      rw [tr,no.want]
      simp only [trBlock,run]
    · contradiction
  | @pair l r ls rs lf rf xs ys a b op sp arith single left right il ir
  | @more l r ls rs lf rf xs ys a b op sp arith single left right il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := input.split_pair (grouped_closed left)
    obtain ⟨u,v⟩ := operands ok
    have splitReads :
        (Reads id (NamedLt.bound h last) ls ∨
          (∃ k, leftChain k l = true) ∧ Reads id (NamedLt.bound h last) lf) ∧
        Reads id (NamedLt.bound h last) rs := by
      have hit := saved.imp_right And.right
      first
      | obtain ⟨sl,sr⟩ := pair_reads hit
        exact ⟨.inl sl,sr⟩
      | obtain ⟨sr,sl⟩ := List.forall_mem_append.mp
          (hit.elim (fun ok => (List.forall_mem_cons.mp ok).2) (fun x => x))
        exact ⟨.inr ⟨⟨op,single⟩,sl⟩,sr⟩
    have locals : Names (NamedLt.bound h last) xs ∧ Names (NamedLt.bound h last) ys := by
      first | exact separate names | exact (List.forall_mem_append.mp names).symm
    obtain ⟨y,ty,rhs⟩ := ir b v (.inl splitReads.2) locals.2 d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨x,tx,lhs⟩ := il a u splitReads.1 locals.1 d (by omega)
      refine ⟨Tm.add x y,.add _ tx ty,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .add l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨x,tx,lhs⟩ := il a u splitReads.1 locals.1 (d+1) (by omega)
      refine ⟨Tm.sub x y,.sub _ tx ty,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .sub l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

theorem group_test_translate {l r ls rs lf rf ys a b sp} {op : _root_.Surface.BinaryOp}
    (cmp : op = .lt ∨ op = .eq) (left : GroupedOperand l ls lf xs a) (right : GroupedOperand r rs rf ys b)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (input : Input s h (.mk (.binary op l r) sp))
    {outer} (ok : Syntax.Located outer (.mk (.binary op l r) sp))
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) (orderedPair l r ls rs))
    (names : Names (NamedLt.bound h last) (orderedPair l r xs ys))
    (fuel : Nat) (depth : 3 * (max a b + 1) ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last)
        (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have no : NamedLt.Plain (NamedLt.bound h last).st := state.symm ▸ plain
  obtain ⟨i,j⟩ := input.split_pair (grouped_closed left)
  obtain ⟨u,v⟩ := operands ok
  obtain ⟨sl,sr⟩ := separate saved
  obtain ⟨nl,nr⟩ := separate names
  obtain ⟨y,_,rhs⟩ := grouped_translate right plain scalar j v safe (.inl sr) nr d (by omega)
  rcases cmp with rfl | rfl
  · obtain ⟨x,_,lhs⟩ := grouped_translate left plain scalar i u safe (.inl sl) nl d (by omega)
    refine ⟨Tm.lt x y,?_⟩
    rw [tr,no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .lt l r = _
    rw [trBinary]
    simp only [safe _ (within u),safe _ (within v),at_int d lhs,at_int d rhs]
    rfl
  · obtain ⟨x,_,lhs⟩ := grouped_translate left plain scalar i u safe (.inl sl) nl (d+1) (by omega)
    refine ⟨Tm.eq x y,?_⟩
    rw [tr,no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .eq l r = _
    rw [trBinary]
    simp only [safe _ (within u),safe _ (within v),lhs,Bind.bind,Except.bind,at_int d rhs]
    rfl

theorem arith_test_translate {l r ls rs lf rf ys a b sp} {op : _root_.Surface.BinaryOp}
    (cmp : op = .lt ∨ op = .eq) (left : ArithOperand l ls lf xs a) (right : ArithOperand r rs rf ys b)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (input : Input s h (.mk (.binary op l r) sp))
    {outer} (ok : Syntax.Located outer (.mk (.binary op l r) sp))
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) (orderedPair l r ls rs))
    (names : Names (NamedLt.bound h last) (orderedPair l r xs ys))
    (fuel : Nat) (depth : 3 * (max a b + 1) ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last)
        (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  exact group_test_translate cmp (.plain left) (.plain right) plain scalar input ok safe saved names fuel depth

theorem test_translate {l r ls rs ys a b sp} {op : _root_.Surface.BinaryOp}
    (cmp : op = .lt ∨ op = .eq) (left : IntOperand l ls xs a) (right : IntOperand r rs ys b)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (input : Input s h (.mk (.binary op l r) sp))
    {outer} (ok : Syntax.Located outer (.mk (.binary op l r) sp))
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) (orderedPair l r ls rs))
    (names : Names (NamedLt.bound h last) (orderedPair l r xs ys))
    (fuel : Nat) (depth : 3 * (max a b + 1) ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last)
        (.mk (.binary op l r) sp) = .ok ⟨.bool,t⟩ := by
  obtain ⟨_,a⟩ := left.arith
  obtain ⟨_,b⟩ := right.arith
  exact arith_test_translate cmp a b plain scalar input ok safe saved names fuel depth

end Pipeline.Surface.Tr.Fragment.Mixed
