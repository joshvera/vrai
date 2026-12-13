import Pipeline.Surface.Tr.FragmentParamReads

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

private theorem separate {α : Type} {p : α → Prop} {l r : SExpr} {a b}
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

/-- Recover the operands in source order even when pairAt reversed
their visits. Subtraction uses tr on the left and trAt on the right. -/
theorem int_translate (tree : IntOperand e ps xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps) (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .int,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.int,t⟩ := by
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have no : NamedLt.Plain (NamedLt.bound h last).st := state.symm ▸ plain
  induction tree generalizing fuel with
  | lit v sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨Tm.intLit v,?_⟩
    rw [tr,no.want]
    simp only [safe _ ok.span]
    rfl
  | negative v p sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    refine ⟨Tm.intLit (-v),?_⟩
    rw [tr,no.want]
    simp only [safe _ ok.span]
    rfl
  | field ref base f sp =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+4 := ⟨fuel-4,by omega⟩
    obtain ⟨valid,slot⟩ := input.field ok scalar
    have layout : Witness.Action.FieldLayout id (NamedLt.bound h last) s.state f.text :=
      ⟨no,by rw [state]; exact slot⟩
    exact ⟨_,Witness.Action.project_field (d+2) sp layout rfl
      (saved _ (.tail _ (.head _))) (base_term valid no names d base)⟩
  | @arithPair l r _ _ _ _ _ _ _ sp arith _ left _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
    obtain ⟨a,b⟩ := input.split_pair (int_closed left)
    obtain ⟨u,v⟩ := operands ok
    obtain ⟨sl,sr⟩ := separate (List.forall_mem_cons.mp saved).2
    obtain ⟨nl,nr⟩ := separate names
    obtain ⟨y,rhs⟩ := ir b v sr nr d (by omega)
    rcases arith with rfl | rfl
    · obtain ⟨x,lhs⟩ := il a u sl nl d (by omega)
      refine ⟨Tm.add x y,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .add l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),at_int d lhs,at_int d rhs]
      rfl
    · obtain ⟨x,lhs⟩ := il a u sl nl (d+1) (by omega)
      refine ⟨Tm.sub x y,?_⟩
      rw [tr,no.want]
      change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .sub l r = _
      rw [trBinary]
      simp only [safe _ (within u),safe _ (within v),lhs,Bind.bind,Except.bind,at_int d rhs]
      rfl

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
  obtain ⟨d,rfl⟩ : ∃ j, fuel = j+3 := ⟨fuel-3,by omega⟩
  have state : (NamedLt.bound h last).st = last := (Witness.Action.context_frame true h last).1
  have no : NamedLt.Plain (NamedLt.bound h last).st := state.symm ▸ plain
  obtain ⟨i,j⟩ := input.split_pair (int_closed left)
  obtain ⟨u,v⟩ := operands ok
  obtain ⟨sl,sr⟩ := separate saved
  obtain ⟨nl,nr⟩ := separate names
  obtain ⟨y,rhs⟩ := int_translate right plain scalar j v safe sr nr d (by omega)
  rcases cmp with rfl | rfl
  · obtain ⟨x,lhs⟩ := int_translate left plain scalar i u safe sl nl d (by omega)
    refine ⟨Tm.lt x y,?_⟩
    rw [tr,no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .lt l r = _
    rw [trBinary]
    simp only [safe _ (within u),safe _ (within v),at_int d lhs,at_int d rhs]
    rfl
  · obtain ⟨x,lhs⟩ := int_translate left plain scalar i u safe sl nl (d+1) (by omega)
    refine ⟨Tm.eq x y,?_⟩
    rw [tr,no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .eq l r = _
    rw [trBinary]
    simp only [safe _ (within u),safe _ (within v),lhs,Bind.bind,Except.bind,at_int d rhs]
    rfl

end Pipeline.Surface.Tr.Fragment.Mixed
