import Pipeline.Surface.Tr.Preservation.SelectedBody

/-! Experimental F0019. Recover numeric evidence from #353's grouped
operands, including the flattened left spine of a sum or difference. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Builder
open _root_.Surface Mixed

variable {s : Schema} {i d k n : Nat} {key : String} {cx : Cx} {p : Span}
  {e : SExpr} {ps qs : TypeWrites} {xs : LocalWrites}

/-- The actual independent type check and span walk at this depth. -/
structure Site (s : Schema) (p : Span) (d : Nat) (e : SExpr) : Prop where
  typed : ∃ m ρ w t, expr s m d ρ false w e = some t
  visited : Syntax.Visited d e
  loc : Syntax.Located p e

theorem Site.pair {l r op sp} (input : Site s p (d+1) (.mk (.binary op l r) sp)) :
    Site s p d l ∧ Site s p d r := by
  obtain ⟨⟨_,_,_,_,hit⟩,walk,loc⟩ := input
  obtain ⟨_,_,_,_,left,right,_⟩ := Operands.sizes_of hit
  obtain ⟨a,b⟩ := operands loc
  exact ⟨⟨⟨_,_,_,_,left⟩,walk.binary.1,a⟩,⟨⟨_,_,_,_,right⟩,walk.binary.2,b⟩⟩

theorem Site.group {body sp} (input : Site s p (d+1) (.mk (.block (.mk [] e body)) sp)) :
    Site s p d e := by
  obtain ⟨⟨_,_,_,_,hit⟩,walk,loc⟩ := input
  rw [expr] at hit
  simp only [Fragment.block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨_,⟨_,sub,rfl⟩,rfl⟩ := hit
  exact ⟨⟨_,_,_,_,sub⟩,walk.tail,loc.group⟩

private def Numeric (e : SExpr) (ps qs : TypeWrites) (xs : LocalWrites) (n : Nat) : Prop :=
  ∀ {s p d i cx key k}, Site s p d e → Layout s i cx key →
    (∀ q, Syntax.Inside p q → bvAt cx q = none) →
    (Reads i cx ps ∨ (∃ op, leftChain op e = true) ∧ Reads i cx qs) →
    (∀ _ ∈ xs, False) → 3*n ≤ k → ∃ t, Number i cx key Γ d k e t

private theorem operation {l r ls rs lf rf u v a b op sp}
    (arith : op = _root_.Surface.BinaryOp.add ∨ op = .sub)
    (left : Numeric l ls lf u a) (right : Numeric r rs rf v b)
    (slots : ∀ {i cx}, (Reads i cx ps ∨ Reads i cx qs) →
      (Reads i cx ls ∨ (∃ j, leftChain j l = true) ∧ Reads i cx lf) ∧ Reads i cx rs)
    (names : (∀ _ ∈ xs, False) → (∀ _ ∈ u, False) ∧ (∀ _ ∈ v, False)) :
    Numeric (.mk (.binary op l r) sp) ps qs xs (max a b + 1) := by
  intro s p d i cx key k input layout safe seen empty fuel
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
  obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  obtain ⟨a,b⟩ := input.pair
  obtain ⟨sl,sr⟩ := slots (seen.imp_right And.right)
  obtain ⟨nl,nr⟩ := names empty
  obtain ⟨x,lhs⟩ := left a layout safe sl nl (k := k) (by omega)
  obtain ⟨y,rhs⟩ := right b layout safe (.inl sr) nr (k := k) (by omega)
  have vl := safe _ (within a.loc)
  have vr := safe _ (within b.loc)
  rcases arith with rfl | rfl
  · exact ⟨_,.op sp true lhs rhs vl vr⟩
  · exact ⟨_,.op sp false lhs rhs vl vr⟩

private theorem arithmetic (tree : ArithOperand e ps qs xs n) : Numeric e ps qs xs n := by
  induction tree with
  | lit v sp =>
    intro s p d i cx key k input layout safe seen empty fuel
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    exact ⟨_,.lit v (safe _ input.loc.span)⟩
  | negative v base sp =>
    intro s p d i cx key k input layout safe seen empty fuel
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.unary.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨_,_,_,_,hit⟩ := input.typed
    rw [expr] at hit
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp hit
    have fits : i64 v = true := by
      unfold guard at ok
      split at ok
      · rename_i h; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
      · contradiction
    exact ⟨_,.negative v fits (safe _ input.loc.span)⟩
  | field ref base x sp =>
    intro s p d i cx key k input layout safe seen empty fuel
    cases ref with
    | named => exact (empty _ (.head _)).elim
    | receiver =>
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
      obtain ⟨k,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
      obtain ⟨_,_,_,_,hit⟩ := input.typed
      rw [expr] at hit
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
      obtain ⟨_,sub,_,_,_,field,_⟩ := hit
      rw [layout.fields,List.lookup_cons] at field
      split at field
      · rename_i name
        cases d with
        | zero => contradiction
        | succ =>
          rcases seen with saved | ⟨⟨_,bad⟩,_⟩
          · exact ⟨_,.field x (beq_iff_eq.mp name) rfl (saved _ (.tail _ (.head _)))⟩
          · contradiction
      · contradiction
  | pair _ op _ _ _ il ir =>
    refine operation op il ir ?_ (fun h => Mixed.separate h)
    intro _ _ h
    exact (pair_reads h).imp_left Or.inl
  | @more l r _ _ _ _ _ _ _ _ op _ arith same _ _ il ir =>
    refine operation arith il ir ?_ (fun h => (List.forall_mem_append.mp h).symm)
    intro _ _ h
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp
      (h.elim (fun ok => (List.forall_mem_cons.mp ok).2) (fun x => x))
    exact ⟨.inr ⟨⟨op,same⟩,sl⟩,sr⟩

private theorem grouped (tree : GroupedOperand e ps qs xs n) : Numeric e ps qs xs n := by
  induction tree with
  | plain tree => exact arithmetic tree
  | group sp body _ ih =>
    intro s p d i cx key k input layout safe seen empty fuel
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt input.visited.pos)
    obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    rcases seen with saved | ⟨⟨_,bad⟩,_⟩
    · obtain ⟨_,arg⟩ := ih input.group layout safe (.inl (List.forall_mem_cons.mp saved).2)
        empty (k := k) (by omega)
      exact ⟨_,.group sp body arg⟩
    · contradiction
  | pair _ op _ _ _ il ir =>
    refine operation op il ir ?_ (fun h => Mixed.separate h)
    intro _ _ h
    exact (pair_reads h).imp_left Or.inl
  | @more l r _ _ _ _ _ _ _ _ op _ arith same _ _ il ir =>
    refine operation arith il ir ?_ (fun h => (List.forall_mem_append.mp h).symm)
    intro _ _ h
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp
      (h.elim (fun ok => (List.forall_mem_cons.mp ok).2) (fun x => x))
    exact ⟨.inr ⟨⟨op,same⟩,sl⟩,sr⟩

theorem number_of_grouped (tree : GroupedOperand e ps qs xs n)
    (input : Site s p d e) (layout : Layout s i cx key)
    (safe : ∀ q, Syntax.Inside p q → bvAt cx q = none) (seen : Reads i cx ps)
    (empty : ∀ _ ∈ xs, False) (fuel : 3*n ≤ k) :
    ∃ t, Number i cx key Γ d k e t :=
  grouped tree input layout safe (.inl seen) empty fuel

end Pipeline.Surface.Tr.Fragment.Preservation.Builder
