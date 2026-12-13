import Pipeline.Surface.Tr.FragmentDirectCheck

/-! # Experimental F0019 / #248, integer comparisons without an outer binding -/

namespace Pipeline.Surface.Tr.Fragment.Direct
open _root_.Surface _root_.Surface.Check TypedTLA Mixed CoveredBody
open BoolTree (atBool predicate_of_term)
open Capture (at_int)

variable {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}
  {e : SExpr} {ps qs : TypeWrites} {xs : LocalWrites} {n : Nat}

theorem comparison {l r ls rs lf rf ys a b sp} {op : _root_.Surface.BinaryOp}
    (cmp : op = .lt ∨ op = .eq) (left : BlockMath.Typed s h l ls lf xs a) (right : BlockMath.Typed s h r rs rf ys b)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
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
  obtain ⟨u,v⟩ := operands ok
  obtain ⟨sl,sr⟩ := separate saved
  obtain ⟨nl,nr⟩ := separate names
  obtain ⟨y,_,rhs⟩ := right.translate plain scalar v safe (.inl sr) nr d (by omega)
  rcases cmp with rfl | rfl
  · obtain ⟨x,_,lhs⟩ := left.translate plain scalar u safe (.inl sl) nl d (by omega)
    refine ⟨Tm.lt x y,?_⟩
    rw [tr,no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .lt l r = _
    rw [trBinary]
    simp only [safe _ (within u),safe _ (within v),at_int d lhs,at_int d rhs]
    rfl
  · obtain ⟨x,_,lhs⟩ := left.translate plain scalar u safe (.inl sl) nl (d+1) (by omega)
    refine ⟨Tm.eq x y,?_⟩
    rw [tr,no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .eq l r = _
    rw [trBinary]
    simp only [safe _ (within u),safe _ (within v),lhs,Bind.bind,Except.bind,at_int d rhs]
    rfl

theorem translate (tree : Checked s h e ps qs xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨ Reads id (NamedLt.bound h last) qs)
    (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩ := by
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1]
    exact plain
  induction tree generalizing fuel with
  | lit b =>
    cases fuel with
    | zero => contradiction
    | succ =>
      refine ⟨Tm.boolLit b, ?_⟩
      rw [tr, no.want]; rfl
  | test _ cmp left right =>
    exact comparison cmp left right plain scalar ok safe
      (List.forall_mem_cons.mp (or_self_iff.mp saved)).2 names fuel depth
  | neg _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih ok.unary
      (.inl (List.forall_mem_cons.mp (or_self_iff.mp saved)).2) names d (by omega)
    refine ⟨Tm.not t, ?_⟩
    rw [tr, no.want]; simp only [atBool term]; rfl
  | group _ _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih ok.group
      (.inl (List.forall_mem_cons.mp (or_self_iff.mp saved)).2) names d (by omega)
    refine ⟨t, ?_⟩
    rw [tr, no.want]
    simp only [trBlock, term]
  | @equal l r _ _ _ _ _ _ _ _ _ ltree _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨nr,nl⟩ := List.forall_mem_append.mp names
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp (List.forall_mem_cons.mp (or_self_iff.mp saved)).2
    obtain ⟨x,lhs⟩ := il left (.inl sl) nl (d+1) (by omega)
    obtain ⟨y,rhs⟩ := ir right (.inl sr) nr d (by omega)
    refine ⟨Tm.eq x y, ?_⟩
    rw [tr, no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .eq l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), lhs, Bind.bind, Except.bind, atBool rhs]
    rfl
  | @conj l r _ _ _ _ _ _ _ _ _ ltree _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨nr,nl⟩ := List.forall_mem_append.mp names
    have both := saved.elim (fun r => (List.forall_mem_cons.mp r).2) (fun r => r)
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp both
    obtain ⟨x,lhs⟩ := il left (.inr sl) nl d (by omega)
    obtain ⟨y,rhs⟩ := ir right (.inl sr) nr d (by omega)
    refine ⟨Tm.and x y, ?_⟩
    rw [tr, no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .and l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), atBool lhs, atBool rhs]
    rfl

theorem predicate {outer} (tree : Tree e ps qs xs n) (budget : Sequential.Budget s h)
    (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨label,fields,_⟩ := scalar.layout
  obtain ⟨ok,bound⟩ := (inputs tree shape input placed sig).2 label fields
  specialize bound budget
  obtain ⟨bounds,paths⟩ := ranges tree (placed.tail shape)
  obtain ⟨t,term⟩ := translate ok plain scalar (placed.tail shape)
    (fun _ => written_no_bv bounds ready body plain scalar)
    (.inl (written_types bounds ready body).1) (written_names paths ready body).1 998 (by omega)
  exact ⟨t,predicate_of_term sig shape plain arity term⟩

end Pipeline.Surface.Tr.Fragment.Direct
