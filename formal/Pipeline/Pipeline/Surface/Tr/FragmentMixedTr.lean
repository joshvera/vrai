import Pipeline.Surface.Tr.FragmentIntTr

/-! # Experimental F0019 / #248, translating nested state comparisons -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check TypedTLA CoveredBody
open BoolTree (atBool predicate_of_term)

variable {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}
  {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}

variable {xs : LocalWrites}

theorem written_no_bv (ranges : Range h.2.span ps)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none := by
  obtain ⟨hit,miss⟩ := written_types ranges ready body
  by_cases mem : ∃ k, (p,k) ∈ ps
  · obtain ⟨k,m⟩ := mem
    have eq := hit _ m
    change (NamedLt.bound h last).tyAtRec (NamedLt.bound h last).unit p = some (k.ty id) at eq
    rw [bvAt,eq]
    cases k with
    | flag | number => rfl
    | state =>
      obtain ⟨_,_,slot⟩ := scalar.layout
      have lay : Front.lay last Front.layDepth (.def_ id) = some .int :=
        Witness.Action.lay_field plain.clear slot (Front.layDepth - 3)
      simp only [TypeMark.ty,Option.bind_eq_bind,Option.bind_some,
        show (NamedLt.bound h last).st = last from (Witness.Action.context_frame true h last).1,lay]
  · have sep : ∀ w ∈ ps, p ≠ w.1 := by
      rintro ⟨q,k⟩ m rfl
      exact mem ⟨k,m⟩
    rw [bvAt,miss p inside sep]
    rfl

theorem group_no_bv {outer} (tree : GroupedFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none := by
  have loc := (ready.inputs h (.head _)).1.tail shape
  exact written_no_bv ⟨group_inside tree loc,(group_positions tree loc).1.unique⟩ ready body plain scalar inside

theorem arith_no_bv {outer} (tree : ArithFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none := by
  exact group_no_bv tree.grouped shape ready body plain scalar inside

theorem numeric_no_bv {outer} (tree : NumericFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none := by
  exact arith_no_bv tree.arith shape ready body plain scalar inside

theorem param_no_bv {outer} (tree : ParamFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none := by
  exact numeric_no_bv tree.numeric shape ready body plain scalar inside

theorem no_bv {outer} (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none :=
  param_no_bv tree.params shape ready body plain scalar inside

/-- A comparison terminates the Boolean scan. Its operand traces
may themselves omit intermediate arithmetic spans. -/
theorem group_translate (tree : GroupedFormula e ps qs xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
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
    exact group_test_translate cmp left right plain scalar input ok safe
      (List.forall_mem_cons.mp (or_self_iff.mp saved)).2 names fuel depth
  | neg _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih input.neg ok.unary
      (.inl (List.forall_mem_cons.mp (or_self_iff.mp saved)).2) names d (by omega)
    refine ⟨Tm.not t, ?_⟩
    rw [tr, no.want]; simp only [atBool term]; rfl
  | group _ _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih input.group ok.group
      (.inl (List.forall_mem_cons.mp (or_self_iff.mp saved)).2) names d (by omega)
    refine ⟨t, ?_⟩
    rw [tr, no.want]
    simp only [trBlock, term]
  | @equal l r _ _ _ _ _ _ _ _ _ ltree _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨a,b⟩ := input.split_pair (group_closed ltree)
    obtain ⟨nr,nl⟩ := List.forall_mem_append.mp names
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp (List.forall_mem_cons.mp (or_self_iff.mp saved)).2
    obtain ⟨x,lhs⟩ := il a left (.inl sl) nl (d+1) (by omega)
    obtain ⟨y,rhs⟩ := ir b right (.inl sr) nr d (by omega)
    refine ⟨Tm.eq x y, ?_⟩
    rw [tr, no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .eq l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), lhs, Bind.bind, Except.bind, atBool rhs]
    rfl
  | @conj l r _ _ _ _ _ _ _ _ _ ltree _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨a,b⟩ := input.split_pair (group_closed ltree)
    obtain ⟨nr,nl⟩ := List.forall_mem_append.mp names
    have both := saved.elim (fun r => (List.forall_mem_cons.mp r).2) (fun r => r)
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp both
    obtain ⟨x,lhs⟩ := il a left (.inr sl) nl d (by omega)
    obtain ⟨y,rhs⟩ := ir b right (.inl sr) nr d (by omega)
    refine ⟨Tm.and x y, ?_⟩
    rw [tr, no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .and l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), atBool lhs, atBool rhs]
    rfl

theorem arith_translate (tree : ArithFormula e ps qs xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨ Reads id (NamedLt.bound h last) qs)
    (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩ := by
  exact group_translate tree.grouped plain scalar input ok safe saved names fuel depth

theorem numeric_translate (tree : NumericFormula e ps qs xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨ Reads id (NamedLt.bound h last) qs)
    (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩ := by
  exact arith_translate tree.arith plain scalar input ok safe saved names fuel depth

theorem param_translate (tree : ParamFormula e ps qs xs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨ Reads id (NamedLt.bound h last) qs)
    (names : Names (NamedLt.bound h last) xs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩ := by
  exact numeric_translate tree.numeric plain scalar input ok safe saved names fuel depth

theorem translate (tree : Mixed e ps qs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨ Reads id (NamedLt.bound h last) qs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩ :=
  param_translate tree.params plain scalar input ok safe saved (by simp [Names]) fuel depth

theorem group_predicate {outer} (tree : GroupedFormula e ps qs xs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,depth⟩ := group_inputs tree shape input placed sig
  obtain ⟨t,term⟩ := group_translate tree plain scalar a (placed.tail shape)
    (fun _ => group_no_bv tree shape ready body plain scalar)
    (.inl (group_types tree shape ready body).1) (group_names tree shape ready body).1 998 (by omega)
  exact ⟨t, predicate_of_term sig shape plain arity term⟩

theorem arith_predicate {outer} (tree : ArithFormula e ps qs xs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  exact group_predicate tree.grouped ready shape body plain scalar arity

theorem numeric_predicate {outer} (tree : NumericFormula e ps qs xs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  exact arith_predicate tree.arith ready shape body plain scalar arity

theorem param_predicate {outer} (tree : ParamFormula e ps qs xs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  exact numeric_predicate tree.numeric ready shape body plain scalar arity

theorem predicate {outer} (tree : Mixed e ps qs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t :=
  param_predicate tree.params ready shape body plain scalar arity

end Pipeline.Surface.Tr.Fragment.Mixed
