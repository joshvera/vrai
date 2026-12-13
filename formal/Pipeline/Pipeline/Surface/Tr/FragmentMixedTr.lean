import Pipeline.Surface.Tr.FragmentMixedReads

/-! # Experimental F0019 / #248, translating nested receiver comparisons -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check TypedTLA CoveredBody
open BoolTree (atBool predicate_of_term)

variable {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}
  {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}

theorem no_bv {outer} (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none := by
  obtain ⟨hit,miss⟩ := tree.reads shape ready body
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

private theorem within {outer} (ok : Syntax.Located outer e) : Syntax.Inside outer e.sp := by
  cases e
  exact ok.span

private theorem operands {outer op l r sp}
    (ok : Syntax.Located outer (.mk (.binary op l r) sp)) :
    Syntax.Located outer l ∧ Syntax.Located outer r := by
  cases l
  cases r
  exact ⟨ok.binary.1,ok.binary.2.1⟩

/-- At a flattened node only the second list is known. A receiver
comparison is terminal, so its four writes remain available either way. -/
theorem translate (tree : Mixed e ps qs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨ Reads id (NamedLt.bound h last) qs)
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
  | lt r =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+7 := ⟨fuel-7, by omega⟩
    have a := input.receiver
    obtain ⟨_,fields,_⟩ := scalar.layout
    have slot := scalar.slot (a.fields (by rw [fields]; rfl))
    have hit := or_self_iff.mp saved
    have entries : ReceiverLt.Recorded r id (NamedLt.bound h last) :=
      ⟨hit _ (.tail _ (.tail _ (.tail _ (.head _)))),
       hit _ (.tail _ (.tail _ (.head _))), hit _ (.tail _ (.head _)), hit _ (.head _)⟩
    exact ⟨_, ReceiverLt.tr_lt d a plain entries slot⟩
  | neg _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih input.neg ok.unary
      (.inl (List.forall_mem_cons.mp (or_self_iff.mp saved)).2) d (by omega)
    refine ⟨Tm.not t, ?_⟩
    rw [tr, no.want]; simp only [atBool term]; rfl
  | group _ _ _ ih =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+2 := ⟨fuel-2, by omega⟩
    obtain ⟨t,term⟩ := ih input.group ok.group
      (.inl (List.forall_mem_cons.mp (or_self_iff.mp saved)).2) d (by omega)
    refine ⟨t, ?_⟩
    rw [tr, no.want]
    simp only [trBlock, term]
  | @equal l r _ _ _ _ _ _ _ ltree _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨a,b⟩ := input.pair ltree
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp (List.forall_mem_cons.mp (or_self_iff.mp saved)).2
    obtain ⟨x,lhs⟩ := il a left (.inl sl) (d+1) (by omega)
    obtain ⟨y,rhs⟩ := ir b right (.inl sr) d (by omega)
    refine ⟨Tm.eq x y, ?_⟩
    rw [tr, no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .eq l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), lhs, Bind.bind, Except.bind, atBool rhs]
    rfl
  | @conj l r _ _ _ _ _ _ _ ltree _ il ir =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+3 := ⟨fuel-3, by omega⟩
    obtain ⟨left,right⟩ := operands ok
    obtain ⟨a,b⟩ := input.pair ltree
    have both := saved.elim (fun r => (List.forall_mem_cons.mp r).2) (fun r => r)
    obtain ⟨sr,sl⟩ := List.forall_mem_append.mp both
    obtain ⟨x,lhs⟩ := il a left (.inr sl) d (by omega)
    obtain ⟨y,rhs⟩ := ir b right (.inl sr) d (by omega)
    refine ⟨Tm.and x y, ?_⟩
    rw [tr, no.want]
    change trBinary (d+2) .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) .and l r = _
    rw [trBinary]
    simp only [safe _ (within left), safe _ (within right), atBool lhs, atBool rhs]
    rfl

theorem predicate {outer} (tree : Mixed e ps qs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,depth⟩ := tree.inputs shape input placed sig
  obtain ⟨t,term⟩ := tree.translate plain scalar a (placed.tail shape)
    (fun _ => tree.no_bv shape ready body plain scalar)
    (.inl (tree.reads shape ready body).1) 998 (by omega)
  exact ⟨t, predicate_of_term sig shape plain arity term⟩

end Pipeline.Surface.Tr.Fragment.Mixed
