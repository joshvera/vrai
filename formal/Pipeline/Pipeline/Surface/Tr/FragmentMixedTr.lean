import Pipeline.Surface.Tr.FragmentParamReads

/-! # Experimental F0019 / #248, translating nested state comparisons -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check TypedTLA CoveredBody
open BoolTree (atBool predicate_of_term)

variable {e : _root_.Surface.Expr} {ps qs : TypeWrites} {n : Nat}
  {s : Schema} {h : Header} {hs : List Header} {id : Nat} {st last : St}

variable {xs : LocalWrites}

theorem param_no_bv {outer} (tree : ParamFormula e ps qs xs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none := by
  obtain ⟨hit,miss⟩ := param_types tree shape ready body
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

theorem no_bv {outer} (tree : Mixed e ps qs n) (shape : h.2.body = .mk [] e outer)
    (ready : LoopReady s id (h :: hs) st) (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    {p} (inside : Syntax.Inside h.2.span p) : bvAt (NamedLt.bound h last) p = none :=
  param_no_bv tree.params shape ready body plain scalar inside

private theorem within {outer} (ok : Syntax.Located outer e) : Syntax.Inside outer e.sp := by
  cases e
  exact ok.span

private theorem operands {outer op l r sp}
    (ok : Syntax.Located outer (.mk (.binary op l r) sp)) :
    Syntax.Located outer l ∧ Syntax.Located outer r := by
  cases l
  cases r
  exact ⟨ok.binary.1,ok.binary.2.1⟩

private theorem recorded {r : FieldLt} {cx} (hit : Reads id cx r.marks) :
    ReceiverLt.Recorded r id cx :=
  ⟨hit _ (.tail _ (.tail _ (.tail _ (.head _)))),
   hit _ (.tail _ (.tail _ (.head _))), hit _ (.tail _ (.head _)), hit _ (.head _)⟩

/-- At a flattened node only the second list is known. A state
comparison is terminal, so its four writes remain available either way. -/
theorem param_translate (tree : ParamFormula e ps qs xs n) (plain : NamedLt.Plain last)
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
  | lt r =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+7 := ⟨fuel-7, by omega⟩
    have a := input.receiver
    obtain ⟨_,fields,_⟩ := scalar.layout
    have slot := scalar.slot (a.fields (by rw [fields]; rfl))
    have hit := or_self_iff.mp saved
    exact ⟨_, ReceiverLt.tr_lt d a plain (recorded hit) slot⟩
  | named r =>
    obtain ⟨d,rfl⟩ : ∃ d, fuel = d+7 := ⟨fuel-7, by omega⟩
    obtain ⟨absent,⟨x,ty,pos,one,same⟩,lookup⟩ := input.named ok
    obtain ⟨_,fields,_⟩ := scalar.layout
    have slot := scalar.slot (scalar_fields (r := r.toFieldLt) lookup (by rw [fields]; rfl))
    have hit := or_self_iff.mp saved
    refine ⟨_, ReceiverLt.tr_comparison d r.kind plain (recorded hit) slot ?_⟩
    have res : (NamedLt.bound h last).res r.path = .ok (.local_ r.use.text) := by
      have path : (NamedLt.bound h last).resAtRec (NamedLt.bound h last).unit r.path =
          some (.local_ r.use.text) := names _ (.head _)
      rw [Cx.res,path]; rfl
    rw [NamedLt.kind,tr,no.want]
    simp only [trPath,Bind.bind,Except.bind,res]
    simp only [NamedLt.bound,Cx.bindState,absent,one,Cx.bindVar,same,List.lookup,beq_self_eq_true]
    rfl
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
    obtain ⟨a,b⟩ := input.param_pair ltree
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
    obtain ⟨a,b⟩ := input.param_pair ltree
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

theorem translate (tree : Mixed e ps qs n) (plain : NamedLt.Plain last)
    (scalar : Scalar s id last) (input : Input s h e)
    {outer} (ok : Syntax.Located outer e)
    (safe : ∀ p, Syntax.Inside outer p → bvAt (NamedLt.bound h last) p = none)
    (saved : Reads id (NamedLt.bound h last) ps ∨ Reads id (NamedLt.bound h last) qs)
    (fuel : Nat) (depth : 3 * n ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) (NamedLt.bound h last) e = .ok ⟨.bool,t⟩ :=
  param_translate tree.params plain scalar input ok safe saved (by simp [Names]) fuel depth

theorem param_predicate {outer} (tree : ParamFormula e ps qs xs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finishParams ps xs id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨placed,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨a,depth⟩ := param_inputs tree shape input placed sig
  obtain ⟨t,term⟩ := param_translate tree plain scalar a (placed.tail shape)
    (fun _ => param_no_bv tree shape ready body plain scalar)
    (.inl (param_types tree shape ready body).1) (param_names tree shape ready body).1 998 (by omega)
  exact ⟨t, predicate_of_term sig shape plain arity term⟩

theorem predicate {outer} (tree : Mixed e ps qs n) (ready : LoopReady s id (h :: hs) st)
    (shape : h.2.body = .mk [] e outer)
    (body : Positions.BodyAt h (finish ps id h st) last)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (arity : parameterTypes id h.2 = [.def_ id]) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t :=
  param_predicate tree.params ready shape body plain scalar arity

end Pipeline.Surface.Tr.Fragment.Mixed
