import Pipeline.Surface.Tr.FragmentTypes

/-! # Experimental F0019 / #248, scalar field lookup

The table invariant below concerns the names and indices stored by the
declaration pass. The field loop is checked against the allocated table
for every valid source. No successful checker call is assumed.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem defined (st : St) (x : Ident) (id d : Nat)
    (hit : st.names.get? x.text = some (.def_ id)) :
    (typeNamedAt (d + 1) x.text x).run st = .ok (.def_ id, st) := by
  rw [typeNamedAt]
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
  rw [steps, List.range'_succ, List.forIn_cons]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
    pure_bind, hit, List.foldl_nil, List.contains_nil, Bool.not_false, ↓reduceIte]
  rw [List.filter_eq_self.mpr (by simp)]
  rfl

structure PlainScope (st : St) : Prop where
  cur : st.cur = 0
  root : st.units[0]!.pre = ""
  subs : st.tySubst = []
  structs : st.genericStructs = {}
  types : st.genericTypes = {}

theorem named_type (st : St) (scope : PlainScope st) (x : Ident) (p t : Span) (id : Nat)
    (hit : st.names.get? x.text = some (.def_ id))
    (notSelf : x.text ≠ "Self") (notBV : bvType? x.text = none)
    (other : x.text ∉ builtinTypes) :
    (Check.ty (.mk (.path ⟨[x], p⟩ []) t)).run st = .ok (.def_ id, st) := by
  have lookup : (namedTypeAt 99999 x).run st = .ok (.def_ id, st) := by
    rw [namedTypeAt]
    simp [q, Check.unit, StateT.run_bind, scope.cur, scope.root]
    exact defined st x id _ hit
  unfold Check.ty
  rw [show checkDepth = 99999 + 1 from rfl, tyAt]
  dsimp only
  by_cases result : x.text = "Result"
  · -- The checker only uses the builtin Result when the name is unclaimed.
    have declared : st.names.contains "Result" = true := by
      rw [Std.HashMap.get?_eq_getElem?, result] at hit
      simp [Std.HashMap.contains_eq_isSome_getElem?, hit]
    simp [scopedPath, scopedPath.go, List.head!, StateT.run_bind, scope.cur, scope.root,
      scope.subs, scope.structs, scope.types, result, bvType?, declared]
    exact lookup
  simp [scopedPath, scopedPath.go, List.head!, StateT.run_bind, scope.cur, scope.root,
    scope.subs, scope.structs, scope.types, notSelf, notBV, beq_eq_false_iff_ne.mpr result]
  split <;> simp_all [builtinTypes]

theorem bool_type (st : St) (scope : PlainScope st) (sp p t : Span) :
    (Check.ty (.mk (.path ⟨[⟨"Bool", sp⟩], p⟩ []) t)).run st = .ok (.bool, st) := by
  unfold Check.ty
  rw [show checkDepth = 99999 + 1 from rfl, tyAt]
  dsimp only
  simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, scope.cur,
    scope.root, scope.subs, scope.structs, scope.types]
  rfl

theorem int_type (st : St) (scope : PlainScope st) (sp p t : Span) :
    (Check.ty (.mk (.path ⟨[⟨"Int", sp⟩], p⟩ []) t)).run st = .ok (.int, st) := by
  unfold Check.ty
  rw [show checkDepth = 99999 + 1 from rfl, tyAt]
  dsimp only
  simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, scope.cur,
    scope.root, scope.subs, scope.structs, scope.types]
  rfl

inductive FieldType (st : St) : _root_.Surface.TypeExpr → Check.Ty → Prop where
  | bool (sp p t : Span) : FieldType st (.mk (.path ⟨[⟨"Bool", sp⟩], p⟩ []) t) .bool
  | int (sp p t : Span) : FieldType st (.mk (.path ⟨[⟨"Int", sp⟩], p⟩ []) t) .int
  | named (x : Ident) (p t : Span) (id : Nat)
      (hit : st.names.get? x.text = some (.def_ id)) (notSelf : x.text ≠ "Self")
      (notBV : bvType? x.text = none) (other : x.text ∉ builtinTypes) :
      FieldType st (.mk (.path ⟨[x], p⟩ []) t) (.def_ id)

private theorem field_type {st : St} (scope : PlainScope st) {te t}
    (h : FieldType st te t) : (Check.ty te).run st = .ok (t, st) := by
  cases h with
  | bool => apply bool_type st scope
  | int => apply int_type st scope
  | named x p t id hit notSelf notBV other =>
    exact named_type st scope x p t id hit notSelf notBV other

/-- The entire list with the same names, order and resolved types. -/
inductive Fields (st : St) : List _root_.Surface.FieldDecl → List Check.Field → Prop where
  | nil : Fields st [] []
  | cons {d ds t ts} : FieldType st d.ty t → Fields st ds ts →
      Fields st (d :: ds) (⟨d.name.text, t⟩ :: ts)

private theorem field_loop {st : St} {ds : List _root_.Surface.FieldDecl}
    (nd : (ds.map (·.name.text)).Nodup) (types : ∀ d ∈ ds, ∃ t, FieldType st d.ty t)
    (step : _root_.Surface.FieldDecl → List Check.Field → Check.M (ForInStep (List Check.Field)))
    (act : ∀ d ts t, d.name.text ∉ ts.map Check.Field.name → FieldType st d.ty t →
      (step d ts).run st = .ok (.yield (ts ++ [⟨d.name.text, t⟩]), st))
    (out : List Check.Field) (fresh : ∀ d ∈ ds, d.name.text ∉ out.map Check.Field.name) :
    ∃ fs, (forIn ds out step).run st = .ok (out ++ fs, st) ∧
      Fields st ds fs := by
  induction ds generalizing out with
  | nil => exact ⟨[], by simp; rfl, .nil⟩
  | cons d ds ih =>
    obtain ⟨⟨t, ht⟩, rest⟩ := List.forall_mem_cons.mp types
    obtain ⟨hd, fresh⟩ := List.forall_mem_cons.mp fresh
    simp only [List.map_cons, List.nodup_cons] at nd
    have next : ∀ a ∈ ds, a.name.text ∉ (out ++ [Check.Field.mk d.name.text t]).map Check.Field.name := by
      intro a ha
      have ne : a.name.text ≠ d.name.text := fun h => nd.1 (List.mem_map.mpr ⟨a, ha, h⟩)
      simp [fresh a ha, ne]
    obtain ⟨fs, run, ok⟩ := ih nd.2 rest _ next
    refine ⟨_ :: fs, ?_, .cons ht ok⟩
    rw [List.forIn_cons, StateT.run_bind, act _ _ _ hd ht]
    rw [List.append_assoc, List.singleton_append] at run
    exact run

/-- Under the table invariant, the checker's field loop cannot reject
a field, reorder fields, or change the declaration state. -/
theorem check_fields {st : St} (scope : PlainScope st) {ds : List _root_.Surface.FieldDecl}
    (nd : (ds.map (·.name.text)).Nodup) (types : ∀ d ∈ ds, ∃ t, FieldType st d.ty t) :
    ∃ fs, (Check.fields ds).run st = .ok (fs, st) ∧ Fields st ds fs := by
  unfold Check.fields
  rw [StateT.run_bind]
  generalize stepEq : (fun (d : _root_.Surface.FieldDecl) (out : List Check.Field) => _) = step

  have act : ∀ d ts t, d.name.text ∉ ts.map Check.Field.name → FieldType st d.ty t →
      (step d ts).run st = .ok (.yield (ts ++ [⟨d.name.text, t⟩]), st) := by
    intro d ts t fresh h
    have no : (ts.any fun x => x.name == d.name.text) ≠ true := by
      simp [List.any_eq_true]
      exact fun x hx eq => fresh (List.mem_map.mpr ⟨_, hx, eq⟩)
    rw [← stepEq]
    dsimp only
    rw [ite_eq_right no, StateT.run_bind, field_type scope h]
    rfl
  obtain ⟨fs, run, ok⟩ := field_loop nd types step act [] (by simp)
  refine ⟨fs, ?_, ok⟩
  rw [run]
  rfl

theorem no_bv (x : String) (h : fixedWidth x = false) :
    bvType? x = none := by
  unfold fixedWidth at h
  unfold bvType?
  split <;> simp_all

private theorem scalar_field {st : St} {s : Schema} {te : _root_.Surface.TypeExpr}
    {t : SortTy} (h : s.resolve false te = some t) (scalar : t ≠ .state)
    (names : ∀ x, (s.enums.lookup x).isSome →
      x ∉ builtinTypes ∧ ∃ i, st.names.get? x = some (.def_ i)) :
    ∃ ty, FieldType st te ty := by
  unfold Schema.resolve at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  unfold typeName at hx
  split at hx <;> try contradiction
  rename_i p sp
  cases p with
  | mk segs loc =>
    simp only [one, Option.bind_eq_bind] at hx
    split at hx <;> try contradiction
    rename_i id
    obtain ⟨_, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    cases hx
    cases id with
    | mk x pos =>
      dsimp only at h
      split at h
      · exact ⟨_, .int ..⟩
      · exact ⟨_, .bool ..⟩
      · simp [guard, failure] at h
      · rename_i other
        simp [guard, failure] at h
        split at h <;> try contradiction
        rename_i width
        simp only [Option.bind_some] at h
        split at h
        · exact False.elim (scalar (Option.some.inj h.symm))
        split at h <;> try contradiction
        rename_i enumName
        obtain ⟨builtin, i, hit⟩ := names x enumName
        exact ⟨_, .named _ _ _ i hit other (no_bv x width) builtin⟩

private theorem allocated_scope (xs : List _root_.Surface.Item) (st : St) (h : PlainScope st) :
    PlainScope (xs.foldl allocateItem st) := by
  induction xs generalizing st with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    cases x <;> exact ⟨h.cur, h.root, h.subs, h.structs, h.types⟩

/-- The actual allocated name table suffices for the field loop. This
checks the loop in isolation. Lifting it through preceding variant
definitions in the ordered traversal of defineTypes remains separate. -/
theorem allocated_fields {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
      let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
      let initial : St := { units, model, record := true }
      let st := f.ast.items.foldl allocateItem initial
      (do
        Check.declareTypes
        Check.declareConsts false
        Check.checkGivens : Check.M Unit).run initial = .ok ((), st) ∧
      PlainScope st ∧ ∀ r : StructItem, .struct r ∈ f.ast.items →
        ∃ fs, (Check.fields r.fields).run st = .ok (fs, st) ∧ Fields st r.fields fs := by
  obtain ⟨f, mo, hf, hm, resolved, passes⟩ := declaration_passes v
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let initial : St := { units, model, record := true }
  have plain := allocated_scope f.ast.items initial ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨f, mo, hf, hm, resolved, passes, plain, ?_⟩
  intro r hr
  obtain ⟨nd, s, fields, names⟩ := schema_fields v hf hr initial
  refine check_fields plain nd ?_
  intro d hd
  obtain ⟨t, ht, scalar⟩ := fields d hd
  exact scalar_field ht scalar names

/-- An impl head is a declaration lookup, including when its spelling
would have a contextual meaning in a type expression. -/
theorem owner_type (st : St) (scope : PlainScope st) (x : Ident) (id : Nat)
    (hit : st.names.get? x.text = some (.def_ id)) :
    (Check.namedType x).run st = .ok (.def_ id, st) := by
  unfold Check.namedType
  rw [show checkDepth = 99999 + 1 from rfl, namedTypeAt]
  simp [q, Check.unit, StateT.run_bind, scope.cur, scope.root]
  exact defined st x id _ hit

end Pipeline.Surface.Tr.Fragment
