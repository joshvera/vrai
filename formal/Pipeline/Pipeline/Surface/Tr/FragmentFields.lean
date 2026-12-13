import Pipeline.Surface.Tr.FragmentTypes

/-! # Experimental F0019 / #248, scalar field lookup

The table invariant below concerns the names and indices stored by the
declaration pass. No successful checker call is assumed. Connecting the
table and field judgments to every valid schema is still open.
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
  unfold Check.ty
  rw [show checkDepth = 99999 + 1 from rfl, tyAt]
  dsimp only
  simp [scopedPath, scopedPath.go, List.head!, StateT.run_bind, scope.cur, scope.root,
    scope.subs, scope.structs, scope.types, notSelf, notBV]
  split <;> try solve | simp_all [builtinTypes]
  rw [namedTypeAt]
  simp [q, Check.unit, StateT.run_bind, scope.cur, scope.root]
  exact defined st x id _ hit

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

end Pipeline.Surface.Tr.Fragment
