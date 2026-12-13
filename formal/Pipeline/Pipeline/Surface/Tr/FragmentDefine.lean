import Pipeline.Surface.Tr.FragmentFields

/-! # Experimental F0019 / #248, ordered type definitions

The checker registers each constructor under its unqualified spelling.
Multiple enums may contribute to one lookup list. Keep the declaration
order for both the variant layout and that list.
-/

namespace Pipeline.Surface.Tr.Fragment

open _root_.Surface _root_.Surface.Check

private abbrev Decl := _root_.Surface.CtorDecl
private abbrev Item := _root_.Surface.Item

def tagLayout (cs : List _root_.Surface.CtorDecl) : List Check.Ctor :=
  cs.map fun d => ⟨d.name.text, []⟩

def tagHits (id : Nat) (ds : List (_root_.Surface.CtorDecl × Nat)) (key : String) :
    List (Nat × Nat) :=
  ds.filterMap fun (d, i) => if d.name.text == key then some (id, i) else none

private def register (st : St) (id : Nat) (d : Decl) (i : Nat) : St :=
  { st with ctors := st.ctors.insert d.name.text (st.ctors.getD d.name.text [] ++ [(id, i)]) }

private abbrev Owners := List (Nat × Nat)

private def extendOwners (old : Option Owners) : Owners → Option Owners
  | [] => old
  | a :: xs => some (old.getD [] ++ (a :: xs))

private theorem extend_append (old : Option Owners) (xs ys : Owners) :
    extendOwners (extendOwners old xs) ys = extendOwners old (xs ++ ys) := by
  cases xs <;> cases ys <;> simp [extendOwners]

private theorem ctor_loop (id : Nat) (ds : List (Decl × Nat))
    (nd : ((ds.map Prod.fst).map (·.name.text)).Nodup)
    (empty : ∀ d ∈ ds.map Prod.fst, Nullary d)
    (step : Decl × Nat → List Check.Ctor → Check.M (ForInStep (List Check.Ctor)))
    (act : ∀ d i out st, PlainScope st → Nullary d → d.name.text ∉ out.map Check.Ctor.name →
      (step (d, i) out).run st =
        .ok (.yield (out ++ [⟨d.name.text, []⟩]), register st id d i))
    (out : List Check.Ctor) (fresh : ∀ d ∈ ds.map Prod.fst, d.name.text ∉ out.map Check.Ctor.name)
    (st : St) (scope : PlainScope st) :
    ∃ ct, (forIn ds out step).run st =
      .ok (out ++ tagLayout (ds.map Prod.fst), { st with ctors := ct }) ∧
      ∀ x, ct.get? x = extendOwners (st.ctors.get? x) (tagHits id ds x) := by
  induction ds generalizing out st with
  | nil => exact ⟨st.ctors, by simp [tagLayout]; rfl, by simp [tagHits, extendOwners]⟩
  | cons p ds ih =>
    obtain ⟨d, i⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.forall_mem_cons] at nd empty fresh
    have next : ∀ a ∈ ds.map Prod.fst,
        a.name.text ∉ (out ++ [Check.Ctor.mk d.name.text []]).map Check.Ctor.name := by
      intro a ha
      have ne : a.name.text ≠ d.name.text := fun h => nd.1 (List.mem_map.mpr ⟨_, ha, h⟩)
      simp [fresh.2 a ha, ne]
    obtain ⟨ct, run, hits⟩ := ih nd.2 empty.2 _ next (register st id d i)
      ⟨scope.cur, scope.root, scope.subs, scope.structs, scope.types⟩
    refine ⟨ct, ?_, ?_⟩
    · rw [List.forIn_cons, StateT.run_bind, act _ _ _ _ scope empty.1 fresh.1]
      rw [List.append_assoc, List.singleton_append] at run
      exact run
    · intro x
      rw [hits]
      simp only [register, Std.HashMap.get?_insert, tagHits, List.filterMap_cons]
      split
      · rename_i eq
        rw [eq_of_beq eq]
        simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.get?_eq_getElem?]
        exact extend_append _ [(id, i)] _
      · rfl

/-- All owners of a tag, in file order and then declaration order.
Indices start anew at zero in each enum. -/
def itemHits (base : St) (key : String) : _root_.Surface.Item → List (Nat × Nat)
  | .type t =>
    match base.names.get? t.name.text, t.def_ with
    | some (.def_ id), .variant cs => tagHits id (cs.zip (List.range cs.length)) key
    | _, _ => []
  | _ => []

def Layout (base : St) (item : _root_.Surface.Item) (k : Check.DefKind) : Prop :=
  match item with
  | .type t => ∃ cs, t.def_ = .variant cs ∧ k = .variant (tagLayout cs) ∧
      (cs.map (·.name.text)).Nodup ∧ ∀ d ∈ cs, Nullary d
  | .struct r => ∃ fs, k = .struct fs ∧ Fields base r.fields fs
  | _ => False

/-- Every named declaration has its populated kind at the allocated index. -/
def Installed (base st : St) (i : _root_.Surface.Item) : Prop :=
  ∀ name, typeNameOf i = some name → ∃ id k,
    base.names.get? name = some (.def_ id) ∧ st.types[id]? = some ⟨name, k⟩ ∧ Layout base i k

private def Frame (base st : St) : Prop :=
  st = { base with types := st.types, ctors := st.ctors }

private theorem Frame.names {base st : St} (h : Frame base st) : st.names = base.names :=
  by rw [h]

private theorem Frame.scope {base st : St} (h : Frame base st) (p : PlainScope base) :
    PlainScope st := by
  rw [h]
  exact ⟨p.cur, p.root, p.subs, p.structs, p.types⟩

private theorem field_names {s s' : St} (h : s.names = s'.names) {te t}
    (ok : FieldType s te t) : FieldType s' te t := by
  cases ok with
  | bool => exact .bool ..
  | int => exact .int ..
  | named x p t id hit ns nb other =>
    rw [h] at hit
    exact .named x p t id hit ns nb other

private theorem fields_names {s s' : St} (h : s.names = s'.names) {ds fs}
    (ok : Fields s ds fs) : Fields s' ds fs := by
  induction ok with
  | nil => exact .nil
  | cons ht _ ih => exact .cons (field_names h ht) ih

private theorem field_members {s : St} {ds fs} (ok : Fields s ds fs) :
    ∀ d ∈ ds, ∃ t, FieldType s d.ty t := by
  induction ok with
  | nil => simp
  | cons ht _ ih => exact List.forall_mem_cons.mpr ⟨⟨_, ht⟩, ih⟩

/-- The new interface-field pass sees only scalar or named paths. -/
private theorem no_opaque_fields {ds fs} {base : St} (fields : Fields base ds fs)
    (step : _root_.Surface.FieldDecl → PUnit → Check.M (ForInStep PUnit))
    (idle : ∀ d t, FieldType base d.ty t → step d .unit = pure (.yield .unit)) :
    forIn ds PUnit.unit step = pure PUnit.unit := by
  induction fields with
  | nil => rfl
  | cons ty _ ih => rw [List.forIn_cons, idle _ _ ty, pure_bind]; exact ih

private def Slots (base st : St) (xs : List Item) : Prop :=
  ∀ x ∈ xs.filterMap typeNameOf, ∃ id k,
    base.names.get? x = some (.def_ id) ∧ st.types[id]? = some ⟨x, k⟩

private def Input (base : St) : Item → Prop
  | .type t => EnumShape t
  | .struct r => (r.fields.map (·.name.text)).Nodup ∧ ∃ fs, Fields base r.fields fs
  | _ => True

private structure Result (base st last : St) (xs : List Item) : Prop where
  size : last.types.size = st.types.size
  frame : Frame base last
  writes : ∀ i ∈ xs, Installed base last i
  keeps : ∀ x (id : Nat) (k : Check.DefKind), x ∉ xs.filterMap typeNameOf →
    st.types[id]? = some ⟨x, k⟩ → last.types[id]? = some ⟨x, k⟩
  lookup : ∀ x, last.ctors.get? x = extendOwners (st.ctors.get? x) (xs.flatMap (itemHits base x))

private theorem skip {base st : St} (frame : Frame base st) (i : Item)
    (key : typeNameOf i = none) (no : ∀ x, itemHits base x i = []) :
    Result base st st [i] := by
  exact ⟨rfl, frame, by simp [Installed, key], fun _ _ _ _ h => h, by simp [no, extendOwners]⟩

private def finish (st : St) (id : Nat) (k : Check.DefKind) (ct : Std.HashMap String (List (Nat × Nat))) :
    St := { st with types := st.types.modify id fun d => { d with kind := k }, ctors := ct }

private theorem install {base st : St} (frame : Frame base st) {i : Item} {name id old k ct}
    (key : typeNameOf i = some name) (hit : base.names.get? name = some (.def_ id))
    (slot : st.types[id]? = some ⟨name, old⟩) (kind : Layout base i k)
    (lookup : ∀ x, Std.HashMap.get? ct x = extendOwners (st.ctors.get? x) (itemHits base x i)) :
    Result base st (finish st id k ct) [i] := by
  constructor
  · simp [finish]
  · unfold Frame finish
    rw [frame]
  · intro j hj x hx
    rw [List.mem_singleton] at hj
    subst j
    rw [key, Option.some.injEq] at hx
    subst x
    exact ⟨id, k, hit, by simp only [finish, Array.getElem?_modify, ↓reduceIte, slot, Option.map_some], kind⟩
  · intro x j k' fresh atJ
    have ne : id ≠ j := by
      rintro rfl
      rw [slot] at atJ
      cases atJ
      simp [key] at fresh
    simp only [finish, Array.getElem?_modify, ite_eq_right ne, atJ]
  · simpa [finish] using lookup

private abbrev Step := Item → PUnit → Check.M (ForInStep PUnit)

private theorem traverse (base : St) (step : Step)
    (act : ∀ i st, Frame base st → Input base i → Slots base st [i] →
      ∃ next, (step i .unit).run st = .ok (.yield .unit, next) ∧ Result base st next [i])
    (xs : List Item) (nd : (xs.filterMap typeNameOf).Nodup)
    (inputs : ∀ i ∈ xs, Input base i) (st : St) (frame : Frame base st)
    (slots : Slots base st xs) :
    ∃ last, (forIn xs PUnit.unit step).run st = .ok (.unit, last) ∧ Result base st last xs := by
  induction xs generalizing st with
  | nil => exact ⟨st, rfl, rfl, frame, by simp, fun _ _ _ _ h => h, by simp [extendOwners]⟩
  | cons i xs ih =>
    have parts : ([i].filterMap typeNameOf ++ xs.filterMap typeNameOf).Nodup := by
      rw [← List.filterMap_append]; exact nd
    obtain ⟨_, right, disjoint⟩ := List.nodup_append.mp parts
    have both : Slots base st ([i] ++ xs) := slots
    unfold Slots at both
    rw [List.filterMap_append, List.forall_mem_append] at both
    obtain ⟨hi, rest⟩ := List.forall_mem_cons.mp inputs
    obtain ⟨next, run, one⟩ := act i st frame hi both.1
    have tailSlots : Slots base next xs := by
      intro x hx
      obtain ⟨id, k, hit, slot⟩ := both.2 x hx
      exact ⟨id, k, hit, one.keeps x id k (fun h => disjoint x h x hx rfl) slot⟩
    obtain ⟨last, more, tail⟩ := ih right rest next one.frame tailSlots
    refine ⟨last, ?_, tail.size.trans one.size, tail.frame, ?_, ?_, ?_⟩
    · rw [List.forIn_cons, StateT.run_bind, run]
      exact more
    · refine List.forall_mem_cons.mpr ⟨?_, tail.writes⟩
      intro x hx
      obtain ⟨id, k, hit, slot, kind⟩ := one.writes i (by simp) x hx
      have mem : x ∈ [i].filterMap typeNameOf := by simp [hx]
      exact ⟨id, k, hit, tail.keeps x id k (fun hx => disjoint x mem x hx rfl) slot, kind⟩
    · intro x id k fresh atId
      change x ∉ ([i] ++ xs).filterMap typeNameOf at fresh
      rw [List.filterMap_append, List.mem_append, not_or] at fresh
      exact tail.keeps x id k fresh.2 (one.keeps x id k fresh.1 atId)
    · intro x
      rw [tail.lookup, one.lookup, extend_append, List.flatMap_cons]; simp

private theorem define (base : St) (size : base.units.size = 1) (scope : PlainScope base)
    (nd : (base.units[0]!.file.items.filterMap typeNameOf).Nodup)
    (slots : Slots base base base.units[0]!.file.items)
    (inputs : ∀ i ∈ base.units[0]!.file.items, Input base i) :
    ∃ last, Check.defineTypes.run base = .ok ((), last) ∧
      Result base base last base.units[0]!.file.items := by
  unfold Check.defineTypes
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize stepEq : (fun (item : Item) (_ : PUnit) => _) = step
  have act : ∀ i st, Frame base st → Input base i → Slots base st [i] →
      ∃ next, (step i PUnit.unit).run st = .ok (.yield .unit, next) ∧ Result base st next [i] := by
    intro i st frame input slot
    have plain := frame.scope scope
    rw [← stepEq]
    cases i <;> try exact ⟨st, rfl, skip frame _ rfl (fun _ => rfl)⟩
    · rename_i t
      obtain ⟨hp, cs, hc, distinct, empty⟩ := input
      obtain ⟨id, k, hit, atId⟩ := slot t.name.text (by simp [typeNameOf])
      simp only [hp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc,
        Check.q, Check.unit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        plain.cur, plain.root, String.empty_append, frame.names, hit]
      generalize ctorEq : (fun (_ : Decl × Nat) (_ : List Check.Ctor) => _) = add
      have addOk : ∀ d i out s, PlainScope s → Nullary d → d.name.text ∉ out.map Check.Ctor.name →
          (add (d, i) out).run s =
            .ok (.yield (out ++ [⟨d.name.text, []⟩]), register s id d i) := by
        intro d i out s p nullary fresh
        have no : (out.any fun c => c.name == d.name.text) ≠ true := by
          simp [List.any_eq_true]
          exact fun c mem e => fresh (List.mem_map.mpr ⟨_, mem, e⟩)
        rw [← ctorEq]
        dsimp only
        rw [ite_eq_right no]
        rcases nullary with e | e | e <;> rw [e] <;>
          simp only [show Check.fields [] = pure [] from rfl, List.zip_nil_left, List.mapM_nil,
            StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, p.cur, p.root,
            String.empty_append] <;> rfl
      have unzip : (cs.zip (List.range cs.length)).map Prod.fst = cs :=
        List.map_fst_zip (by simp)
      obtain ⟨ct, run, lookup⟩ := ctor_loop id (cs.zip (List.range cs.length))
        (by rw [unzip]; exact distinct) (by rw [unzip]; exact empty) add addOk []
        (by simp) st plain
      rw [unzip, List.nil_append] at run
      refine ⟨finish st id (.variant (tagLayout cs)) ct, ?_, install frame rfl hit atId
        ⟨cs, hc, rfl, distinct, empty⟩ ?_⟩
      · rw [run]
        rfl
      · simpa only [itemHits, hit, hc] using lookup
    · rename_i r
      obtain ⟨nd, fs, fields⟩ := input
      obtain ⟨id, k, hit, atId⟩ := slot r.name.text (by simp [typeNameOf])
      obtain ⟨out, run, ok⟩ := check_fields plain nd
        (field_members (fields_names frame.names.symm fields))
      refine ⟨finish st id (.struct out) st.ctors, ?_, install frame rfl hit atId
        ⟨out, rfl, fields_names frame.names ok⟩ (fun _ => rfl)⟩
      simp only [Check.q, Check.unit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        plain.cur, plain.root, String.empty_append, frame.names, hit, run, beq_self_eq_true, ↓reduceIte]
      rw [no_opaque_fields fields]
      · rfl
      · intro d t ty
        cases d
        cases ty <;> rfl
  obtain ⟨last, loop, result⟩ := traverse base step act _ nd inputs base rfl slots
  refine ⟨last, ?_, result⟩
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root () _ base last scope.cur
      (result.frame.scope scope).cur]
  · rfl
  · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, pure_bind, scope.cur, StateT.run_bind, loop]
    rfl

/-- The ordered definitions change only kinds and the constructor table.
The option lookup distinguishes absence from a nonempty list of owners. -/
structure DefinedTypes (xs : List _root_.Surface.Item) (base last : St) : Prop where
  unchanged : last = { base with types := last.types, ctors := last.ctors }
  size : last.types.size = base.types.size
  names : last.names = base.names
  scope : PlainScope last
  installed : ∀ i ∈ xs, Installed last last i
  lookup : ∀ x, last.ctors.get? x =
    match xs.flatMap (itemHits last x) with
    | [] => none
    | a :: rest => some (a :: rest)

private theorem defined_result {base last : St} {xs : List Item} (scope : PlainScope base)
    (empty : base.ctors = {}) (result : Result base base last xs) :
    DefinedTypes xs base last := by
  have same := result.frame.names
  refine ⟨result.frame, result.size, same, result.frame.scope scope, ?_, ?_⟩
  · intro i hi name key
    obtain ⟨id, k, hit, slot, kind⟩ := result.writes i hi name key
    refine ⟨id, k, same.symm ▸ hit, slot, ?_⟩
    cases i <;> try exact kind
    obtain ⟨fs, eq, ok⟩ := kind
    exact ⟨fs, eq, fields_names same.symm ok⟩
  · intro x
    have eq : itemHits last x = itemHits base x := by
      funext i
      cases i <;> first | rfl | simp only [itemHits, same]
    rw [result.lookup, empty, eq]
    cases xs.flatMap (itemHits base x) <;> simp [extendOwners]

/-- The first four actual passes of Check.run succeed on every valid
source. No input about checker success or table contents is needed. -/
theorem define_types {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
      let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
      let initial : St := { units, model, record := true }
      let base := f.ast.items.foldl allocateItem initial
      ∃ last,
        (do
          Check.declareTypes
          Check.declareConsts false
          Check.checkGivens
          Check.defineTypes : Check.M Unit).run initial = .ok ((), last) ∧
        DefinedTypes f.ast.items base last := by
  obtain ⟨f, mo, hf, hm, resolved, passes, scope, records⟩ := allocated_fields v
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let initial : St := { units, model, record := true }
  let base := f.ast.items.foldl allocateItem initial
  obtain ⟨us, empty, nd, slots, enums⟩ := definition_inputs v hf initial
  have unitEq : base.units = units := us
  have items : base.units[0]!.file.items = f.ast.items := by rw [unitEq]; rfl
  have inputs : ∀ i ∈ f.ast.items, Input base i := by
    intro i hi
    cases i <;> try trivial
    · exact enums _ hi
    · rename_i r
      obtain ⟨fs, _, ok⟩ := records r hi
      exact ⟨(schema_fields v hf hi initial).1, fs, ok⟩
  obtain ⟨last, run, result⟩ := define base (by rw [unitEq]; rfl) scope
    (by rw [items]; exact nd) (by rw [items]; exact slots) (by rw [items]; exact inputs)
  rw [items] at result
  refine ⟨f, mo, hf, hm, resolved, last, ?_, defined_result scope empty result⟩
  rw [← bind_assoc, ← bind_assoc, bind_assoc Check.declareTypes, StateT.run_bind, passes]
  exact run

private theorem indexed (cs : List Decl) (d : Decl) (i : Nat) :
    (d, i) ∈ cs.zip (List.range cs.length) ↔ cs[i]? = some d := by
  rw [List.mem_iff_getElem, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨j, hj, eq⟩
    rw [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at eq
    obtain ⟨e, rfl⟩ := eq
    exact ⟨by simpa using hj, e⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, by simpa using hi, by rw [List.getElem_zip, List.getElem_range]⟩

/-- A table entry points at exactly the source index and the zero-field
constructor at that index in the final kind. This also covers collisions
between different enums, before contextual owner selection. -/
theorem constructor_index {xs : List _root_.Surface.Item} {base st : St}
    (tables : DefinedTypes xs base st) (x : String) (id i : Nat) :
    (id, i) ∈ (st.ctors.get? x).getD [] ↔
      ∃ t cs d, .type t ∈ xs ∧ t.def_ = .variant cs ∧
        st.names.get? t.name.text = some (.def_ id) ∧
        cs[i]? = some d ∧ d.name.text = x ∧ Nullary d ∧
        st.types[id]? = some ⟨t.name.text, .variant (tagLayout cs)⟩ ∧
        (tagLayout cs)[i]? = some ⟨x, []⟩ := by
  have owners : (st.ctors.get? x).getD [] = xs.flatMap (itemHits st x) := by
    rw [tables.lookup]
    cases xs.flatMap (itemHits st x) <;> rfl
  rw [owners, List.mem_flatMap]
  constructor
  · rintro ⟨item, mem, pair⟩
    cases item <;> try contradiction
    rename_i t
    obtain ⟨owner, k, hit, slot, cs, hc, rfl, _, empty⟩ :=
      tables.installed (.type t) mem t.name.text rfl
    simp only [itemHits, hit, hc, tagHits, List.mem_filterMap] at pair
    obtain ⟨⟨d, j⟩, pos, eq⟩ := pair
    split at eq <;> try contradiction
    rename_i hx
    cases eq
    have name : d.name.text = x := eq_of_beq hx
    have atJ := (indexed _ _ _).mp pos
    refine ⟨t, cs, d, mem, hc, hit, atJ, name,
      empty d (List.mem_iff_getElem?.mpr ⟨_, atJ⟩), slot, ?_⟩
    simp [tagLayout, atJ, name]
  · rintro ⟨t, cs, d, mem, hc, hit, pos, name, _⟩
    refine ⟨.type t, mem, ?_⟩
    simp only [itemHits, hit, hc, tagHits, List.mem_filterMap]
    exact ⟨(d, i), (indexed cs d i).mpr pos, by simp [name]⟩

private theorem tag_position {cs : List Decl} {i : Nat} {d : Decl}
    (nd : (cs.map (·.name.text)).Nodup) (atI : cs[i]? = some d) :
    (tagLayout cs).findIdx? (·.name == d.name.text) = some i := by
  induction cs generalizing i with
  | nil => simp at atI
  | cons a cs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
      simp [tagLayout, atI, List.findIdx?_cons]
    | succ i =>
      rw [List.getElem?_cons_succ] at atI
      have diff : a.name.text ≠ d.name.text := fun e =>
        nd.1 (List.mem_map.mpr ⟨d, List.mem_iff_getElem?.mpr ⟨i, atI⟩, e.symm⟩)
      change List.findIdx? _ (Check.Ctor.mk a.name.text [] :: tagLayout cs) = _
      simp [List.findIdx?_cons, diff, ih nd.2 atI]

/-- Starting from a source declaration alone, both the unqualified owner
list and the checker's lookup within this variant contain its exact index. -/
theorem constructor_at {xs : List _root_.Surface.Item} {base st : St}
    (tables : DefinedTypes xs base st) {t : TypeItem} (mem : .type t ∈ xs)
    {cs} (hc : t.def_ = .variant cs) {i : Nat} {d} (atI : cs[i]? = some d) :
    ∃ id, st.names.get? t.name.text = some (.def_ id) ∧
      (id, i) ∈ (st.ctors.get? d.name.text).getD [] ∧
      (Check.variantCtors (.def_ id)).run st = .ok (some (tagLayout cs), st) ∧
      (tagLayout cs).findIdx? (·.name == d.name.text) = some i := by
  obtain ⟨id, _, hit, slot, ds, eq, rfl, nd, empty⟩ :=
    tables.installed _ mem t.name.text rfl
  rw [hc] at eq
  cases eq
  refine ⟨id, hit, (constructor_index tables _ _ _).mpr ?_, ?_, tag_position nd atI⟩
  · exact ⟨t, cs, d, mem, hc, hit, atI, rfl, empty d (List.mem_iff_getElem?.mpr ⟨_, atI⟩),
      slot, by simp [tagLayout, atI]⟩
  · obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp slot
    simp only [Check.variantCtors, Check.defOf, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, getElem!_pos st.types id lt, atId]
    rfl

end Pipeline.Surface.Tr.Fragment
