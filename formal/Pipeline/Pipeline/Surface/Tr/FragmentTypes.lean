import Pipeline.Surface.Tr.FragmentFront

/-! # Experimental F0019 / #248, allocating the record and enum types -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface

private abbrev Item := _root_.Surface.Item

private def recordOf : Item → Option StructItem
  | .struct r => some r
  | _ => none

private def enumOf : Item → Option TypeItem
  | .type t => some t
  | _ => none

def typeNameOf : _root_.Surface.Item → Option String
  | .struct r => some r.name.text
  | .type t => some t.name.text
  | _ => none

private theorem order (xs : List Item) :
    (xs.filterMap typeNameOf).Perm
      (((xs.filterMap recordOf).map (·.name.text)) ++
       ((xs.filterMap enumOf).map (·.name.text))) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases x <;> simp only [List.filterMap_cons, typeNameOf, recordOf, enumOf,
      List.map_cons, List.cons_append] <;> first
      | exact ih
      | exact .cons _ ih
      | exact (List.Perm.cons _ ih).trans List.perm_middle.symm

private def plainType : Item → Prop
  | .struct r => r.typeParams = []
  | .type t => t.typeParams = [] ∧ ∃ cs, t.def_ = .variant cs
  | _ => True

private def FreshTypes (xs : List Item) : Prop :=
  (xs.filterMap typeNameOf).Nodup ∧
  (∀ x ∈ xs.filterMap typeNameOf, Check.builtinTypes.contains x = false) ∧
  ∀ i ∈ xs, plainType i

private theorem each_success {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) : ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, bs, hb, _⟩ := h
    exact List.forall_mem_cons.mpr ⟨⟨a, ha⟩, ih hb⟩

private theorem fresh_schema {xs : List Item} {r s}
    (one : xs.filterMap recordOf = [r]) (h : schema r (xs.filterMap enumOf) = some s) :
    FreshTypes xs := by
  have perm := order xs
  rw [one, List.map_singleton, List.singleton_append] at perm
  unfold schema at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hr, _, hn, _, he, _⟩ := h
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at hr hn
  split at hr <;> try contradiction
  split at hn <;> try contradiction
  rename_i recOk ok
  refine ⟨perm.nodup_iff.mpr ok.1, ?_, ?_⟩
  · intro x hx
    have short := (List.all_eq_true.mp ok.2 x (perm.mem_iff.mp hx))
    have no := (Bool.and_eq_true_iff.mp short).2
    exact (Bool.not_eq_true' _).mp no
  · intro i hi
    cases i <;> try trivial
    · rename_i t
      obtain ⟨y, hy⟩ := each_success he t (List.mem_filterMap.mpr ⟨_, hi, rfl⟩)
      split at hy <;> try contradiction
      rename_i cs hc
      simp [guard, failure] at hy
      exact ⟨by grind, _, hc⟩
    · rename_i t
      have ht : t ∈ xs.filterMap recordOf := List.mem_filterMap.mpr ⟨_, hi, rfl⟩
      rw [one, List.mem_singleton] at ht
      subst t
      exact List.isEmpty_iff.mp recOk.1.1.1.1

private theorem read_schema {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) :
    ∃ r s, f.ast.items.filterMap recordOf = [r] ∧
      schema r (f.ast.items.filterMap enumOf) = some s := by
  have h := v.1
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i r hr
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, s, hs, _⟩ := h
  exact ⟨r, s, hr, hs⟩

private theorem fresh_types {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) : FreshTypes f.ast.items := by
  obtain ⟨_, _, one, hs⟩ := read_schema v hf
  exact fresh_schema one hs

private abbrev Given := List (String × _root_.Surface.ModelEntry)

private theorem no_given {es} (h : modelKeys es) {α : Type}
    (step : _root_.Surface.ModelEntry → List α → Check.M (ForInStep (List α)))
    (skip : ∀ e, (Check.modelKey e).toList.head? = some 's' → step e [] = pure (.yield [])) :
    forIn es ([] : List α) step = pure [] := by
  have plain : ∀ e ∈ es, (Check.modelKey e).toList.head? = some 's' := by
    intro e he
    have mem := List.mem_map_of_mem (f := Check.modelKey) he
    rcases h with p | p <;> have key := p.mem_iff.mp mem <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at key
    · rcases key with eq | eq | eq <;> rw [eq] <;> rfl
    · rcases key with eq | eq | eq | eq <;> rw [eq] <;> rfl
  clear h
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he, hs⟩ := List.forall_mem_cons.mp plain
    rw [List.forIn_cons, skip e he]
    exact ih hs

private def allocate (st : Check.St) (name : String) (kind : Check.DefKind) : Check.St :=
  { st with types := st.types.push ⟨name, kind⟩, typeUnits := st.typeUnits.push 0,
            names := st.names.insert name (.def_ st.types.size) }

/-- The record and enums get successive indices in file order. -/
def allocateItem (st : Check.St) : _root_.Surface.Item → Check.St
  | .struct r => allocate st r.name.text (.struct [])
  | .type t => allocate st t.name.text (.variant [])
  | _ => st

private def Root (st : Check.St) : Prop := st.cur = 0 ∧ st.units[0]!.pre = ""

private def Ready (xs : List Item) (st : Check.St) : Prop :=
  Root st ∧ FreshTypes xs ∧ ∀ x ∈ xs.filterMap typeNameOf, st.names.contains x = false

private theorem ready_tail {x xs st} (h : Ready (x :: xs) st) : Ready xs (allocateItem st x) := by
  obtain ⟨root, ⟨nd, builtin, plain⟩, absent⟩ := h
  simp only [List.forall_mem_cons] at plain
  cases x <;> simp only [List.filterMap_cons, typeNameOf, List.nodup_cons,
    List.forall_mem_cons] at nd builtin absent <;> try exact ⟨root, ⟨nd, builtin, plain.2⟩, absent⟩
  all_goals
    refine ⟨root, ⟨nd.2, builtin.2, plain.2⟩, ?_⟩
    intro y hy
    simp [allocateItem, allocate, absent.2 y hy]
    rintro rfl
    exact nd.1 hy

private theorem allocate_step (xs : List Item)
    (step : Item → Given → Check.M (ForInStep Given))
    (act : ∀ i ys st, Ready (i :: ys) st →
      (step i []).run st = .ok (.yield [], allocateItem st i))
    (st : Check.St) (h : Ready xs st) :
    (forIn xs ([] : Given) step).run st = .ok ([], xs.foldl allocateItem st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, StateT.run_bind, act x xs st h]
    exact ih _ (ready_tail h)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (pure x >>= k) = k x := rfl

private theorem insert_type (st : Check.St) (x : Ident) (kind : Check.DefKind)
    (root : Root st) (free : Check.builtinTypes.contains x.text = false)
    (absent : st.names.contains x.text = false) :
    (do
      let id ← Check.pushType ⟨← Check.q x.text, kind⟩
      Check.declareTypeName x (.def_ id)
      pure (.yield []) : Check.M (ForInStep Given)).run st =
      .ok (.yield [], allocate st x.text kind) := by
  simp only [Check.q, Check.unit, Check.pushType, Check.declareTypeName, free, root.1, root.2,
    Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, String.empty_append, absent, ok_bind, allocate]
  rfl

private theorem root_fold (xs : List Item) (st : Check.St) :
    (xs.foldl allocateItem st).cur = st.cur := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases x <;> rfl

/-- Entering and restoring the sole unit leaves the cursor unchanged. -/
theorem run_root {α : Type} (a : α) (act : Check.M α) (st st' : Check.St)
    (h : st.cur = 0) (h' : st'.cur = 0)
    (run : act.run st = .ok (a, st')) :
    (Check.inUnit 0 act).run st = .ok (a, st') := by
  have update : {st with cur := 0} = st := by rw [← h]
  have update' : {st' with cur := 0} = st' := by rw [← h']
  simp only [Check.inUnit, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, ok_bind, update, h]
  have catch_ok (k : Check.Diag → Check.M α) :
      (tryCatch act k).run st = pure (a, st') := by
    change tryCatch (act.run st) (fun d => (k d).run st) = _
    rw [run]
    rfl
  simp only [catch_ok, ok_bind, update']
  rfl

private theorem declare (st : Check.St) (hsize : st.units.size = 1)
    (ks : modelKeys st.model.entries)
    (ready : Ready st.units[0]!.file.items st) :
    Check.declareTypes.run st =
      .ok ((), st.units[0]!.file.items.foldl allocateItem st) := by
  unfold Check.declareTypes
  rw [StateT.run_bind, StateT.run_get, ok_bind]
  dsimp only
  rw [no_given ks]
  · rw [StateT.run_bind, StateT.run_pure, ok_bind, StateT.run_bind, StateT.run_get, ok_bind]
    dsimp only
    rw [hsize, show List.range 1 = [0] by rfl, List.forIn_cons]
    rw [StateT.run_bind, StateT.run_bind, StateT.run_bind,
      run_root [] _ st (st.units[0]!.file.items.foldl allocateItem st) ready.1.1
      ((root_fold _ _).trans ready.1.1)]
    · rfl
    · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get,
        ok_bind, StateT.run_pure, ok_bind, ready.1.1]
      rw [StateT.run_bind, allocate_step _ _ _ _ ready]
      · rfl
      · intro i ys s h
        obtain ⟨root, ⟨_, builtin, plain⟩, absent⟩ := h
        have shape := plain i (by simp)
        cases i <;> try rfl
        all_goals
          simp only [List.filterMap_cons, typeNameOf, List.forall_mem_cons] at builtin absent
          simp only [plainType] at shape
        · rename_i t _
          obtain ⟨hp, cs, hc⟩ := shape
          simp only [hp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc]
          exact insert_type s t.name (.variant []) root builtin.1 absent.1
        · rename_i r _
          simp only [shape, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact insert_type s r.name (.struct []) root builtin.1 absent.1
  · intro e skip
    cases e <;> try rfl
    rename_i t a sp
    change ("atoms " ++ t.text).toList.head? = some 's' at skip
    rw [String.toList_append] at skip
    exact False.elim ((by decide : some 'a' ≠ some 's') skip)

/-- The actual first pass of `Check.run` allocates exactly the declared
types in source order, with no abstract, generic or imported type. -/
theorem declare_types {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
      let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
      let initial : Check.St := { units, model, record := true }
      Check.declareTypes.run initial = .ok ((), f.ast.items.foldl allocateItem initial) := by
  obtain ⟨f, hf, _⟩ := wellFormed_file v.2.1
  obtain ⟨mo, hm, _, ks, resolved⟩ := resolve_model v hf
  refine ⟨f, mo, hf, hm, resolved, ?_⟩
  dsimp only
  apply declare _ rfl ks
  refine ⟨⟨rfl, rfl⟩, fresh_types v hf, ?_⟩
  intro x _
  simp

private theorem no_constants (st : Check.St) (hsize : st.units.size = 1)
    (ks : modelKeys st.model.entries) (h : st.cur = 0)
    (empty : Check.constItems st.units[0]!.file = []) :
    (Check.declareConsts false).run st = .ok ((), st) := by
  unfold Check.declareConsts
  rw [StateT.run_bind, StateT.run_get, ok_bind]
  dsimp only
  rw [no_given ks]
  · rw [StateT.run_bind, StateT.run_pure, ok_bind]
    dsimp only
    rw [hsize, show List.range 1 = [0] by rfl, List.forIn_cons]
    rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root #[] _ st st h h]
    · simp only [bind, Except.bind, StateT.bind, StateT.run, StateT.pure,
        pure, Except.pure, List.forIn_nil, Array.empty_append, Array.mapM_empty]
      rfl
    · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get,
        ok_bind, StateT.run_pure, ok_bind, h, empty]
      rfl
  · intro e skip
    cases e <;> try rfl
    rename_i t a sp
    change ("const " ++ t.text).toList.head? = some 's' at skip
    rw [String.toList_append] at skip
    exact False.elim ((by decide : some 'c' ≠ some 's') skip)

private theorem unchanged (xs : List Item) (st : Check.St) :
    (xs.foldl allocateItem st).units = st.units ∧
    (xs.foldl allocateItem st).model = st.model := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    specialize ih (allocateItem st x)
    cases x <;> exact ih

/-- The first three passes in sequence. No constant dependency traversal
or import check can fail on the allocated state. -/
theorem declaration_passes {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
      let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
      let initial : Check.St := { units, model, record := true }
      (do
        Check.declareTypes
        Check.declareConsts false
        Check.checkGivens : Check.M Unit).run initial =
          .ok ((), f.ast.items.foldl allocateItem initial) := by
  obtain ⟨f, mo, hf, hm, resolved, types⟩ := declare_types v
  obtain ⟨f', hf', plain⟩ := wellFormed_file v.2.1
  obtain ⟨mo', _, hm', _, _, _, ks, _⟩ := request_keys v hf
  rw [hf] at hf'
  rw [hm] at hm'
  simp only [List.cons.injEq, and_true] at hf' hm'
  subst f' mo'
  refine ⟨f, mo, hf, hm, resolved, ?_⟩
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let initial : Check.St := { units, model, record := true }
  let st := f.ast.items.foldl allocateItem initial
  obtain ⟨us, md⟩ := unchanged f.ast.items initial
  have empty : Check.constItems f.ast = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    specialize plain i hi
    cases i <;> first | rfl | contradiction
  have constants : (Check.declareConsts false).run st = .ok ((), st) := by
    apply no_constants
    · rw [show st.units = units from us]; rfl
    · rw [show st.model = model from md]; exact ks
    · exact root_fold _ initial
    · rw [show st.units = units from us]; exact empty
  have givens : Check.checkGivens.run st = .ok ((), st) := by
    unfold Check.checkGivens
    rw [StateT.run_bind, StateT.run_get, ok_bind]
    dsimp only
    rw [show st.units = units from us]
    rfl
  dsimp only at types ⊢
  rw [StateT.run_bind, types]
  change (Check.declareConsts false >>= fun _ => Check.checkGivens).run st = _
  rw [StateT.run_bind, constants]
  exact givens

private theorem output_origin {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at h
    obtain ⟨a, ha, bs, hb, rfl⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, .head _, ha⟩
    obtain ⟨z, hz, e⟩ := ih hb y hy
    exact ⟨z, .tail _ hz, e⟩

private theorem allocated (xs : List Item) (st : Check.St) (x : String)
    (h : x ∈ xs.filterMap typeNameOf ∨ ∃ i, st.names.get? x = some (.def_ i)) :
    ∃ i, (xs.foldl allocateItem st).names.get? x = some (.def_ i) := by
  induction xs generalizing st with
  | nil => simpa using h
  | cons i xs ih =>
    apply ih
    cases i <;> simp only [List.filterMap_cons, typeNameOf, List.mem_cons,
      allocateItem, allocate, Std.HashMap.get?_insert, beq_iff_eq] at h ⊢ <;> try exact h
    all_goals split <;> grind

/-- The source fields are distinct and scalar. Each enum name in their
scope is present after allocation, including declarations whose spelling
has a different meaning in a type expression. -/
theorem schema_fields {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) {r : StructItem} (hr : .struct r ∈ f.ast.items)
    (initial : Check.St) :
    let st := f.ast.items.foldl allocateItem initial
    (r.fields.map (·.name.text)).Nodup ∧ ∃ s : Schema,
      (∀ d ∈ r.fields, ∃ t, s.resolve false d.ty = some t ∧ t ≠ .state) ∧
      ∀ x, (s.enums.lookup x).isSome →
        x ∉ Check.builtinTypes ∧ ∃ i, st.names.get? x = some (.def_ i) := by
  obtain ⟨r', _, one, hs⟩ := read_schema v hf
  have mem : r ∈ f.ast.items.filterMap recordOf := List.mem_filterMap.mpr ⟨_, hr, rfl⟩
  rw [one, List.mem_singleton] at mem
  subst r'
  unfold schema at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, _, _, _, enums, he, _, nd, _, fields, _⟩ := hs
  simp [guard] at nd
  refine ⟨nd, ⟨r.name.text, enums, []⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨y, hy⟩ := each_success fields d hd
    simp only [Option.bind_eq_some_iff] at hy
    obtain ⟨t, ht, _, ok, _⟩ := hy
    refine ⟨t, ht, ?_⟩
    rintro rfl
    simp [guard] at ok
    exact (by decide : (SortTy.state != SortTy.state) ≠ true) ok.2
  · intro x hx
    obtain ⟨p, hp, ep⟩ := List.lookup_isSome_iff.mp hx
    obtain ⟨t, ht, e⟩ := output_origin he p hp
    split at e <;> try contradiction
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨_, _, rfl⟩ := e
    have inNames : x ∈ f.ast.items.filterMap typeNameOf := by
      obtain ⟨i, hi, ti⟩ := List.mem_filterMap.mp ht
      cases i <;> try contradiction
      cases ti
      rw [eq_of_beq ep]
      exact List.mem_filterMap.mpr ⟨_, hi, rfl⟩
    refine ⟨?_, allocated _ initial _ (.inl inNames)⟩
    simpa using (fresh_types v hf).2.1 x inNames

/-- The three surface spellings of a zero-field constructor. -/
def Nullary (d : _root_.Surface.CtorDecl) : Prop :=
  d.payload = .none ∨ d.payload = .named [] ∨ d.payload = .positional []

def EnumShape (t : TypeItem) : Prop :=
  t.typeParams = [] ∧ ∃ cs, t.def_ = .variant cs ∧
    (cs.map (·.name.text)).Nodup ∧ ∀ d ∈ cs, Nullary d

private theorem enum_shape {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) {t : TypeItem} (ht : .type t ∈ f.ast.items) :
    EnumShape t := by
  obtain ⟨_, _, _, hs⟩ := read_schema v hf
  unfold schema at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, _, _, _, _, he, _⟩ := hs
  obtain ⟨_, hy⟩ := each_success he t (List.mem_filterMap.mpr ⟨_, ht, rfl⟩)
  split at hy <;> try contradiction
  rename_i cs eq
  obtain ⟨_, guardOk, _⟩ := Option.bind_eq_some_iff.mp hy
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at guardOk
  split at guardOk <;> try contradiction
  rename_i ok
  refine ⟨List.isEmpty_iff.mp ok.1.1.1.1.1, cs, eq, ok.1.1.2, ?_⟩
  intro d hd
  have hd' := List.all_eq_true.mp ok.2 d hd
  unfold Nullary
  split at hd' <;> first | contradiction | simp_all only [true_or, or_true, eq_self]

private def Slot (st : Check.St) (x : String) : Prop :=
  ∃ id k, st.names.get? x = some (.def_ id) ∧ st.types[id]? = some ⟨x, k⟩

private theorem push_slot (st : Check.St) (x y : String) (k : Check.DefKind)
    (h : x = y ∨ Slot st x) : Slot (allocate st y k) x := by
  by_cases e : y = x
  · subst y
    exact ⟨st.types.size, k, by simp [allocate], by simp [allocate]⟩
  obtain ⟨id, kind, hit, atId⟩ := h.resolve_left (Ne.symm e)
  have lt : id < st.types.size := (Array.getElem?_eq_some_iff.mp atId).choose
  exact ⟨id, kind, by simp only [allocate, Std.HashMap.get?_insert, beq_iff_eq, ite_eq_right e, hit],
    by simp only [allocate, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt), atId]⟩

private theorem slots (xs : List Item) (st : Check.St) (x : String)
    (h : x ∈ xs.filterMap typeNameOf ∨ Slot st x) :
    Slot (xs.foldl allocateItem st) x := by
  induction xs generalizing st with
  | nil => simpa using h
  | cons i xs ih =>
    apply ih
    cases i <;> simp only [List.filterMap_cons, typeNameOf, List.mem_cons,
      allocateItem] at h ⊢ <;> try exact h
    all_goals
      rcases h with (e | mem) | old
      · exact .inr (push_slot _ _ _ _ (.inl e))
      · exact .inl mem
      · exact .inr (push_slot _ _ _ _ (.inr old))

private theorem ctors_fold (xs : List Item) (st : Check.St) :
    (xs.foldl allocateItem st).ctors = st.ctors := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; cases x <;> rfl

/-- Every declared name points at an actual slot bearing that name.
Allocation does not yet register any constructor. -/
theorem definition_inputs {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) (initial : Check.St) :
    let st := f.ast.items.foldl allocateItem initial
    st.units = initial.units ∧ st.ctors = initial.ctors ∧
    (f.ast.items.filterMap typeNameOf).Nodup ∧
    (∀ x ∈ f.ast.items.filterMap typeNameOf, ∃ id k,
      st.names.get? x = some (.def_ id) ∧ st.types[id]? = some ⟨x, k⟩) ∧
    ∀ t, .type t ∈ f.ast.items → EnumShape t := by
  exact ⟨(unchanged _ _).1, ctors_fold _ _, (fresh_types v hf).1,
    fun x hx => slots _ _ x (.inl hx), fun _ ht => enum_shape v hf ht⟩

end Pipeline.Surface.Tr.Fragment
