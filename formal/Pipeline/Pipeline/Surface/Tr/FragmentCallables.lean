import Pipeline.Surface.Tr.FragmentSignatures

/-! # Experimental F0019 / #248, declaration of functions and actions

The implication starts at independent validity. We follow both loops in
declareCallables and characterize the two maps by ordered insertion.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem ordinary_impl {s id st} (scope : RecordScope s id st)
    {i : ImplItem} (simple : SimpleItem s (.impl i)) :
    (builtinHead i).run st = .ok (false, st) ∧ (monoImpl i).run st = .ok (false, st) := by
  obtain ⟨name, ps, trait, args, tyArgs⟩ := simple
  have other := scope.other
  have no : s.state ∉ implBuiltins := by
    simp [builtinTypes] at other
    simp [implBuiltins, other]
  have first : (builtinHead i).run st = .ok (false, st) := by
    simp [builtinHead, trait, name, no, q, Check.unit, scope.plain.cur, scope.plain.root,
      StateT.run_bind]
    rw [show st.names[s.state]? = some (.def_ id) by simpa using scope.hit]
    rfl
  refine ⟨first, ?_⟩
  rw [monoImpl, StateT.run_bind, first]
  change (pure (false, st) >>= _) = _
  rw [pure_bind]
  simp [StateT.run_bind, ps, tyArgs, args, q, Check.unit, name,
    scope.plain.cur, scope.plain.root, scope.plain.structs]
  rfl

/-- Fragment declarations have no interface component. -/
abbrev CheckedHeader := Option Ident × Option _root_.Surface.Path × _root_.Surface.FnItem

def checkedHeader (h : Header) : CheckedHeader := (h.1, none, h.2)

private theorem collect {s : Schema} {st : St} (xs : List _root_.Surface.Item)
    (simple : ∀ i ∈ xs, SimpleItem s i)
    (step : _root_.Surface.Item → List CheckedHeader → Check.M (ForInStep (List CheckedHeader)))
    (act : ∀ i out, SimpleItem s i →
      (step i out).run st = .ok (.yield (out ++ (headers i).map checkedHeader), st)) (out : List CheckedHeader) :
    (forIn xs out step).run st = .ok (out ++ (xs.flatMap headers).map checkedHeader, st) := by
  induction xs generalizing out with
  | nil => simp; rfl
  | cons i xs ih =>
    obtain ⟨one, rest⟩ := List.forall_mem_cons.mp simple
    rw [List.forIn_cons, StateT.run_bind, act _ _ one, List.flatMap_cons, List.map_append, ← List.append_assoc]
    exact ih rest _

theorem fn_items {s id st} (scope : RecordScope s id st)
    (simple : ∀ i ∈ st.units[0]!.file.items, SimpleItem s i) :
    Check.fnItems.run st = .ok ((st.units[0]!.file.items.flatMap headers).map checkedHeader, st) := by
  unfold Check.fnItems
  rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_pure, pure_bind, scope.plain.cur, StateT.run_bind]
  generalize stepEq : (fun (item : _root_.Surface.Item) (out : List CheckedHeader) => _) = step
  have act : ∀ i out, SimpleItem s i →
      (step i out).run st = .ok (.yield (out ++ (headers i).map checkedHeader), st) := by
    intro i out h
    rw [← stepEq]
    cases i <;> simp only [headers, List.map_nil, List.append_nil] <;> try rfl
    · rename_i r
      change r.derived = [] at h
      rw [h, List.map_nil, List.append_nil]
      split <;> rfl
    · rw [StateT.run_bind, (ordinary_impl scope h).2]
      simp only [h.2.2.1, List.map_map, Function.comp_def, checkedHeader]
      rfl
  rw [collect _ simple step act []]
  rfl

def parameterTypes (id : Nat) (f : _root_.Surface.FnItem) : List Check.Ty :=
  if f.selfParam.isSome || !f.params.isEmpty then [.def_ id] else []

def callable (id : Nat) (f : _root_.Surface.FnItem) : Check.Callable :=
  match f.kind with
  | .fn => .fn (parameterTypes id f) .bool
  | .action => .action (parameterTypes id f) (.def_ id)

def install (id : Nat) (st : St) (h : Header) : St :=
  { st with
    fnDefs := st.fnDefs.insert (headerKey h) (h.2, 0)
    callables := st.callables.insert (headerKey h) (callable id h.2) }

private theorem walk {s id} (hs : List Header)
    (step : CheckedHeader → PUnit → Check.M (ForInStep PUnit))
    (act : ∀ (h : Header) st, RecordScope s id st → h.2.typeParams = [] →
      Signature s h → st.callables.contains (headerKey h) = false →
      (step (checkedHeader h) .unit).run st = .ok (.yield .unit, install id st h))
    (nd : (hs.map headerKey).Nodup) (typed : ∀ h ∈ hs, h.2.typeParams = [] ∧ Signature s h)
    (st : St) (scope : RecordScope s id st)
    (fresh : ∀ h ∈ hs, st.callables.contains (headerKey h) = false) :
    (forIn (hs.map checkedHeader) PUnit.unit step).run st = .ok (.unit, hs.foldl (install id) st) := by
  induction hs generalizing st with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨ty, rest⟩ := List.forall_mem_cons.mp typed
    obtain ⟨one, tail⟩ := List.forall_mem_cons.mp fresh
    simp only [List.map_cons, List.nodup_cons] at nd
    have next : RecordScope s id (install id st h) :=
      ⟨⟨scope.plain.cur, scope.plain.root, scope.plain.subs, scope.plain.structs,
        scope.plain.types⟩, scope.other, scope.hit, scope.layout⟩
    have remain : ∀ a ∈ hs, (install id st h).callables.contains (headerKey a) = false := by
      intro a ha
      have ne : headerKey h ≠ headerKey a :=
        fun e => nd.1 (List.mem_map.mpr ⟨a, ha, e.symm⟩)
      simp only [install, Std.HashMap.contains_insert, tail a ha, beq_eq_false_iff_ne.mpr ne]
      rfl
    rw [List.map_cons, List.forIn_cons, StateT.run_bind, act h st scope ty.1 ty.2 one]
    exact ih nd.2 rest _ next remain

private abbrev Returns := Std.HashMap (String × String) _root_.Surface.TypeExpr

private theorem idle {s : Schema} (st : St) (xs : List _root_.Surface.Item)
    (simple : ∀ i ∈ xs, SimpleItem s i ∧ ordinary i)
    (step : _root_.Surface.Item → Returns → Check.M (ForInStep Returns))
    (act : ∀ i, SimpleItem s i ∧ ordinary i → (step i {}).run st = .ok (.yield {}, st)) :
    (forIn xs ({} : Returns) step).run st = .ok ({}, st) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, StateT.run_bind, act _ (simple i (.head _))]
    exact ih (List.forall_mem_cons.mp simple).2

theorem key_owner {s id st} (scope : RecordScope s id st)
    {o f} (sig : Signature s (o, f)) :
    (callableKey o f).run st = .ok (headerKey (o, f), st) ∧
      (o.mapM namedType).run st = .ok (receiver id o.isSome, st) := by
  constructor
  · cases o <;> simp [callableKey, q, Check.unit,
      scope.plain.cur, scope.plain.root, headerKey] <;> rfl
  · cases o with
    | none => rfl
    | some x =>
      have eq : x.text = s.state := sig.1
      have hit : st.names.get? x.text = some (.def_ id) := by rw [eq, scope.hit]
      simp only [Option.mapM, StateT.run_map, owner_type st scope.plain x id hit]
      rfl

private theorem is_struct {s id st} (scope : RecordScope s id st) :
    ∃ fs, (structFields (.def_ id)).run st = .ok (some (id, fs), st) := by
  obtain ⟨fs, slot⟩ := scope.layout
  obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp slot
  refine ⟨fs, ?_⟩
  simp only [structFields, defOf, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind, getElem!_pos st.types id lt, atId]
  rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem frame (id : Nat) (hs : List Header) (st : St) :
    let last := hs.foldl (install id) st
    last = {st with fnDefs := last.fnDefs, callables := last.callables} := by
  induction hs generalizing st with
  | nil => rfl
  | cons h hs ih => exact ih (install id st h)

private theorem declare {s id st} (scope : RecordScope s id st)
    (size : st.units.size = 1) (empty : st.callables = {})
    (ord : ∀ i ∈ st.units[0]!.file.items, ordinary i)
    (inputs : Signatures s st.units[0]!.file.items) :
    declareCallables.run st = .ok ((), (st.units[0]!.file.items.flatMap headers).foldl (install id) st) := by
  unfold declareCallables
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize preEq : (fun (item : _root_.Surface.Item) (_ : Returns) => _) = pre
  have skip : ∀ i, SimpleItem s i ∧ ordinary i → (pre i {}).run st = .ok (.yield {}, st) := by
    rintro i ⟨h, ok⟩
    rw [← preEq]
    cases i <;> try rfl
    all_goals try contradiction
    obtain ⟨first, second⟩ := ordinary_impl scope h
    rw [StateT.run_bind, first, ok_bind]
    dsimp only
    rw [ite_eq_right (by decide : ¬ false = true), StateT.run_bind, second, ok_bind]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have cur : ((st.units[0]!.file.items.flatMap headers).foldl (install id) st).cur = 0 := by
    exact (congrArg St.cur (frame id _ st)).trans scope.plain.cur
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root () _ st _ scope.plain.cur cur]
  · rfl
  rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure, pure_bind, scope.plain.cur, StateT.run_bind, idle (s := s) _ _ (fun i hi => ⟨inputs.simple i hi, ord i hi⟩) pre skip,
        ok_bind, StateT.run_bind, fn_items scope inputs.simple, ok_bind, StateT.run_bind]
  generalize stepEq : (fun (_ : CheckedHeader) (_ : PUnit) => _) = step
  have act : ∀ (h : Header) cur, RecordScope s id cur → h.2.typeParams = [] →
      Signature s h → cur.callables.contains (headerKey h) = false →
      (step (checkedHeader h) .unit).run cur = .ok (.yield .unit, install id cur h) := by
    rintro ⟨o, f⟩ cur sc mono sig fresh
    change f.typeParams = [] at mono
    let mid := {cur with fnDefs := cur.fnDefs.insert (headerKey (o, f)) (f, 0)}
    have sc' : RecordScope s id mid :=
      ⟨⟨sc.plain.cur, sc.plain.root, sc.plain.subs, sc.plain.structs, sc.plain.types⟩,
        sc.other, sc.hit, sc.layout⟩
    have owner := (key_owner sc' sig).2
    obtain ⟨no, ret⟩ := signature_ty sc' (f.kind == .action) sig.2.1
    rw [← stepEq]
    dsimp only [checkedHeader]
    simp only [mono, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [StateT.run_bind, (key_owner sc sig).1, ok_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [fresh]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
      pure_bind]
    split
    · rename_i fair e
      change formulaResult f.ret = some fair at e
      dsimp only at no
      rw [no] at e
      contradiction
    rw [StateT.run_bind, owner, ok_bind]
    have params := sig.2.2
    dsimp only [Params] at params
    dsimp only at ret ⊢
    obtain ⟨fs, record⟩ := is_struct sc'
    split at params <;> try contradiction
    all_goals
      rename_i self ps
      rw [self, ps]
    case' h_2 =>
      have recv : receiver id o.isSome = some (.def_ id) := by rw [params]; rfl
      rw [recv] at ret ⊢
    case' h_3 =>
      have param := (signature_ty sc' true params).2
      simp only [List.forIn_cons, StateT.run_bind, param, ok_bind]
    all_goals
      simp only [List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind, ret, ok_bind]
      cases k : f.kind <;> simp only [install, callable, parameterTypes, k, self, ps] <;> try rfl
      erw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, record, ok_bind]
      simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  have loop := walk _ step act inputs.unique
    (fun h hh => ⟨inputs.mono h hh, inputs.typed h hh⟩) st scope (by simp [empty])
  rw [loop]
  rfl

private theorem outside (id : Nat) (hs : List Header) (st : St) (x : String)
    (fresh : x ∉ hs.map headerKey) :
    let last := hs.foldl (install id) st
    last.callables.get? x = st.callables.get? x ∧ last.fnDefs.get? x = st.fnDefs.get? x := by
  induction hs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons h hs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    obtain ⟨a, b⟩ := ih (install id st h) fresh.2
    exact ⟨a.trans (by simp [install, Std.HashMap.getElem?_insert, Ne.symm fresh.1]),
      b.trans (by simp [install, Std.HashMap.getElem?_insert, Ne.symm fresh.1])⟩

private theorem lookup (id : Nat) (hs : List Header) (st : St) (nd : (hs.map headerKey).Nodup)
    (h : Header) (mem : h ∈ hs) :
    let last := hs.foldl (install id) st
    last.callables.get? (headerKey h) = some (callable id h.2) ∧
      last.fnDefs.get? (headerKey h) = some (h.2, 0) := by
  induction hs generalizing st with
  | nil => contradiction
  | cons a hs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨x, y⟩ := outside id hs (install id st h) _ nd.1
      exact ⟨x.trans (by simp [install]), y.trans (by simp [install])⟩
    exact ih _ nd.2 tail

/-- The only changes are the two maps. Every declaration has its original
body and resolved signature, and both maps are empty off the source keys. -/
structure DeclaredCallables (s : Schema) (xs : List _root_.Surface.Item)
    (id : Nat) (before last : St) : Prop where
  run : Check.declareCallables.run before = .ok ((), last)
  inputs : Signatures s xs
  owner : RecordScope s id last
  ordered : last = (xs.flatMap headers).foldl (install id) before
  unchanged : last = {before with callables := last.callables, fnDefs := last.fnDefs}
  types : last.types = before.types
  names : last.names = before.names
  ctors : last.ctors = before.ctors
  installed : ∀ h ∈ xs.flatMap headers,
    last.callables.get? (headerKey h) = some (callable id h.2) ∧
    last.fnDefs.get? (headerKey h) = some (h.2, 0)
  absent : ∀ x ∉ (xs.flatMap headers).map headerKey,
    last.callables.get? x = none ∧ last.fnDefs.get? x = none

private theorem empty_maps (xs : List _root_.Surface.Item) (st : St) :
    let base := xs.foldl allocateItem st
    base.callables = st.callables ∧ base.fnDefs = st.fnDefs := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons i xs ih =>
    have same := ih (allocateItem st i)
    cases i <;> exact same

/-- The first five actual passes of Check.run succeed. The source alone
determines the declaration order and all lookups in the resulting maps. -/
theorem declare_callables {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
      let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
      let initial : St := { units, model, record := true }
      let base := f.ast.items.foldl allocateItem initial
      ∃ before last id,
        (do
          Check.declareTypes
          Check.declareConsts false
          Check.checkGivens
          Check.defineTypes
          Check.declareCallables : Check.M Unit).run initial = .ok ((), last) ∧
        DefinedTypes f.ast.items base before ∧
        DeclaredCallables src.layout f.ast.items id before last := by
  obtain ⟨f, mo, hf, hm, resolved, before, passes, tables⟩ := define_types v
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let initial : St := { units, model, record := true }
  have inputs := signature_inputs v hf
  obtain ⟨r, mem, name⟩ := inputs.record
  obtain ⟨id, _, hit, slot, fs, rfl, _⟩ := tables.installed _ mem r.name.text rfl
  rw [name] at hit slot
  have scope : RecordScope src.layout id before :=
    ⟨tables.scope, inputs.ordinaryName, hit, fs, slot⟩
  obtain ⟨calls, defs⟩ := empty_maps f.ast.items initial
  have empty : before.callables = {} := (congrArg St.callables tables.unchanged).trans calls
  have noDefs : before.fnDefs = {} := (congrArg St.fnDefs tables.unchanged).trans defs
  have us : before.units = units :=
    (congrArg St.units tables.unchanged).trans (definition_inputs v hf initial).1
  have items : before.units[0]!.file.items = f.ast.items := by rw [us]; rfl
  obtain ⟨_, hf', ord⟩ := wellFormed_file v.2.1
  rw [hf] at hf'
  cases hf'
  have run := declare scope (by rw [us]; rfl) empty (by rw [items]; exact ord) (by rw [items]; exact inputs)
  rw [items] at run
  let hs := f.ast.items.flatMap headers
  let last := hs.foldl (install id) before
  have same := frame id hs before
  have owner : RecordScope src.layout id last := by
    change RecordScope src.layout id (hs.foldl (install id) before)
    rw [same]
    exact ⟨⟨tables.scope.cur, tables.scope.root, tables.scope.subs, tables.scope.structs,
      tables.scope.types⟩, scope.other, hit, fs, slot⟩
  refine ⟨f, mo, hf, hm, resolved, before, last, id, ?_, tables, run, inputs, owner, rfl, same,
    (congrArg St.types same).trans rfl, (congrArg St.names same).trans rfl,
    (congrArg St.ctors same).trans rfl,
    lookup id hs before inputs.unique, ?_⟩
  · rw [← bind_assoc Check.checkGivens, ← bind_assoc (Check.declareConsts false),
        ← bind_assoc Check.declareTypes, StateT.run_bind, passes]
    exact run
  · intro x fresh
    obtain ⟨a, b⟩ := outside id hs before x fresh
    exact ⟨a.trans (by simp [empty]), b.trans (by simp [noDefs])⟩

end Pipeline.Surface.Tr.Fragment
