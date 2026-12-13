import Pipeline.Surface.Tr.FragmentCallables

/-! # Experimental F0019 / #248, derived fields and the selected spec

The record contributes no derived methods. The spec pass installs the
single source declaration at unit zero, independently of its file position.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

/-- Empty derived lists make the entire pass a no-op, including the
temporary change of unit around its item loop. -/
theorem declare_derived (st : St) (size : st.units.size = 1) (cur : st.cur = 0)
    (empty : ∀ r, .struct r ∈ st.units[0]!.file.items → r.derived = []) :
    Check.declareDerived.run st = .ok ((), st) := by
  unfold Check.declareDerived
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize stepEq : (fun (i : _root_.Surface.Item) (_ : PUnit) => _) = step
  have loop (xs : List _root_.Surface.Item)
      (allEmpty : ∀ r, .struct r ∈ xs → r.derived = []) :
      (forIn xs PUnit.unit step).run st = .ok (.unit, st) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have skip : (step i .unit).run st = .ok (.yield .unit, st) := by
        rw [← stepEq]
        cases i <;> try rfl
        rename_i r
        dsimp only
        rw [allEmpty r (.head _)]
        rfl
      rw [List.forIn_cons, StateT.run_bind, skip]
      exact ih fun r mem => allEmpty r (.tail _ mem)
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root () _ st st cur cur]
  · rfl
  · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure, pure_bind, cur, StateT.run_bind, loop _ empty]
    rfl

private def specOf : _root_.Surface.Item → Option _root_.Surface.SpecItem
  | .spec sp => some sp
  | _ => none

private def putSpec (st : St) (sp : _root_.Surface.SpecItem) : St :=
  {st with specs := st.specs.insert sp.name.text (sp, 0)}

private theorem spec_pass (st : St) (size : st.units.size = 1)
    (root : st.units[0]!.pre = "") (empty : st.specs = {})
    (sp : _root_.Surface.SpecItem) (single : st.units[0]!.file.items.filterMap specOf = [sp]) :
    Check.declareSpecs.run st = .ok ((), putSpec st sp) := by
  unfold Check.declareSpecs
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons,
    StateT.run_bind, StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  generalize stepEq : (fun (i : _root_.Surface.Item) (_ : PUnit) => _) = step
  have skip (i : _root_.Surface.Item) (absent : specOf i = none) (s : St) :
      (step i .unit).run s = .ok (.yield .unit, s) := by
    rw [← stepEq]
    cases i <;> first | rfl | contradiction
  have write : (step (.spec sp) .unit).run st = .ok (.yield .unit, putSpec st sp) := by
    rw [← stepEq]
    simp [StateT.run_bind, empty, root, putSpec]
    rfl
  have after (xs : List _root_.Surface.Item) (h : xs.filterMap specOf = []) :
      (forIn xs PUnit.unit step).run (putSpec st sp) = .ok (.unit, putSpec st sp) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.filterMap_cons] at h
      cases e : specOf i <;> rw [e] at h <;> try contradiction
      rw [List.forIn_cons, StateT.run_bind, skip i e]
      exact ih h
  have loop (xs : List _root_.Surface.Item) (h : xs.filterMap specOf = [sp]) :
      (forIn xs PUnit.unit step).run st = .ok (.unit, putSpec st sp) := by
    induction xs with
    | nil => contradiction
    | cons i xs ih =>
      rw [List.filterMap_cons] at h
      rw [List.forIn_cons, StateT.run_bind]
      cases e : specOf i with
      | none =>
        rw [e] at h
        rw [skip i e]
        exact ih h
      | some x =>
        simp only [e, List.cons.injEq] at h
        obtain ⟨rfl, rest⟩ := h
        cases i <;> try contradiction
        cases e
        rw [write]
        exact after xs rest
  rw [StateT.run_bind, loop _ single]
  rfl

private theorem requested_spec {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) {mo : ModelItem} (hm : Effects.models f.ast = [mo]) :
    ∃ sp p, f.ast.items.filterMap specOf = [sp] ∧
      (mo.entries.filterMap fun | .spec path _ => some path | _ => none) = [p] ∧
      one p = some sp.name.text := by
  have h := v.1
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i sp hs
  split at h <;> try contradiction
  rename_i model models
  have eq : model = mo := List.singleton_inj.mp (models.symm.trans hm)
  subst model
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, req, _⟩ := h
  unfold requests at req
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp req
  dsimp only at rest
  split at rest <;> try contradiction
  rename_i p hp
  obtain ⟨_, name, _⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨sp, p, hs, hp, ?_⟩
  by_cases eq : one p = some sp.name.text
  · exact eq
  simp [guard, failure, eq] at name

private theorem requested_lookup {st : St} (cur : st.cur = 0) (root : st.units[0]!.pre = "")
    {sp : _root_.Surface.SpecItem} {p : _root_.Surface.Path}
    (name : one p = some sp.name.text)
    (hit : st.specs.get? sp.name.text = some (sp, 0)) :
    (Check.findSpec p).run st = .ok ((sp, 0), st) := by
  unfold one at name
  split at name <;> try contradiction
  rename_i x path
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp name
  have text : x.text = sp.name.text := Option.some.inj eq
  simp [Check.findSpec, Check.qualify, Check.scopedPath, Check.scopedPath.go,
    StateT.run_bind, cur, path, text, root]
  rw [show st.specs[sp.name.text]? = some (sp, 0) by simpa using hit]
  rfl

private theorem allocated_settings (xs : List _root_.Surface.Item) (st : St) :
    let base := xs.foldl allocateItem st
    base.derived = st.derived ∧ base.specs = st.specs ∧ base.model = st.model := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i xs ih =>
    have same := ih (allocateItem st i)
    cases i <;> exact same

/-- The selected spec is installed intact at unit zero. No other key is
present. The checker resolves the model's own path to this declaration. -/
structure DeclaredSpecs (xs : List _root_.Surface.Item) (mo : ModelItem)
    (sp : _root_.Surface.SpecItem) (before last : St) : Prop where
  model : last.model = ⟨mo.name, mo.span, mo.entries⟩
  single : (xs.filterMap fun | .spec s => some s | _ => none) = [sp]
  derived : Check.declareDerived.run before = .ok ((), before)
  run : Check.declareSpecs.run before = .ok ((), last)
  empty : before.specs = {}
  written : last = {before with specs := before.specs.insert sp.name.text (sp, 0)}
  hit : last.specs.get? sp.name.text = some (sp, 0)
  absent : ∀ x, x ≠ sp.name.text → last.specs.get? x = none
  selected : ∃ p, (mo.entries.filterMap fun | .spec path _ => some path | _ => none) = [p] ∧
    one p = some sp.name.text ∧ (Check.findSpec p).run last = .ok ((sp, 0), last)
  noDerived : last.derived = []
  types : last.types = before.types
  typeUnits : last.typeUnits = before.typeUnits
  names : last.names = before.names
  ctors : last.ctors = before.ctors
  callables : last.callables = before.callables
  fnDefs : last.fnDefs = before.fnDefs

private theorem install_spec {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) {mo : ModelItem} (hm : Effects.models f.ast = [mo])
    {st : St} (size : st.units.size = 1) (items : st.units[0]!.file.items = f.ast.items)
    (cur : st.cur = 0) (root : st.units[0]!.pre = "")
    (empty : st.specs = {}) (noneDerived : st.derived = [])
    (model : st.model = ⟨mo.name, mo.span, mo.entries⟩)
    (simple : ∀ i ∈ f.ast.items, SimpleItem src.layout i) :
    ∃ sp last, DeclaredSpecs f.ast.items mo sp st last := by
  obtain ⟨sp, p, single, path, name⟩ := requested_spec v hf hm
  have derived := declare_derived st size cur (by
    rw [items]
    exact fun r mem => simple (.struct r) mem)
  have run := spec_pass st size root empty sp (by rw [items]; exact single)
  have hit : (putSpec st sp).specs.get? sp.name.text = some (sp, 0) := by simp [putSpec]
  refine ⟨sp, putSpec st sp, model, single, derived, run, empty, rfl, hit, ?_,
    ⟨p, path, name, requested_lookup (st := putSpec st sp) cur root name hit⟩,
    noneDerived, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro x ne
  simp [putSpec, Ne.symm ne, empty]

/-- All seven declaration passes of Check.run succeed from independent
validity. The spec and callable tables refer to the original declarations. -/
theorem declare_specs {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo, g.files = [f] ∧ Effects.models f.ast = [mo] ∧
      Check.resolveModel f.ast m = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
      let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
      let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
      let initial : St := { units, model, record := true }
      let base := f.ast.items.foldl allocateItem initial
      ∃ defined calls last id sp,
        (do
          Check.declareTypes
          Check.declareConsts false
          Check.checkGivens
          Check.defineTypes
          Check.declareCallables
          Check.declareDerived
          Check.declareSpecs : Check.M Unit).run initial = .ok ((), last) ∧
        DefinedTypes f.ast.items base defined ∧
        DeclaredCallables src.layout f.ast.items id defined calls ∧
        DeclaredSpecs f.ast.items mo sp calls last ∧
        Selects sp.entries "init" src.init false ∧ Selects sp.entries "next" src.next false := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, id, passes, tables, declared⟩ :=
    declare_callables v
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let initial : St := { units, model, record := true }
  obtain ⟨noDerived, noSpecs, sameModel⟩ := allocated_settings f.ast.items initial
  have us : calls.units = units := (congrArg St.units declared.unchanged).trans
    ((congrArg St.units tables.unchanged).trans (definition_inputs v hf initial).1)
  have empty : calls.specs = {} := (congrArg St.specs declared.unchanged).trans
    ((congrArg St.specs tables.unchanged).trans noSpecs)
  have derived : calls.derived = [] := (congrArg St.derived declared.unchanged).trans
    ((congrArg St.derived tables.unchanged).trans noDerived)
  have settings : calls.model = model := (congrArg St.model declared.unchanged).trans
    ((congrArg St.model tables.unchanged).trans sameModel)
  obtain ⟨sp, last, specs⟩ := install_spec v hf hm (st := calls)
    (by rw [us]; rfl) (by rw [us]; rfl) declared.owner.plain.cur declared.owner.plain.root
    empty derived settings declared.inputs.simple
  obtain ⟨_, selected, _, unique, _, init, next, _⟩ := request_paths v hf
  have eq : selected = sp := List.singleton_inj.mp (unique.symm.trans specs.single)
  subst selected
  refine ⟨f, mo, hf, hm, resolved, defined, calls, last, id, sp, ?_, tables, declared,
    specs, init, next⟩
  rw [← bind_assoc Check.defineTypes, ← bind_assoc Check.checkGivens,
    ← bind_assoc (Check.declareConsts false), ← bind_assoc Check.declareTypes,
    StateT.run_bind, passes]
  change (Check.declareDerived >>= fun _ => Check.declareSpecs).run calls = _
  rw [StateT.run_bind, specs.derived]
  exact specs.run

end Pipeline.Surface.Tr.Fragment
