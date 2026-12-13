import Pipeline.Surface.Tr.FragmentSpecs

/-! # Experimental F0019 / #248, constants and callable body entry

The declaration passes leave no constants to check. The same headers
that supplied the signatures now supply the bodies in source order.
-/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

theorem no_constants (st : St) (empty : st.constOrder = []) :
    Check.defineConsts.run st = .ok ([], st) := by
  unfold Check.defineConsts
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [empty]
  rfl

/-- Ordinary and instance-keyed recording both start empty. A source
name can trigger lawCopy, so neither recording path can be discarded. -/
structure RecordingStart (st : St) : Prop where
  record : st.record = true
  within : st.within = none
  inMono : st.inMono = false
  synthetic : st.synthetic = false
  typed : st.typed = #[]
  types : st.tyAt = {}
  names : st.resAt = {}
  patterns : st.patTy = {}
  expected : st.wantAt = {}
  monoTypes : st.monoTy = {}
  monoNames : st.monoRes = {}
  monoPatterns : st.monoPat = {}
  monoExpected : st.monoWant = {}
  clashes : st.monoClash = {}
  dispatch : st.plain = []
  fields : st.plainFields = {}

private theorem allocated_empty (xs : List _root_.Surface.Item) (st : St)
    (order : st.constOrder = []) (pending : st.pending = []) (fresh : RecordingStart st) :
    let base := xs.foldl allocateItem st
    base.constOrder = [] ∧ base.pending = [] ∧ RecordingStart base := by
  induction xs generalizing st with
  | nil => exact ⟨order, pending, fresh⟩
  | cons i xs ih =>
    apply ih (allocateItem st i)
    · cases i <;> exact order
    · cases i <;> exact pending
    · cases fresh
      cases i <;> constructor <;> assumption

/-- The only possible initial local is a state value. Keep its source name
for both the independent environment and the checker scope. -/
def formalNames (f : _root_.Surface.FnItem) : List String :=
  if f.selfParam.isSome then ["self"] else f.params.map fun | .mk x _ _ => x.text

def BodyInput (s : Schema) (h : Header) : Prop :=
  let method := h.1.isSome
  let env := (formalNames h.2).map (·, SortTy.state)
  ∃ t, block s method (expr s method 16) env (h.2.kind == .action)
    (some (resultSort h.2)) h.2.body = some t ∧ t.ty = resultSort h.2

private theorem result_eq {ty : SortTy} {f : _root_.Surface.FnItem} {u : Unit}
    (h : (guard (ty == resultSort f) : Option Unit) = some u) : ty = resultSort f := by
  unfold resultSort at *
  split <;> rename_i k <;> simp only [k, ↓reduceIte] at h <;>
    cases ty <;> first | rfl | contradiction

private theorem body_input {s q o f n} (h : functionSize s q (Option.isSome o) f = some n) :
    BodyInput s (o, f) := by
  unfold functionSize at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, ps⟩ := h
  split at ps <;> try contradiction
  all_goals
    rename_i self args
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at ps
    first | obtain ⟨_, rfl, ps⟩ := ps | obtain ⟨_, _, _, rfl, ps⟩ := ps
    obtain ⟨_, _, t, checked, _, ok, _⟩ := ps
    refine ⟨t, ?_, result_eq ok⟩
    simp only [formalNames, self, args]
    exact checked

/-- Each callable in the file satisfies the independent block judgment
in its own parameter environment. -/
theorem body_inputs {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) :
    ∀ h ∈ f.ast.items.flatMap headers, BodyInput src.layout h := by
  have h := v.1
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, parts, rfl⟩ := h
  intro a ha
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨_, pi⟩ := each_success parts i hi
  cases i <;> simp only [headers, List.mem_nil_iff, List.mem_singleton] at ha <;> try contradiction
  · obtain ⟨fn, mem, rfl⟩ := List.mem_map.mp ha
    simp only [Option.bind_eq_some_iff] at pi
    obtain ⟨_, _, _, methods, _⟩ := pi
    obtain ⟨_, got⟩ := each_success methods fn mem
    exact body_input got
  · subst a
    exact body_input pi

/-- Check.defineCallable enters a method with Self even when it has no
receiver. Only a moved receiver binds the term self. -/
def bodyContext (id : Nat) (h : Header) : Check.Body :=
  { ctx := match h.2.kind with | .fn => .fn | .action => .action
    scopes := [(formalNames h.2).map (·, Check.Ty.def_ id, Check.Opaque.none)]
    owner := receiver id h.1.isSome
    hasSelf := h.2.selfParam.isSome
    selfTy := if h.2.selfParam.isSome then .def_ id else .bool }

def enterBody (id : Nat) (h : Header) (st : St) : St :=
  { st with
    within := some (headerKey h)
    synthetic := lawCopy h.1 h.2
    selfTy? := receiver id h.1.isSome
    body := bodyContext id h }

def leaveBody (outer inner : St) : St :=
  { inner with within := none, synthetic := false, selfTy? := outer.selfTy?, body := outer.body }

def checkBody (id : Nat) (f : _root_.Surface.FnItem) : Check.M Unit :=
  match f.kind with
  | .fn => do let _ ← Check.block f.body (some .bool)
  | .action => Check.stepBlock f.body (.def_ id)

private theorem catch_run {α : Type} {a : Check.M α} {k : Check.Diag → Check.M α} {t : St} :
    (tryCatch a k).run t = tryCatch (a.run t) (fun d => (k d).run t) := rfl

private theorem wrapped (st : St) (id : Nat) (h : Header) (act : Check.M Unit) :
    (do
      modify fun s => { s with within := some (headerKey h), synthetic := lawCopy h.1 h.2 }
      withSelfTy (receiver id h.1.isSome) (withBody (bodyContext id h) act)
      modify fun s => { s with within := none, synthetic := false } : Check.M Unit).run st =
      (act.run (enterBody id h st)).map (fun r => ((), leaveBody st r.2)) := by
  simp only [withSelfTy, withBody, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, pure_bind, catch_run]
  cases eq : act.run (enterBody id h st) with
  | ok r => cases r; unfold enterBody at eq; rw [eq]; rfl
  | error d => unfold enterBody at eq; rw [eq]; rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem param_plain {s : Schema} {m te} (h : s.resolve m te = some .state) :
    Check.Opaque.ofType te = .none := by
  unfold Schema.resolve at h
  obtain ⟨_, hx, _⟩ := Option.bind_eq_some_iff.mp h
  unfold typeName at hx
  split at hx <;> try contradiction
  rename_i p _
  cases p
  simp only [one, Option.bind_eq_bind] at hx
  split at hx <;> try contradiction
  simp [Check.Opaque.ofType, Check.Opaque.ofType.go, checkDepth]

/-- The checker looks up the declared signature and enters exactly the
source body. This equality includes the error case. -/
theorem callable_body {s id st} (scope : RecordScope s id st) {h : Header}
    (sig : Signature s h) (hit : st.callables.get? (headerKey h) = some (callable id h.2)) :
    (Check.defineCallable h.1 none h.2).run st =
      ((checkBody id h.2).run (enterBody id h st)).map (fun r => ((), leaveBody st r.2)) := by
  rcases h with ⟨o, f⟩
  obtain ⟨key, owner⟩ := key_owner scope sig
  rw [← wrapped, Check.defineCallable]
  dsimp only
  rw [StateT.run_bind, key, ok_bind, StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [hit]
  have ps := sig.2.2
  dsimp only [Params] at ps
  split at ps <;> try contradiction
  all_goals
    rename_i self args
    try have plain := param_plain ps
    cases k : f.kind <;>
      simp only [callable, parameterTypes, k, self, args, StateT.run_bind,
        pure_bind, owner, ok_bind, checkBody, bodyContext, formalNames] <;> try rfl
  all_goals simp [plain] <;> rfl

/-- The single-unit traversal, with the actual checker's error collection
and final drain. The accumulator lets us expose one body at a time. -/
def bodyLoop (hs : List Header) (ds : List Check.Diag) : Check.M (List Check.Diag) := do
  let mut errors := ds
  for (owner, iface, f) in hs.map checkedHeader do
    if let some e ← Check.collect (inUnit 0 (Check.defineCallable owner iface f)) then
      modify fun s => { s with within := none, inMono := false, synthetic := false }
      errors := errors ++ [e]
  return errors ++ (← drainPending)

private theorem single_loop {s id st} (scope : RecordScope s id st)
    (size : st.units.size = 1) (simple : ∀ i ∈ st.units[0]!.file.items, SimpleItem s i) :
    Check.defineCallables.run st = (bodyLoop (st.units[0]!.file.items.flatMap headers) []).run st := by
  have items := run_root _ _ st st scope.plain.cur scope.plain.cur (fn_items scope simple)
  unfold Check.defineCallables
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons, StateT.run_bind, StateT.run_bind,
    StateT.run_bind, items, ok_bind]
  unfold bodyLoop
  simp only [StateT.run_bind, StateT.run_pure, pure_bind, List.forIn_nil, bind_assoc]
  rfl

private theorem drain_empty (st : St) (empty : st.pending = []) :
    drainPending.run st = .ok ([], st) := by
  unfold drainPending
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
  rw [steps, List.range'_succ, List.forIn_cons]
  simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, pure_bind, empty]
  rfl

theorem bodyLoop_nil (st : St) (ds : List Check.Diag) (empty : st.pending = []) :
    (bodyLoop [] ds).run st = .ok (ds, st) := by
  simp only [bodyLoop, List.map_nil, List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind,
    drain_empty st empty, ok_bind, List.append_nil]
  rfl

private theorem collect_root (st : St) (cur : st.cur = 0) (act : Check.M Unit) :
    (Check.collect (inUnit 0 act)).run st =
      match act.run st with
      | .ok (_, t) => .ok (none, {t with cur := 0})
      | .error d => .ok (some (if d.file.isNone then {d with file := some st.units[0]!.path}
                               else d), st) := by
  have update : {st with cur := 0} = st := by rw [← cur]
  simp only [Check.collect, inUnit, catch_run, StateT.run_bind, StateT.run_get,
    StateT.run_modify, StateT.run_pure, pure_bind, update, cur]
  cases act.run st with
  | ok r => cases r; rfl
  | error d => rfl

/-- One step of the ordered pass. A failed block contributes its diagnostic
and the checker continues from the restored state. Successful blocks retain
their recordings for later bodies. -/
theorem bodyLoop_cons {s id st} (scope : RecordScope s id st) {h : Header}
    (sig : Signature s h) (hit : st.callables.get? (headerKey h) = some (callable id h.2))
    (hs : List Header) (ds : List Check.Diag) :
    (bodyLoop (h :: hs) ds).run st =
      match (checkBody id h.2).run (enterBody id h st) with
      | .ok (_, t) => (bodyLoop hs ds).run {leaveBody st t with cur := 0}
      | .error d =>
        let e := if d.file.isNone then {d with file := some st.units[0]!.path} else d
        (bodyLoop hs (ds ++ [e])).run {st with within := none, inMono := false, synthetic := false} := by
  unfold bodyLoop
  simp only [List.map_cons, checkedHeader]
  rw [List.forIn_cons, StateT.run_bind, StateT.run_bind]
  rw [StateT.run_bind, collect_root st scope.plain.cur, callable_body scope sig hit]
  cases (checkBody id h.2).run (enterBody id h st) with
  | ok r => cases r; rfl
  | error d => rfl

/-- State after the constant pass. No conclusion about block success is
built into the inputs to the callable traversal. -/
structure BodyStart (s : Schema) (xs : List _root_.Surface.Item) (id : Nat) (st : St) : Prop where
  order : st.constOrder = []
  constants : Check.defineConsts.run st = .ok ([], st)
  pending : st.pending = []
  fresh : RecordingStart st
  owner : RecordScope s id st
  items : Check.fnItems.run st = .ok ((xs.flatMap headers).map checkedHeader, st)
  traversal : Check.defineCallables.run st = (bodyLoop (xs.flatMap headers) []).run st
  inputs : ∀ h ∈ xs.flatMap headers, BodyInput s h ∧ Signature s h ∧
    st.callables.get? (headerKey h) = some (callable id h.2) ∧
    st.fnDefs.get? (headerKey h) = some (h.2, 0)

/-- Independent validity supplies the exact eight-pass prefix, including
an empty diagnostic list, and the inputs to both cases of body checking. -/
theorem define_consts {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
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
          Check.declareSpecs
          Check.defineConsts : Check.M (List Check.Diag)).run initial = .ok ([], last) ∧
        DefinedTypes f.ast.items base defined ∧
        DeclaredCallables src.layout f.ast.items id defined calls ∧
        DeclaredSpecs f.ast.items mo sp calls last ∧
        Selects sp.entries "init" src.init false ∧ Selects sp.entries "next" src.next false ∧
        BodyStart src.layout f.ast.items id last := by
  obtain ⟨f, mo, hf, hm, resolved, defined, calls, last, id, sp, passes, tables,
    declared, specs, init, next⟩ := declare_specs v
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let initial : St := { units, model, record := true }
  obtain ⟨allocated, queue, fresh⟩ := allocated_empty f.ast.items initial rfl rfl (by
    constructor <;> rfl)
  have order : last.constOrder = [] := by
    rw [specs.written, declared.unchanged, tables.unchanged]; exact allocated
  have pending : last.pending = [] := by
    rw [specs.written, declared.unchanged, tables.unchanged]; exact queue
  have recording : RecordingStart last := by
    rw [specs.written, declared.unchanged, tables.unchanged]
    cases fresh
    constructor <;> assumption
  have us : last.units = units := (congrArg St.units specs.written).trans
    ((congrArg St.units declared.unchanged).trans
      ((congrArg St.units tables.unchanged).trans (definition_inputs v hf initial).1))
  have items : last.units[0]!.file.items = f.ast.items := by rw [us]; rfl
  have simple : ∀ i ∈ last.units[0]!.file.items, SimpleItem src.layout i := by
    rw [items]; exact declared.inputs.simple
  have owner : RecordScope src.layout id last := by
    rw [specs.written]
    have old := declared.owner
    exact ⟨⟨old.plain.cur, old.plain.root, old.plain.subs, old.plain.structs, old.plain.types⟩,
      old.other, old.hit, old.layout⟩
  have constants := no_constants last order
  refine ⟨f, mo, hf, hm, resolved, defined, calls, last, id, sp, ?_, tables, declared, specs,
    init, next, order, constants, pending, recording, owner, ?_, ?_, ?_⟩
  · rw [← bind_assoc Check.declareDerived, ← bind_assoc Check.declareCallables,
        ← bind_assoc Check.defineTypes, ← bind_assoc Check.checkGivens,
        ← bind_assoc (Check.declareConsts false), ← bind_assoc Check.declareTypes,
        StateT.run_bind, passes]
    exact constants
  · rw [fn_items owner simple, items]
  · rw [single_loop owner (by rw [us]; rfl) simple, items]
  · intro h mem
    rw [specs.callables, specs.fnDefs]
    exact ⟨body_inputs v hf h mem, declared.inputs.typed h mem, declared.installed h mem⟩

end Pipeline.Surface.Tr.Fragment
