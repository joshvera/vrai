import Pipeline.Surface.Tr.FragmentCompare

/-! # Experimental F0019 / #248, lowering the capture model -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- Building the file order never changes the checker, even with repeated paths. -/
theorem first_error_nil (st : St) :
    (Check.firstError []).run st = .ok (none, st) := by
  unfold Check.firstError
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, ← Array.forIn_toList]
  generalize stepEq : (fun (u : SrcUnit) (_ : List String) => _) = step
  have walk (xs : List SrcUnit) (files : List String) :
      ∃ ys, (forIn xs files step).run st = .ok (ys, st) := by
    induction xs generalizing files with
    | nil => exact ⟨_, rfl⟩
    | cons u xs ih =>
      rw [List.forIn_cons, StateT.run_bind]
      rw [← stepEq] at *
      dsimp only
      split <;> exact ih _
  obtain ⟨ys, h⟩ := walk st.units.toList []
  rw [h]
  rfl

namespace Capture
open Witness

/-- The state needed to resolve a method in this single unprefixed unit. -/
structure Root (st : St) : Prop where
  cur : st.cur = 0
  root : st.units[0]!.pre = ""
  uses : st.units[0]!.uses = []
  record : st.record = true
  mono : st.inMono = false
  synthetic : st.synthetic = false
  /-- No trait selection can redirect a two-segment method reference. -/
  dispatch : st.plain = []

def resolve (st : St) (lo hi : Nat) (fn : String) : St :=
  {st with resAt := st.resAt.insert (0,lo,hi) (.fn fn),
           resClash := st.afterRes none 0 lo hi (.fn fn)}

variable {st : St} {id : Nat}

theorem Root.resolve (r : Root st) (lo hi : Nat) (fn : String) :
    Root (Capture.resolve st lo hi fn) :=
  ⟨r.cur, r.root, r.uses, r.record, r.mono, r.synthetic, r.dispatch⟩

theorem method_ref (r : Root st) (x : String) (lo hi : Nat) (what : String) {c}
    (hit : st.callables.get? ("S::" ++ x) = some c) :
    (Check.callable (methodRef x lo hi) what).run st =
      .ok (("S::" ++ x, c), resolve st lo hi ("S::" ++ x)) := by
  have key : (Check.qualify ⟨[ident "S" lo, ident x (lo+3)], lo, hi⟩).run st =
      .ok ("S::" ++ x, st) := by
    simp [qualify, scopedPath, scopedPath.go, StateT.run_bind, r.cur, r.uses, r.dispatch, r.root, ident]
    rfl
  have note : (noteRes ⟨lo,hi⟩ (.fn ("S::" ++ x))).run st =
      .ok ((), resolve st lo hi ("S::" ++ x)) := by
    simp [noteRes, StateT.run_bind, r.cur, r.record, r.mono, r.synthetic, resolve]
    rfl
  simp only [Check.callable, methodRef, Expr.k, StateT.run_bind, key, ok_bind, note,
    StateT.run_get, pure_bind]
  change (match st.callables.get? ("S::" ++ x) with
    | some c => pure ("S::" ++ x, c)
    | none => err _ _ : Check.M _).run _ = _
  rw [hit]
  rfl

structure Ready (id : Nat) (st : St) : Prop extends Root st where
  entries : st.model.entries = model.entries
  selected : st.specs.get? "behavior" = some (spec, 0)
  init : st.callables.get? "S::start" = some (.action [] (.def_ id))
  next : st.callables.get? "S::step" = some (.action [.def_ id] (.def_ id))
  invariant : st.callables.get? "S::safe" = some (.fn [.def_ id] .bool)
  constraint : st.callables.get? "S::allowed" = some (.fn [.def_ id] .bool)

def settings : List (String × _root_.Surface.Expr) :=
  [("init", methodRef "start" 338 346), ("next", methodRef "step" 355 362)]

theorem spec_settings (st : St) :
    (Check.specSettings spec 0).run st = .ok (settings, st) := by
  rfl

theorem find_spec (r : Ready id st) :
    (Check.findSpec (path "behavior" 390)).run st = .ok ((spec, 0), st) := by
  simp [Check.findSpec, qualify, scopedPath, scopedPath.go, StateT.run_bind,
    r.cur, r.root, path, ident]
  rw [show st.specs["behavior"]? = some (spec, 0) by simpa using r.selected]
  rfl

def actionRefs (st : St) : St :=
  resolve (resolve st 338 346 "S::start") 355 362 "S::step"

theorem behavior_ok (r : Ready id st) :
    (Check.behavior settings "spec" spec.name).run st =
      .ok (("S::start", "S::step", .def_ id), actionRefs st) := by
  have i := method_ref r.toRoot "start" 338 346 "init" r.init
  have n := method_ref (r.toRoot.resolve 338 346 "S::start") "step" 355 362 "next" r.next
  simp only [Check.behavior, settings, List.lookup, beq_self_eq_true,
    show ("next" == "init") = false by decide, StateT.run_bind, i, ok_bind]
  simp [n, ok_bind]
  rfl

def info : ModelInfo := {invariants := ["S::safe"], deadlock := true}

def stateSet (id : Nat) (st : St) : St := {actionRefs st with stateTy := some (.def_ id)}

def lowered (id : Nat) (st : St) : St :=
  resolve (resolve (stateSet id st) 450 457 "S::safe") 419 429 "S::allowed"

private def modelSettings : List (String × _root_.Surface.Expr) :=
  [("constraints", .mk (.seq [methodRef "allowed" 419 429]) ⟨418,430⟩),
   ("invariants", .mk (.seq [methodRef "safe" 450 457]) ⟨449,458⟩),
   ("deadlock", .mk (.bool true) ⟨475,479⟩)]

private theorem root_set (r : Ready id st) : Root (stateSet id st) := by
  unfold stateSet actionRefs resolve
  exact ⟨r.cur, r.root, r.uses, r.record, r.mono, r.synthetic, r.dispatch⟩

private theorem one_predicate {f : _root_.Surface.Expr → List String → Check.M (ForInStep (List String))}
    {e names t} (run : (f e []).run st = .ok (.yield names, t)) (p : Span) :
    (forIn (Check.listOf (.mk (.seq [e]) p)) [] f).run st = .ok (names, t) := by
  change (forIn [e] [] f).run st = _
  rw [List.forIn_cons, StateT.run_bind, run]
  rfl

theorem requested_invariant (r : Ready id st) :
    (Check.callable (methodRef "safe" 450 457) "invariants").run (stateSet id st) =
    .ok (("S::safe", .fn [.def_ id] .bool), resolve (stateSet id st) 450 457 "S::safe") := by
  apply method_ref (root_set r) "safe"
  unfold stateSet actionRefs resolve
  exact r.invariant

theorem requested_constraint (r : Ready id st) :
    (Check.callable (methodRef "allowed" 419 429) "constraints").run
      (resolve (stateSet id st) 450 457 "S::safe") =
    .ok (("S::allowed", .fn [.def_ id] .bool), lowered id st) := by
  apply method_ref ((root_set r).resolve 450 457 "S::safe") "allowed"
  unfold stateSet actionRefs resolve
  exact r.constraint

/-- Run the actual settings scan, spec lookup, action checks and both predicate
checks. There are no fairness requests or refinements in this model. -/
theorem lower_model (r : Ready id st) :
    (Check.lowerModel false).run st = .ok (info, lowered id st) := by
  unfold Check.lowerModel
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  rw [StateT.run_bind, show (st, st).1.model.entries = model.entries from r.entries]
  generalize stepEq : (fun (e : _root_.Surface.ModelEntry) (_ : ModelInfo × _ × _ × _) => _) = step
  have scan : (forIn model.entries ({}, [], none, []) step).run st =
      .ok (({}, modelSettings, some (path "behavior" 390), []), st) := by
    rw [← stepEq]
    rfl
  rw [scan, ok_bind]
  clear stepEq scan step
  rw [StateT.run_bind]
  generalize testEq : (fun (key : String) (_ : PUnit) => _) = test
  have direct : (forIn ["init", "next", "fairness"] PUnit.unit test).run st =
      .ok (.unit, st) := by rw [← testEq]; rfl
  rw [direct, ok_bind, StateT.run_bind, find_spec r, ok_bind,
    StateT.run_bind, spec_settings, ok_bind, pure_bind]
  clear direct testEq test
  have acts := run_root _ _ _ _ r.cur (show (actionRefs st).cur = 0 from r.cur) (behavior_ok r)
  rw [StateT.run_bind, acts, ok_bind, StateT.run_bind, StateT.run_modify, pure_bind]
  -- Evaluate the absent optional settings up to the first predicate.
  erw [StateT.run_bind, StateT.run_bind]
  generalize invEq : (fun (e : _root_.Surface.Expr) (_ : List String) => _) = inv
  have safeRun : (inv (methodRef "safe" 450 457) []).run (stateSet id st) =
      .ok (.yield ["S::safe"], resolve (stateSet id st) 450 457 "S::safe") := by
    rw [← invEq, StateT.run_bind, requested_invariant r, ok_bind]
    simp
    rfl
  erw [one_predicate safeRun, ok_bind]
  clear safeRun invEq inv
  erw [StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_bind]
  generalize allowEq : (fun (e : _root_.Surface.Expr) (_ : List String) => _) = allow
  have allowRun : (allow (methodRef "allowed" 419 429) []).run
      (resolve (stateSet id st) 450 457 "S::safe") =
      .ok (.yield ["S::allowed"], lowered id st) := by
    rw [← allowEq, StateT.run_bind, requested_constraint r, ok_bind]
    simp
    rfl
  erw [one_predicate allowRun, ok_bind]
  clear allowRun allowEq allow
  erw [StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_pure,
    pure_bind, StateT.run_bind]
  have cur : (lowered id st).cur = 0 := by
    unfold lowered stateSet actionRefs resolve
    exact r.cur
  -- The spec's empty fairness loop runs in the original unit.
  rw [run_root () _ (lowered id st) _ cur cur]
  · rw [ok_bind, StateT.run_bind, List.forIn_nil, StateT.run_pure, pure_bind]
    rfl
  · rfl

variable {x : String} {eid : Nat}

/-- The selected spec, entries and empty import list all come from the
same eight passes that supplied the checked bodies. -/
private theorem selected_model {src f mo} (v : Valid (graph x) "demo" src)
    (hf : (graph x).files = [f]) (hm : Effects.models f.ast = [mo])
    (run : declarationRun (graph x) f mo = .ok ([], st)) :
    st.units[0]!.uses = [] ∧ st.model.entries = model.entries ∧
    st.specs.get? "behavior" = some (spec, 0) := by
  obtain ⟨file, m, files, models, _, defined, calls, t, _, sp, passes, tables,
    declared, specs, _⟩ := define_consts v
  obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
  obtain rfl := List.singleton_inj.mp (models.symm.trans hm)
  have eq : t = st := (Prod.mk.inj (Except.ok.inj (passes.symm.trans run))).2
  subst t
  have fileEq : file = (graph x).files[0]'(by change 0 < 1; decide) :=
    List.singleton_inj.mp files.symm
  have modelEq : m = model := by
    rw [fileEq] at models
    exact List.singleton_inj.mp models.symm
  have specEq : sp = spec := by
    have single := specs.single
    rw [fileEq] at single
    exact List.singleton_inj.mp single.symm
  subst sp
  refine ⟨?_, ?_, specs.hit⟩
  · rw [specs.written, declared.unchanged, tables.unchanged, fileEq]
    rfl
  · rw [specs.model, modelEq]

theorem ready_to_lower {src f mo} (v : Valid (graph x) "demo" src)
    (hf : (graph x).files = [f]) (hm : Effects.models f.ast = [mo])
    (run : declarationRun (graph x) f mo = .ok ([], st))
    (entry : BodyStart src.layout f.ast.items id st)
    (order : f.ast.items.flatMap headers = start x :: header x :: predicates x) (eid : Nat) :
    Ready id (result x id eid st) := by
  obtain ⟨uses, entries, selected⟩ := selected_model v hf hm run
  have installed := entry.inputs
  rw [order] at installed
  have initHit := (installed (start x) (.head _)).2.2.1
  have stepHit := (installed (header x) (.tail _ (.head _))).2.2.1
  have permitHit := (installed allowed (.tail _ (.tail _ (.head _)))).2.2.1
  have safeHit := (installed safe (.tail _ (.tail _ (.tail _ (.head _))))).2.2.1
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [result, compared, permitted, after, finish, leaveBody, written,
      defaulted, used, tagged, bound, IntRecord.finish, IntRecord.written,
      saveType, enterBody, law, Bool.false_eq_true, ↓reduceIte]
  · exact entry.owner.plain.root
  · exact uses
  · exact entry.fresh.record
  · exact entry.fresh.inMono
  · exact entry.fresh.dispatch
  · exact entries
  · exact selected
  · exact initHit
  · exact stepHit
  · exact safeHit
  · exact permitHit

/-- The checker records the constraint as well as the invariant, although
only the invariant appears in ModelInfo. -/
def ResolvedRefs (t : St) : Prop :=
  t.resAt.get? (0,338,346) = some (.fn "S::start") ∧
  t.resAt.get? (0,355,362) = some (.fn "S::step") ∧
  t.resAt.get? (0,450,457) = some (.fn "S::safe") ∧
  t.resAt.get? (0,419,429) = some (.fn "S::allowed")

theorem resolved_refs (id : Nat) (st : St) : ResolvedRefs (lowered id st) := by
  simp only [ResolvedRefs, lowered, stateSet, actionRefs, resolve, Std.HashMap.get?_insert,
    beq_iff_eq, Prod.mk.injEq]
  simp

theorem keep_bodies (saved : Recorded x id eid st) :
    Recorded x id eid (lowered id st) := by
  simp only [Recorded, lowered, stateSet, actionRefs, resolve, Std.HashMap.get?_insert,
    beq_iff_eq, Prod.mk.injEq]
  simpa [Recorded] using saved

theorem lower_frame (id : Nat) (st : St) :
    let last := lowered id st
    last.stateTy = some (.def_ id) ∧ last.pending = st.pending ∧ last.typed = st.typed ∧
    last.tyAt = st.tyAt ∧ last.wantAt = st.wantAt := by
  simp only [lowered, stateSet, actionRefs, resolve, and_self]

theorem lower_root (r : Ready id st) :
    (inUnit 0 (lowerModel false)).run st = .ok (info, lowered id st) :=
  run_root _ _ _ _ r.cur (by unfold lowered stateSet actionRefs resolve; exact r.cur)
    (lower_model r)

private theorem drain (empty : st.pending = []) : drainPending.run st = .ok ([], st) := by
  have h := bodyLoop_nil st [] empty
  simp only [bodyLoop, List.map_nil, List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind] at h
  cases run : drainPending.run st with
  | error e => rw [run] at h; contradiction
  | ok p =>
    cases p
    rw [run, ok_bind, List.nil_append] at h
    exact h

def initial (g : Graph) (f : SourceFile) (mo : ModelItem) : St :=
  {units := #[⟨f.ast, g.entry, "", none, []⟩]
   model := ⟨mo.name, mo.span, mo.entries⟩
   record := true}

/-- Factor the production run at its remaining recursion check. In
particular, any diagnostic from that check is still returned. -/
theorem run_to_recursion_of_info {g f mo t u} {info : ModelInfo}
    (decl : declarationRun g f mo = .ok ([], st))
    (bodies : Check.defineCallables.run st = .ok ([], t))
    (modelRun : (inUnit 0 (lowerModel false)).run t = .ok (info, u))
    (empty : u.pending = []) :
    (Check.run false).run (initial g f mo) =
      (do markRecursion; pure info : Check.M ModelInfo).run u := by
  unfold Check.run initial
  unfold declarationRun at decl
  rw [← bind_assoc Check.declareSpecs, ← bind_assoc Check.declareDerived,
    ← bind_assoc Check.declareCallables, ← bind_assoc Check.defineTypes,
    ← bind_assoc Check.checkGivens, ← bind_assoc (Check.declareConsts false),
    ← bind_assoc Check.declareTypes, StateT.run_bind, decl, ok_bind,
    StateT.run_bind, bodies, ok_bind, StateT.run_bind, List.nil_append, first_error_nil,
    ok_bind, StateT.run_bind, modelRun, ok_bind, StateT.run_bind, drain empty, ok_bind,
    StateT.run_bind, first_error_nil, ok_bind]

theorem run_to_recursion {g f mo t u}
    (decl : declarationRun g f mo = .ok ([], st))
    (bodies : Check.defineCallables.run st = .ok ([], t))
    (modelRun : (inUnit 0 (lowerModel false)).run t = .ok (info, u))
    (empty : u.pending = []) :
    (Check.run false).run (initial g f mo) =
      (do markRecursion; pure info : Check.M ModelInfo).run u :=
  run_to_recursion_of_info decl bodies modelRun empty

/-- Both diagnostic checks, the lowerer's complete result and the exact
remaining checker computation for the capture graph. -/
def Lowered (x : String) (src : Source) : Prop :=
  ∃ f mo id eid st, (graph x).files = [f] ∧ Effects.models f.ast = [mo] ∧
    Check.resolveModel f.ast "demo" = .ok ⟨mo.name, mo.span, mo.entries⟩ ∧
    declarationRun (graph x) f mo = .ok ([], st) ∧ BodyStart src.layout f.ast.items id st ∧
    st.types[id]? = some ⟨src.layout.state, state⟩ ∧
    let checked := result x id eid st
    let last := lowered id checked
    Check.defineCallables.run st = .ok ([], checked) ∧
    (firstError []).run checked = .ok (none, checked) ∧ Ready id checked ∧
    (lowerModel false).run checked = .ok (info, last) ∧
    (inUnit 0 (lowerModel false)).run checked = .ok (info, last) ∧
    last.stateTy = some (.def_ id) ∧ last.pending = [] ∧
    drainPending.run last = .ok ([], last) ∧ (firstError []).run last = .ok (none, last) ∧
    ResolvedRefs last ∧ Recorded x id eid last ∧ PredicateTypes id last ∧
    last.typed = trace st.units[0]!.path x id eid ∧ last.wantAt = checked.wantAt ∧
    (Check.run false).run (initial (graph x) f mo) =
      (do markRecursion; pure info : Check.M ModelInfo).run last

theorem through_lower {src} (v : Valid (graph x) "demo" src) : Lowered x src := by
  obtain ⟨f, mo, id, eid, st, hf, hm, resolved, run, entry, order, slot, _, _, _, _,
    bodies, empty, _, _, saved, types, postorder⟩ := define_callables v
  have ready := ready_to_lower v hf hm run entry order eid
  have modelRun := lower_root ready
  obtain ⟨stateTy, pending, typed, atTypes, wants⟩ := lower_frame id (result x id eid st)
  have queue := pending.trans empty
  refine ⟨f, mo, id, eid, st, hf, hm, resolved, run, entry, slot, bodies, first_error_nil _,
    ready, lower_model ready, modelRun, stateTy, queue, drain queue, first_error_nil _,
    resolved_refs _ _, keep_bodies saved, ?_, typed.trans postorder, wants,
    run_to_recursion run bodies modelRun queue⟩
  unfold PredicateTypes
  rw [atTypes]
  exact types

end Capture

theorem Witness.capture_lower :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.Lowered "__s" src := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.through_lower valid⟩

end Pipeline.Surface.Tr.Fragment
