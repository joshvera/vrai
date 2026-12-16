import Pipeline.Surface.Tr.FragmentPositions

/-! # Experimental F0019 / #248, lowering at the actual path positions -/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check
open Capture (Root info)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

structure Ready (p : Positions) (id : Nat) (st : St) : Prop extends Root st where
  entries : st.model.entries = p.model.entries
  selected : st.specs.get? "behavior" = some (p.spec, 0)
  init : st.callables.get? "S::start" = some (.action [] (.def_ id))
  next : st.callables.get? "S::step" = some (.action [.def_ id] (.def_ id))
  invariant : st.callables.get? "S::safe" = some (.fn [.def_ id] .bool)
  constraint : st.callables.get? "S::allowed" = some (.fn [.def_ id] .bool)

variable {p : Positions} {id : Nat} {st : St}

theorem method_ref (r : Root st) (a : MethodSpans) (x what : String) {c}
    (hit : st.callables.get? ("S::" ++ x) = some c) :
    (Check.callable (a.ref x) what).run st =
      .ok (("S::" ++ x, c), Paths.write (a.name x) st) := by
  have qualified : (Check.qualify (a.name x)).run st = .ok ("S::" ++ x, st) := by
    simp [qualify, scopedPath, scopedPath.go, StateT.run_bind, r.cur, r.uses, r.dispatch, r.root,
      MethodSpans.name]
    rfl
  have note : (noteRes (a.name x).span (.fn ("S::" ++ x))).run st =
      .ok ((), Paths.write (a.name x) st) := by
    simp [noteRes, StateT.run_bind, r.cur, r.record, r.mono, r.synthetic,
      Paths.write, Capture.resolve]
    rfl
  simp only [Check.callable, MethodSpans.ref, Expr.k, StateT.run_bind, qualified, ok_bind, note,
    StateT.run_get, pure_bind]
  change (match st.callables.get? ("S::" ++ x) with
    | some c => pure ("S::" ++ x, c)
    | none => err _ _ : Check.M _).run _ = _
  rw [hit]
  rfl

def settings (p : Positions) : List (String × SExpr) :=
  [("init", p.init.ref "start"), ("next", p.next.ref "step")]

theorem spec_settings (p : Positions) (st : St) :
    (Check.specSettings p.spec 0).run st = .ok (p.settings, st) := rfl

theorem find_spec (r : Ready p id st) :
    (Check.findSpec p.useSpec).run st = .ok ((p.spec, 0), st) := by
  simp [Check.findSpec, qualify, scopedPath, scopedPath.go, StateT.run_bind,
    r.cur, r.root, useSpec]
  rw [show st.specs["behavior"]? = some (p.spec, 0) by simpa using r.selected]
  rfl

theorem behavior_ok (r : Ready p id st) :
    (Check.behavior p.settings "spec" p.spec.name).run st =
      .ok (("S::start", "S::step", .def_ id), p.paths.actions st) := by
  have i := method_ref r.toRoot p.init "start" "init" r.init
  have mid : Root (Paths.write (p.init.name "start") st) := r.toRoot.resolve p.init.path.lo p.init.path.hi (Paths.key (p.init.name "start"))
  have n := method_ref mid p.next "step" "next" r.next
  simp only [Check.behavior, settings, List.lookup, beq_self_eq_true,
    show ("next" == "init") = false by decide, StateT.run_bind, i, ok_bind]
  simp [n, ok_bind]
  rfl

def modelSettings (p : Positions) : List (String × SExpr) :=
  [("constraints", .mk (.seq [p.allow.ref "allowed"]) p.allowSeq),
   ("invariants", .mk (.seq [p.safe.ref "safe"]) p.safeSeq),
   ("deadlock", .mk (.bool true) p.deadlock)]

private theorem root_set (r : Ready p id st) : Root (p.paths.withState id st) := by
  unfold Paths.withState Paths.actions Paths.write Capture.resolve
  exact ⟨r.cur, r.root, r.uses, r.record, r.mono, r.synthetic, r.dispatch⟩

private theorem one_predicate {f : _root_.Surface.Expr → List String → Check.M (ForInStep (List String))}
    {e names t} (run : (f e []).run st = .ok (.yield names, t)) (p : Span) :
    (forIn (Check.listOf (.mk (.seq [e]) p)) [] f).run st = .ok (names, t) := by
  change (forIn [e] [] f).run st = _
  rw [List.forIn_cons, StateT.run_bind, run]
  rfl

theorem invariant_run (r : Ready p id st) :
    (Check.callable (p.safe.ref "safe") "invariants").run (p.paths.withState id st) =
    .ok (("S::safe", .fn [.def_ id] .bool), Paths.write p.paths.safe (p.paths.withState id st)) := by
  apply method_ref (root_set r) p.safe "safe"
  unfold Paths.withState Paths.actions Paths.write Capture.resolve
  exact r.invariant

theorem constraint_run (r : Ready p id st) :
    (Check.callable (p.allow.ref "allowed") "constraints").run
      (Paths.write p.paths.safe (p.paths.withState id st)) =
    .ok (("S::allowed", .fn [.def_ id] .bool), p.paths.lowered id st) := by
  apply method_ref ((root_set r).resolve p.safe.path.lo p.safe.path.hi (Paths.key p.paths.safe)) p.allow "allowed"
  unfold Paths.withState Paths.actions Paths.write Capture.resolve
  exact r.constraint

/-- Run the actual settings scan, spec lookup, action checks and both predicate
checks. There are no fairness requests or refinements in this model. -/
theorem lower_model (r : Ready p id st) :
    (Check.lowerModel false).run st = .ok (info, p.paths.lowered id st) := by
  unfold Check.lowerModel
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  rw [StateT.run_bind, show (st, st).1.model.entries = p.model.entries from r.entries]
  generalize stepEq : (fun (e : _root_.Surface.ModelEntry) (_ : ModelInfo × _ × _ × _) => _) = step
  have scan : (forIn p.model.entries ({}, [], none, []) step).run st =
      .ok (({}, p.modelSettings, some p.useSpec, []), st) := by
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
  have acts := run_root _ _ _ _ r.cur (show (p.paths.actions st).cur = 0 from r.cur) (behavior_ok r)
  rw [StateT.run_bind, acts, ok_bind, StateT.run_bind, StateT.run_modify, pure_bind]
  -- Evaluate the absent optional settings up to the first predicate.
  erw [StateT.run_bind, StateT.run_bind]
  generalize invEq : (fun (e : _root_.Surface.Expr) (_ : List String) => _) = inv
  have safeRun : (inv (p.safe.ref "safe") []).run (p.paths.withState id st) =
      .ok (.yield ["S::safe"], Paths.write p.paths.safe (p.paths.withState id st)) := by
    rw [← invEq, StateT.run_bind, invariant_run r, ok_bind]
    simp
    rfl
  erw [one_predicate safeRun, ok_bind]
  clear safeRun invEq inv
  erw [StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_bind]
  generalize allowEq : (fun (e : _root_.Surface.Expr) (_ : List String) => _) = allow
  have allowRun : (allow (p.allow.ref "allowed") []).run
      (Paths.write p.paths.safe (p.paths.withState id st)) =
      .ok (.yield ["S::allowed"], p.paths.lowered id st) := by
    rw [← allowEq, StateT.run_bind, constraint_run r, ok_bind]
    simp
    rfl
  erw [one_predicate allowRun, ok_bind]
  clear allowRun allowEq allow
  erw [StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_pure,
    pure_bind, StateT.run_bind]
  have cur : (p.paths.lowered id st).cur = 0 := by
    unfold Paths.lowered Paths.withState Paths.actions Paths.write Capture.resolve
    exact r.cur
  -- The spec's empty fairness loop runs in the original unit.
  rw [run_root () _ (p.paths.lowered id st) _ cur cur]
  · rw [ok_bind, StateT.run_bind, List.forIn_nil, StateT.run_pure, pure_bind]
    rfl
  · rfl

end Pipeline.Surface.Tr.Fragment.Positions
