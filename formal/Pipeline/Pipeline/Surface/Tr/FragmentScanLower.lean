import Pipeline.Surface.Tr.FragmentScanModel

/-! # Experimental F0019 / #248, composing the actual model traversal -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check
open Capture (Root)

variable {mo : ModelItem} {sp : SpecItem} {xs ys : Entries} {ps : Paths}
  {f : SourceFile} {src : Source} {st : St} {id : Nat}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

def checkedInfo (ps : Paths) : ModelInfo := { invariants := [Paths.key ps.safe] }

theorem Plan.lower_model (h : Plan f src mo sp xs ys ps) (root : Root st)
    (model : st.model.entries = mo.entries) (spec : st.specs.get? sp.name.text = some (sp,0))
    (w : Writes ps id st) :
    (Check.lowerModel false).run st = .ok (checkedInfo ps, ps.lowered id st) := by
  obtain ⟨p,loc,eq,name⟩ := h.expansion.splitAt
  unfold Check.lowerModel
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind,
    show (st, st).1.model.entries = mo.entries from model]
  generalize stepEq : (fun (e : _root_.Surface.ModelEntry) (_ : Acc) => _) = step
  have visit : Visits step st := by
    constructor
    · intro use k v l acc valid free
      have known : (k.text == "contracts") = false ∧ settingKeys.contains k.text = true := by
        simp [locals] at valid
        rcases valid with a|a|a <;> rw [a] <;> decide
      rw [← stepEq]
      dsimp only [pack]
      rw [known.1, known.2, free]
      rfl
    · intro q l acc
      rw [← stepEq]
      rfl
  have scan := h.expansion.model_scan eq visit
  unfold pack at scan
  rw [scan, ok_bind]
  clear visit stepEq scan step
  rw [StateT.run_bind]
  generalize testEq : (fun (key : String) (_ : PUnit) => _) = test
  have direct : (forIn ["init", "next", "fairness"] PUnit.unit test).run st =
      .ok (.unit, st) := by
    have visitKey (key : String) (other : key ∉ locals) :
        (test key .unit).run st = .ok (.yield .unit, st) := by
      rw [← testEq]
      dsimp only
      rw [h.expansion.missing key other]
      rfl
    rw [List.forIn_cons, StateT.run_bind, visitKey "init" (by decide), ok_bind]
    dsimp only
    rw [List.forIn_cons, StateT.run_bind, visitKey "next" (by decide), ok_bind]
    dsimp only
    rw [List.forIn_cons, StateT.run_bind, visitKey "fairness" (by decide)]
    rfl
  have find : (Check.findSpec p).run st = .ok ((sp,0),st) := by
    have run := find_spec name root.root spec
    rw [show {st with cur := 0} = st by rw [← root.cur]] at run
    exact run
  rw [direct, ok_bind, StateT.run_bind, find, ok_bind, StateT.run_bind,
    h.expansion.spec_settings, ok_bind, pure_bind]
  clear direct testEq test
  have acts := run_root _ _ _ _ root.cur (show (ps.actions st).cur = 0 from root.cur) (h.actions w)
  rw [StateT.run_bind, acts, ok_bind, StateT.run_bind, StateT.run_modify, pure_bind]
  obtain ⟨⟨safe,a,inv,one⟩, ⟨allow,b,con,two⟩, dead⟩ := h.predicates
  simp only [inv, con, one, two,
    h.expansion.missing "hidden" (by decide),
    h.expansion.missing "inputs" (by decide),
    h.expansion.missing "environment" (by decide),
    h.expansion.missing "log" (by decide),
    h.expansion.missing "assumptions" (by decide),
    h.expansion.missing "inductive" (by decide),
    h.expansion.missing "step_properties" (by decide),
    h.expansion.missing "step_constraints" (by decide),
    h.expansion.missing "view" (by decide),
    h.expansion.missing "symmetry" (by decide),
    h.expansion.missing "terminal" (by decide),
    h.expansion.missing "properties" (by decide),
    h.expansion.missing "expect" (by decide)]
  simp only [h.expansion.no_fairness, List.forIn_cons, List.forIn_nil, pure_bind,
    bind_pure, StateT.run_bind, ← Paths.withState.eq_def, w.safe, w.allow, ok_bind, List.length_cons,
    List.length_nil, List.all_cons, List.all_nil, beq_self_eq_true, Bool.and_true,
    ↓reduceIte, StateT.run_pure, List.nil_append, Option.map_none, Option.getD_none]
  have cur : (ps.lowered id st).cur = 0 := by
    unfold Paths.lowered Paths.withState Paths.actions Paths.write Capture.resolve
    exact root.cur
  have unit := run_root () (pure ()) (ps.lowered id st) _ cur cur rfl
  rcases dead with d | ⟨_, d⟩ <;>
    simp only [d, Expr.k, StateT.run_bind, unit, ok_bind] <;> rfl

end Pipeline.Surface.Tr.Fragment.Inventory
