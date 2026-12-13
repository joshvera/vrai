import Pipeline.Surface.Tr.FragmentStep

/-! # Experimental F0019 / #248, declared-type checks for the capture state -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check

/-- The single source unit owns every allocated type, in declaration order. -/
theorem allocation_units (xs : List _root_.Surface.Item) (st : St)
    (h : st.typeUnits = Array.replicate st.types.size 0) :
    let last := xs.foldl allocateItem st
    last.typeUnits = Array.replicate last.types.size 0 := by
  induction xs generalizing st with
  | nil => exact h
  | cons i xs ih =>
    apply ih
    have push (d : Check.TypeDef) :
        st.typeUnits.push 0 = Array.replicate (st.types.push d).size 0 := by
      rw [Array.size_push, Array.replicate_succ, h]
    cases i <;> first | exact h | exact push _

theorem declaration_units {g m src f mo st} (v : Valid g m src)
    (hf : g.files = [f]) (hm : Effects.models f.ast = [mo])
    (run : declarationRun g f mo = .ok ([], st)) :
    st.typeUnits = Array.replicate st.types.size 0 := by
  obtain ⟨file, model, files, models, _, _, _, t, _, _, passes, tables,
    declared, specs, _⟩ := define_consts v
  obtain rfl := List.singleton_inj.mp (files.symm.trans hf)
  obtain rfl := List.singleton_inj.mp (models.symm.trans hm)
  have eq : t = st := (Prod.mk.inj (Except.ok.inj (passes.symm.trans run))).2
  subst t
  rw [specs.typeUnits, specs.types, declared.types, tables.size, declared.unchanged,
    tables.unchanged]
  exact allocation_units file.ast.items (Capture.initial g file model) rfl

namespace Capture
open Witness TypedTLA

theorem unit_frame (x : String) (id eid : Nat) (st : St) :
    (lowered id (result x id eid st)).typeUnits = st.typeUnits := by
  have law : lawCopy (start x).1 (start x).2 = false := by
    change lawCopy (start "").1 (start "").2 = false
    decide
  simp only [lowered, stateSet, actionRefs, resolve, result, compared, permitted,
    after, finish, leaveBody, written, defaulted, used, tagged, bound,
    IntRecord.finish, IntRecord.written, saveType, enterBody, law,
    Bool.false_eq_true, ↓reduceIte]

theorem type_ok_of {st : St} {id : Nat} {name : String}
    (clear : st.opaqueTys = []) (slot : st.types[id]? = some ⟨name, state⟩)
    (unit : st.typeUnits[id]? = some 0) :
    typeOkOf st (.def_ id) .int 0 = .ok none := by
  let cx : Cx := { st, unit := 0, fn := "type_ok" }
  have noRange : tyOk (Φ := .empty) cx 0 400 (.def_ id) (fun _ => Tm.var "self") = .ok none := by
    rw [tyOk]
    simp only [cx, clear, slot, unit, state]
    rfl
  dsimp only [typeOkOf]
  rw [noRange]
  rfl

theorem predicate_defs {x : String} {f : SourceFile} {s id st}
    (hf : (graph x).files = [f]) (entry : BodyStart s f.ast.items id st) (eid : Nat) :
    let last := lowered id (result x id eid st)
    last.fnDefs.get? "S::allowed" = some (allowed.2, 0) ∧
    last.fnDefs.get? "S::safe" = some (safe.2, 0) := by
  have fileEq : f = (graph x).files[0]'(by change 0 < 1; decide) :=
    List.singleton_inj.mp hf.symm
  have installed := entry.inputs
  rw [fileEq] at installed
  change ∀ h ∈ [start x, header x, allowed, safe], _ at installed
  dsimp only
  rw [action_frame]
  exact ⟨(installed allowed (.tail _ (.tail _ (.head _)))).2.2.2,
    (installed safe (.tail _ (.tail _ (.tail _ (.head _))))).2.2.2⟩

/-- The same checked state supplies the state type, its unit and the
recordings needed to translate the two requested predicates. -/
structure PredicateInputs (id : Nat) (last : St) : Prop where
  effects : last.effects = []
  clear : last.opaqueTys = []
  slot : last.types[id]? = some ⟨"S", state⟩
  unit : last.typeUnits[id]? = some 0
  reads : Reads id last
  types : PredicateTypes id last
  refs : ResolvedRefs last
  permit : last.fnDefs.get? "S::allowed" = some (allowed.2, 0)
  check : last.fnDefs.get? "S::safe" = some (safe.2, 0)

def TypeResult (x : String) : Prop :=
  ∃ id last, Front.run (graph x) "demo" = .ok last ∧
    stateOf last = .ok (.def_ id, .int) ∧ PredicateInputs id last ∧
    typeOkOf last (.def_ id) .int 0 = .ok none

theorem type_ok {x : String} {src : Source} (v : Valid (graph x) "demo" src) :
    TypeResult x := by
  obtain ⟨f, mo, id, eid, st, hf, hm, _, decl, entry, slot, _, effects, front, _,
    ty, _, refs, _, types, _⟩ := front_ok v
  let last := lowered id (result x id eid st)
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp slot
  have unit : last.typeUnits[id]? = some 0 := by
    rw [unit_frame, declaration_units v hf hm decl, Array.getElem?_replicate, ite_eq_left lt]
  obtain ⟨table, opacity⟩ := layout_frame x id eid st
  have clear := opacity.trans (declaration_transparent v hf hm decl)
  rw [← table, (source_actions v).1] at slot
  obtain ⟨permit, check⟩ := predicate_defs hf entry eid
  exact ⟨id, last, front, state_of ty clear slot, ⟨effects, clear, slot, unit,
    recorded_init x id eid entry.fresh entry.owner.plain.cur, types, refs, permit, check⟩,
    type_ok_of clear slot unit⟩

end Capture

theorem Witness.capture_type_ok :
    ∃ src, Valid (Witness.graph "__s") "demo" src ∧ Capture.TypeResult "__s" := by
  obtain ⟨src, valid⟩ := Witness.capture_valid
  exact ⟨src, valid, Capture.type_ok valid⟩

end Pipeline.Surface.Tr.Fragment
