import Pipeline.Surface.Tr.Full

/-!
# The translator's refinements (F0019 S4e)

`trRefine st k` is `Elab.elabRefine` (without symmetry blocks) on the translator: refinement
`k` of the model, `refines m::spec via State::f`, as the model, the spec as a model of the
used file, and the mapping from the model's states to the spec's, each with its typing. `check`
records how it resolved the refinement (`St.refined`): the spec's settings and unit, its state
type, and the keys of its `init`, `next` and mapping.
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- A refinement with its typing. -/
structure TRefined where
  model : TModel
  /-- The spec's state type. -/
  S' : Ty
  spec : Pipeline.Model
  specOk : spec.Typed S'
  /-- The mapping, over `self`. -/
  map : Tm .empty (Pipeline.Model.selfTy model.S) S'

/-- A function by the key `check` resolved it to. -/
def fnByKey (st : _root_.Surface.Check.St) (key : String) : E (_root_.Surface.FnItem × Nat × String) :=
  match st.fnDefs.get? key with
  | some (f, u) => pure (f, u, key)
  | none => throw s!"translator: no function {key}"

/-- The spec of a refinement as a model of its file (`Elab.elabRefine`'s `a.model`): `init`,
`next`, the declared types of its state and its fairness, which must be modelled. -/
def trSpec (st : _root_.Surface.Check.St) (r : _root_.Surface.Check.RefineRec) :
    E ((S' : Ty) × { M : Pipeline.Model // M.Typed S' }) := do
  let some S' := Front.lay st Front.layDepth r.state
    | throw "translator: a spec state type elab does not lay out"
  let init ← stepActOf st S' (← fnByKey st r.init) (fun _ => none) false
  let next ← stepActOf st S' (← fnByKey st r.next) (Pipeline.Model.selfTy S') true
  let typeOk ← typeOkOf st r.state S' r.unit
  let fair ← match r.settings.lookup "fairness" with
    | none => pure []
    | some e =>
      let cx : Cx := { st, unit := r.unit, fn := "fair", self := some "self" }
      match trFair S' 1000 (Pipeline.Model.selfTy S') cx e with
      | .ok fs => pure fs
      | .error e => throw s!"translator: the spec's fairness is not modelled ({e})"
  let invs := typeOk.toList
  let M : Pipeline.Model :=
    { init := init.a, next := next.a, invs := invs.map (·.e)
      fairness := fair.map fun f => ⟨f.strong, f.act.a⟩, cfg := elabCfg }
  return ⟨S', M, {
    init := init.ok, next := next.ok
    invs := mem_map_e _
    fairness := by
      intro f h
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 h
      exact g.act.ok
    constraints := by intro φ h; cases h
    stepConstraints := by intro φ h; cases h
    stepProps := by intro φ h; cases h
    terminal := by intro φ h; cases h
    assumes := by intro φ h; cases h }⟩

/-- **Refinement `k` of the model, with its typing.** -/
def trRefine (st : _root_.Surface.Check.St) (k : Nat) : E TRefined := do
  let full ← trFull st
  if full.ignored.contains "fairness" then throw "translator: the model's fairness is not modelled"
  let some r := st.refined[k]? | throw s!"translator: no refinement {k}"
  let ⟨S', spec, specOk⟩ ← trSpec st r
  let (f, u, key) ← fnByKey st r.map
  if f.selfParam.isNone || !f.params.isEmpty then
    throw s!"translator: {f.name.text}: not a function of the state"
  let cx : Cx := { st, unit := u, key, fn := f.name.text, self := some "self", stack := [f.name.text] }
  let .mk stmts tail _ := f.body
  let map ← trBlockAt 1000 .empty (Pipeline.Model.selfTy full.model.S) cx S' stmts tail
  return { model := full.model, S', spec, specOk, map }

/-- **`elab`'s spec and mapping are well typed wherever they equal the translator's**, up to
bound names, as `pipeline trdiff` checks. -/
theorem refine_typed_of_tr {t : TRefined} {spec : Pipeline.Model} {map : TypedTLA.Expr}
    (hs : t.spec.alpha spec = true) (hm : alphaEq alphaFuel [] [] t.map.e map = true) :
    spec.Typed t.S' ∧ HasTypeM .empty (Pipeline.Model.selfTy t.model.S) map t.S' :=
  ⟨t.specOk.of_alpha hs, alphaEq_typed t.map.ok _ _ _ _ _ _ (Rel.nil _) (Rel.nil _) hm⟩

end Pipeline.Surface.Tr
