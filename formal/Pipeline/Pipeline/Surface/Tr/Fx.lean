import Pipeline.Surface.Tr.Full
import Pipeline.Surface.Limits
import Pipeline.Surface.Entries
import Pipeline.Surface.Handles
import Pipeline.Surface.Erase

/-!
# The translator's effect form (F0019 S4e)

`trFx` is `Elab.elabFxEntries` on the translator: the model as a workload over one ambient
handle, with the model's handler (`FxModel`), and its typing (`FxModel.Typed`) by
construction.

The model's bound interfaces are what `check` records in `St.effects`. The workload is
translated from a copy of `check`'s state in which the bound handlers' structs are opaque
(`St.opaqueTys`, laid out as Booleans: a handle is `preE`) and their actions are operations
(`St.fxOps`): a call of one in a `let` is `FAct.op`, typed by the handler's (`Alg.fx`). Each
operation's handler action is translated as `Elab.elabOp` does, with its own struct not opaque,
over `hV` and `aV`, yielding the pair of the handler's next state and the operation's result.
The handle discipline (`Handles.check`) is `elab`'s, on `elab`'s tree.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- A step's value as the next state of the workload, of type `W`, with operations typed by
`O`. -/
def Out.topF {Φ} (O : OpTys) (W : Ty) : Out Φ (fun Γ => Tf O Φ Γ W) :=
  ⟨fun _ v => do return Tf.ret (← v.at W "a step's value")⟩

/-- Steps of the effect form's workload. -/
def Steps.fx (O : OpTys) (W : Ty) : Steps := ⟨_, Alg.fx O .empty W, Out.topF O W⟩

/-- A bound interface: its name, its handler struct with the struct's type id, and its
operations. -/
structure Bound where
  iface : String
  handler : String
  id : Nat
  ops : List String

/-- The model's bound interfaces, the first binding of each interface winning. -/
def boundOf (st : _root_.Surface.Check.St) : E (List Bound) := do
  let firsts := st.effects.foldl (fun acc b => if acc.any (·.1 == b.1) then acc else acc ++ [b]) []
  firsts.mapM fun (iface, h, ops) => match st.names.get? h with
    | some (.def_ id) => pure { iface, handler := h, id, ops }
    | _ => throw s!"translator: the handler {h} is not a struct"

/-- `check`'s state, read inside the actions of handler `self?` (none: the workload): the
other bound handlers' structs are opaque and their actions are operations. -/
def fxSt (st : _root_.Surface.Check.St) (bs : List Bound) (self? : Option Nat) :
    _root_.Surface.Check.St :=
  let others := bs.filter fun b => some b.id != self?
  { st with opaqueTys := others.map (·.id)
            fxOps := others.flatMap fun b => b.ops.map fun o => (s!"{b.handler}::{o}", opName b.iface o) }

/-- One operation's handler action (`Elab.elabOp`), with its argument and result types. -/
structure TOp (H : Ty) where
  n : OpName
  a : Ty
  r : Ty
  act : Ta .empty (opTy H a) (.pair H r)

/-- The handler action's parameters, `let p = fld j n aV` for each, then its body. -/
def opParams {τ : Ty} (pts : List Ty) (body : (Γ : TyEnv) → Cx → E (Ta .empty Γ τ)) :
    Nat → List String → (Γ : TyEnv) → Cx → E (Ta .empty Γ τ)
  | _, [], Γ, cx => body Γ cx
  | j, p :: ps, Γ, cx => do
    let fj ← Tm.field pts j (← varAt (Φ := .empty) (Γ := Γ) aV (Front.tupTy pts))
    let x := cx.name p
    return Ta.letAct x fj.tm (← opParams pts body (j + 1) ps (Γ.extend x fj.ty) (cx.bind p))

/-- The handler's action for operation `o` of `b` (`Elab.elabOp`): its parameters are the
components of `aV`, the handler's state is `hV`, and each step yields the pair of the next
state and the result (`preE` for an operation that returns the handler alone). -/
def trOp (st : _root_.Surface.Check.St) (H : Ty) (b : Bound) (o : String) : E (TOp H) := do
  let key := s!"{b.handler}::{o}"
  let cx0 : Cx := { st, unit := 0, fn := o }
  let (f, u, params, retC) ← actionOf cx0 key
  let fname := f.name.text
  let cx : Cx := { st, unit := u, fn := fname, stack := [fname]
                   self := if f.selfParam.isSome then some hV else none }
  let pts ← (if f.selfParam.isSome then params.drop 1 else params).mapM cx.lay
  let a := Front.tupTy pts
  let r ← match retC with
    | .def_ _ => pure .bool
    | .tuple (_ :: rest@(_ :: _)) => do pure (Front.tupTy (← rest.mapM cx.lay))
    | _ => throw s!"translator: the operation {fname} returns neither its handler nor a pair with it"
  let out : Out .empty (fun Γ => Ta .empty Γ (.pair H r)) := match retC with
    | .def_ _ => ⟨fun _ v => do
        let h : STm .empty _ := ⟨.bool, Tm.boolLit false⟩
        return Ta.ret (Tm.pair (← v.at H "the handler") (← h.at r "a handle"))⟩
    | _ => ⟨fun _ v => do return Ta.ret (← v.at (.pair H r) "the handler and the result")⟩
  let .mk stmts tail _ := f.body
  let act ← opParams pts (fun Γ cx' => trBlockA 1000 .empty Γ cx' _ (Alg.act .empty (.pair H r))
    out stmts tail) 0 (f.params.map fun (.mk p _ _) => p.text) (opTy H a) cx
  return { n := opName b.iface o, a, r, act }

/-- The operations' types, the first of each name. -/
def opTysOf {H : Ty} (ops : List (TOp H)) : OpTys :=
  fun n => (ops.find? (·.n == n)).map fun p => (p.a, p.r)

/-- The model's carrier (`Elab.carrierOf`): the one field of the state whose type is a bound
handler, with the state's fields. A field holding a handler per key is not in the effect
form. -/
def carrierOf (cx : Cx) (bs : List Bound) (c : CTy) :
    E (Nat × Bound × List _root_.Surface.Check.Field) := do
  let fs ← cx.structFields c
  let handler? : CTy → Option Bound
    | .def_ id => bs.find? (·.id == id)
    | _ => none
  for fd in fs do
    if let .map _ v := fd.ty then
      if (handler? v).isSome then throw s!"the field {fd.name} holds a handler per key"
  match fs.zipIdx.filterMap fun (fd, i) => (handler? fd.ty).map (i, ·) with
  | [(i, b)] => return (i, b, fs)
  | [] => throw "the state has no field of a bound interface"
  | _ => throw "the state has two fields of an interface"

/-- The handle discipline of `elab`'s effect form (`Handles.check`), on `elab`'s tree. -/
def discipline (file : File) (model state carrier iface : String) (bs : List Bound)
    (keep : String → Bool := fun _ => true) : E Unit := do
  let items := file.items
  let entries ← Pipeline.Surface.entriesOf items defaultFuel model
  let opDecls := (items.findSome? fun
      | .interface m ops => if m = iface then some ops else none
      | _ => none).getD []
  let hcx : Handles.Cx := {
    state, carrier, iface
    ops := (opDecls.filter fun o => o.selfParam && !o.read).map (·.name)
    reads := (opDecls.filter (·.read)).map (·.name)
    handlerNames := bs.map (·.iface) ++ bs.map (·.handler)
    acts := (items.filterMap fun
      | .impl t fs => if t = state then some fs else none
      | .struct t _ ds => if t = state then some ds else none
      | _ => none).flatten }
  let sets := entries.filterMap fun
    | .set k v => if keep k then some (k, v) else none
    | _ => none
  let initActs := (sets.lookup "init").map (Handles.settingActs hcx defaultFuel) |>.getD []
  let others := (sets.filter (·.1 != "init")).flatMap fun (_, v) =>
    Handles.settingActs hcx defaultFuel v
  Handles.check hcx initActs.head? (initActs.drop 1 ++ others) (sets.map (·.2)) defaultFuel

/-- What the translator makes of a model's effect form (`Elab.FxElabd`). -/
structure TFx where
  F : FxModel
  /-- The workload's state type, the handler's, and the operations'. -/
  W : Ty
  H : Ty
  O : OpTys
  ok : F.Typed W H O
  state : String
  carrier : Nat
  fields : Nat
  invNames : List String
  propNames : List String
  propErrs : List (String × String)
  ignored : List String

/-- Substitution grafts workload continuations under handler bindings.
Check all three entry points, including fairness, before exposing the model. -/
def checkSubstitution (F : FxModel) : E Unit := do
  unless F.wfB do throw "translator: unsafe handler substitution in init or next"
  unless F.fwfB do throw "translator: unsafe handler substitution in fairness"

/-- **The effect form of the model `check` accepted, translated, with its typing**
(`Elab.elabFxEntries`). `file` is `elab`'s tree of the same file, for the handle discipline. -/
def trFx (st0 : _root_.Surface.Check.St) (file : File) (model : String) : E TFx := do
  if stateless st0 then throw "a model without states has no effect form"
  let refs (k : String) : List SExpr := ((setting st0 k).map listOf).getD []
  if !((refs "constraints").isEmpty && (refs "step_constraints").isEmpty &&
      (refs "step_properties").isEmpty && (setting st0 "terminal").isNone) then
    throw "the effect form of a model with constraints, step properties or a terminal predicate"
  let bs ← boundOf st0
  let st := fxSt st0 bs none
  let behavior ← behaviorOf st
  let (_, main, _) := behavior.init
  let some c := st.stateTy | throw "translator: the model has no state type"
  let cx : Cx := { st, unit := main, fn := "type_ok" }
  let (carrier, b, fs) ← carrierOf cx bs c
  let W ← cx.lay c
  -- The handler's state, read inside its own actions.
  let stH := fxSt st0 bs (some b.id)
  let cxH : Cx := { st := stH, unit := main, fn := "type_ok" }
  let H ← cxH.lay (.def_ b.id)
  -- Each bound handler's actions for its interface's operations, at one handler type.
  let ops ← bs.flatMapM fun b' => do
    let stB := fxSt st0 bs (some b'.id)
    let H' ← ({ st := stB, unit := main, fn := "type_ok" } : Cx).lay (.def_ b'.id)
    if H' != H then throw "translator: operations of handlers of two types"
    b'.ops.mapM fun o => trOp stB H b' o
  let O := opTysOf ops
  let opsOk : PLift (∀ p ∈ ops, O p.n = some (p.a, p.r)) ←
    if h : ∀ p ∈ ops, O p.n = some (p.a, p.r) then pure ⟨h⟩
    else throw "translator: two operations of one name at different types"
  let handlers : Ops := ops.map fun p => (p.n, p.act.a)
  -- A handler runs around the suspended workload. Reserve its binders at each
  -- entry point so nested calls inherit them alongside the caller's locals.
  let reserved := handlers.hidden
  let workload (cx : Cx) : Cx :=
    let outer := { cx with reserved }
    { outer with fn := outer.freshScope cx.fn }
  let sp := Steps.fx O W
  let assumes ← (refs "assumptions").mapM (assumption st)
  let init : Tf O .empty (fun _ => none) W ←
    stepIn sp st behavior.init (fun _ => none) false workload
  let next : Tf O .empty (Pipeline.Model.selfTy W) W ←
    stepIn sp st behavior.next (Pipeline.Model.selfTy W) true workload
  -- The declared types of the workload's fields other than the carrier, and of the handler.
  let ts ← fs.mapM fun fd => cx.lay fd.ty
  let dataOk ← (fs.zipIdx.filter (·.2 != carrier)).filterMapM fun (fd, i) =>
    tyOk (Φ := .empty) cx main 400 fd.ty (fieldS ts i fun _ => Tm.var "self")
  let typeOk ← if dataOk.isEmpty then pure [] else
    pure [← andsO dataOk (Pipeline.Model.selfTy W)]
  let handlerOk ← match ← tyOk (Φ := .empty) cxH main 400 (.def_ b.id) (fun _ => Tm.var hV) with
    | some p => pure [← p (handlerTy H)]
    | none => pure []
  let invs ← (refs "invariants").mapM (statePred st W)
  let fair ← match setting st "fairness" with
    | none => pure []
    | some e =>
      let fcx := workload { st, unit := behavior.unit, fn := "fair", self := some "self" }
      match trFairIn sp 1000 (Pipeline.Model.selfTy W) fcx e with
      | .ok fs => pure fs
      | .error _ => throw "the model's fairness is not modelled"
  let (props, propErrs) := propsOf st W
  discipline file model behavior.state (fs[carrier]?.map (·.name) |>.getD "")
    b.iface bs
  let F : FxModel :=
    { ops := handlers, assumes := assumes.map (·.e)
      init := init.a, next := next.a
      invs := (typeOk ++ invs).map (·.e), hinvs := handlerOk.map (·.e)
      deadlock := ← deadlockOf st
      fairness := fair.map fun f => (f.strong, f.act.a)
      props := props.map (·.2.φ), cfg := elabCfg }
  checkSubstitution F
  let ok : F.Typed W H O := {
    ops := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨q.a, q.r, opsOk.down q hq, q.act.ok⟩
    init := init.ok, next := next.ok
    invs := mem_map_e _
    hinvs := mem_map_e _
    fairness := by
      intro f h
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 h
      exact g.act.ok
    assumes := mem_map_e _ }
  return { F, W, H, O, ok
           state := behavior.state
           carrier, fields := fs.length
           invNames := (typeOk.map fun _ => typesName) ++ (← (refs "invariants").mapM (refName st)) ++
             handlerOk.map fun _ => handlerTypesName
           propNames := props.map (·.1), propErrs
           ignored := ignoredOf st true propErrs }

/-- **spock's handle discipline on the plain model too** (F0019 S4d). A model whose state holds
a bound handler is translated only if the effect form's discipline (`discipline`) holds: spock
refuses it otherwise, whichever form is read. A state the effect form does not lay out (a
handler per key, two fields of one interface) is not checked here. Only the steps are: the
plain model reads a handler's fields in a state predicate, as spock does (an invariant reading
`self.net.flight`), where the effect form has no handler to read. -/
def disciplineOf (st0 : _root_.Surface.Check.St) (file : E File) (model : String) : E Unit := do
  let bs ← boundOf st0
  if bs.isEmpty then return
  let file ← file
  if stateless st0 then return
  let st := fxSt st0 bs none
  let behavior ← behaviorOf st
  let (_, main, _) := behavior.init
  let some c := st.stateTy | return
  let cx : Cx := { st, unit := main, fn := "type_ok" }
  match carrierOf cx bs c with
  | .error _ => return
  | .ok (carrier, b, fs) =>
    discipline file model behavior.state
      (fs[carrier]?.map (·.name) |>.getD "") b.iface bs
      (fun k => k == "init" || k == "next" || k == "fairness")

/-- **Every effect form the translator gives is well typed** (F0019 S4e, part (A) for models
with effects). -/
theorem trFx_typed {st : _root_.Surface.Check.St} {file : File} {m : String} {t : TFx}
    (_ : trFx st file m = .ok t) : t.F.Typed t.W t.H t.O := t.ok

/-- The effect form as the commands read it (`FxMeaning`), its typing dropped. -/
def TFx.meaning (t : TFx) : FxMeaning :=
  { model := t.F, state := t.state, carrier := t.carrier, fields := t.fields
    invNames := t.invNames, propNames := t.propNames, propErrs := t.propErrs
    ignored := t.ignored }

end Pipeline.Surface.Tr
