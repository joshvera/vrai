import Pipeline.Surface.Tr.Pattern

/-! # Action results, calls and receivers (F0019 S4e) -/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- Where a step's value goes (`Elab.Out`): what it becomes. -/
structure Out (Φ : FnTyEnv) (F : TyEnv → Type) where
  k : (Γ : TyEnv) → STm Φ Γ → E (F Γ)

/-- The next state itself, of type `τ`. -/
def Out.top {Φ} (τ : Ty) : Out Φ (fun Γ => Ta Φ Γ τ) := ⟨fun _ v => do return Ta.ret (← v.at τ "a step's value")⟩

/-- Whether there is a step: its value is evaluated (`Elab.enabledOf`'s `ret`). -/
def Out.enabled {Φ} : Out Φ (fun Γ => Tm Φ Γ .bool) :=
  ⟨fun _ v => pure (Tm.letIn (generated "ignore") v.tm (Tm.boolLit true))⟩

/-- `Elab.letsF`: a pattern's bindings around an action built under them. -/
def wrapLetsA {Φ} {F : TyEnv → Type} (alg : Alg Φ F) : List (PLet Φ) → (Γ : TyEnv) →
    ((Γ' : TyEnv) → E (F Γ')) → E (F Γ)
  | [], Γ, body => body Γ
  | l :: ls, Γ, body => do
    return alg.letAct l.x (← l.v Γ) (← wrapLetsA alg ls (Γ.extend l.x l.ty) body)

/-- In the effect form a handle is not the handler's state: a field or a function of a handler
read outside its own actions is refused (`Elab.readsHandler`). -/
def readsHandler (cx : Cx) : CTy → E Unit
  | .def_ id => if cx.st.opaqueTys.contains id then
      throw s!"translator: {cx.fn} reads the handler's state" else pure ()
  | _ => pure ()

/-- The action that `key` names, with its parameter and result types in `check`'s terms. -/
def actionOf (cx : Cx) (key : String) :
    E (_root_.Surface.FnItem × Nat × List CTy × CTy) := do
  let some (f, u) := cx.st.fnDefs.get? key | throw s!"translator: no action {key}"
  let some (.action params ret) := cx.st.callables.get? key
    | throw s!"translator: {key} is not an action"
  return (f, u, params, ret)

/-- The action a call in a `let` names, if the value is one (`Elab.elabLetCall`). -/
def calledAction (cx : Cx) (v : SExpr) : Option (String × Option SExpr × List SArg) :=
  let action (key : String) : Bool := match cx.st.fnDefs.get? key with
    | some (f, _) => f.kind == .action
    | none => false
  match v with
  | .mk (.method recv m args) _ => match cx.resAtRec cx.unit m.span with
    | some (.fn key) => if action key then some (key, some recv, args) else none
    | _ => none
  | .mk (.call (.mk (.path p) _) args) _ | .mk (.call (.mk (.genericPath p _ (some _)) _) args) _ =>
    match cx.resAtRec cx.unit p.span with
    | some (.fn key) => if action key then some (key, none, args) else none
    | _ => none
  | _ => none

/-- `x in maps(d, r)`, a binder that `any` reads as `let x = one_of(maps(d, r))`. -/
def mapsBinder : SBinder → Option (String × SExpr × SExpr)
  | .mk (.mk (.path ⟨[x], _⟩) _)
      (.in_ (.mk (.call (.mk (.path ⟨[maps], _⟩) _) [.mk _ d, .mk _ r]) _)) _ =>
    if maps.text == "maps" then some (x.text, d, r) else none
  | _ => none

/-- Graph paths can spell the receiver as a local. Use this fallback
only after looking for a shadowing binding. -/
def Cx.receiverFor (cx : Cx) (name : String) : Option Var :=
  if name == "self" then cx.self else none

/-- Whether a receiver is the state: `self` or a local (`Elab.elabA`'s `state`). -/
def stateRecv (cx : Cx) : SExpr → Bool
  | .mk .selfValue _ => cx.self.isSome
  | .mk (.path ⟨[x], _⟩) _ => (cx.locals.lookup x.text).isSome || (cx.receiverFor x.text).isSome
  | _ => false

end Pipeline.Surface.Tr
