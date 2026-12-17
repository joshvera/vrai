import Pipeline.Surface.Tr.Expr
import Pipeline.Typing

/-!
# The translator's models (F0019 S4e)

`trModel` translates the model `check` accepted into a `Model` with its typing,
`Model.Typed M S`, `S` the state type in the surface encoding's layout. Every part is a `Tm`
or a `Ta`, so the typing is assembled from their derivations and holds by construction. The
parts: assumptions, `init`, `next`, the declared types of the state as the first invariant,
the invariants, fairness, constraints, step constraints and properties, and the terminal
predicate.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- An open term of some type. -/
abbrev SOpen (Φ : FnTyEnv) := (Γ : TyEnv) → E (STm Φ Γ)

/-- The key of the function the path `p` of unit `u` names, as `check` resolved it, or its
segments joined. -/
def pathKey (st : _root_.Surface.Check.St) (u : Nat) (p : _root_.Surface.Path) : String :=
  match st.resAt.get? (u, p.span.lo, p.span.hi) with
  | some (.fn key) => key
  | _ => "::".intercalate (p.segments.map (·.text))

/-- `Layout.ands` on open terms. -/
def andsO {Φ} : List (Open Φ .bool) → Open Φ .bool
  | [] => trueO
  | [a] => a
  | a :: as => fun Γ => do return Tm.and (← a Γ) (← andsO as Γ)

/-- Field `j` of a record whose fields have types `ts`, as an open term of some type. -/
def fieldS {Φ} (ts : List Ty) (j : Nat) (v : SOpen Φ) : SOpen Φ :=
  fun Γ => do Tm.field ts j (← (← v Γ).at (Front.tupTy ts) "a record")

/-- The ranges a value of `check`'s type `c` must lie in (`Elab.tyOk`), as a predicate of `v`;
`none` if there are none. `main` is the model's unit: `elab` reads a struct of a used file as
opaque, and a range of a used file as `Int`. -/
def tyOk {Φ} (cx : Cx) (main : Nat) : Nat → CTy → SOpen Φ → E (Option (Open Φ .bool))
  | 0, _, _ => fuelErr
  | fuel + 1, c, v => do
    let x := s!"type_ok.{fuel}"
    let xv (τ : Ty) : SOpen Φ := fun _ => Tm.var x
    let fields (cs : List CTy) : E (Option (Open Φ .bool)) := do
      let ts ← cs.mapM cx.lay
      let ps ← cs.zipIdx.mapM fun (c, i) => tyOk cx main fuel c (fieldS ts i v)
      match ps.filterMap id with
      | [] => pure none
      | ps => pure (some (andsO ps))
    -- `Nat` inside an option, a tuple or a collection: every value spock stores there crossed
    -- the boundary part by part (`natMeet`), so the parts hold no negative; spock checks none.
    if natNested c then return none
    match c with
    | .bool | .int => return none
    -- `Nat` (S4d): never negative.
    | .nat => return some fun Γ => do
      return Tm.le (Tm.intLit 0) (← (← v Γ).at .int "an integer")
    | .bv .. => return none
    | .rational | .float _ | .char | .str =>
      throw "translator: static scalar has no proof layout"
    | .range lo hi =>
      return some fun Γ => do
        let (l, _) ← trBound 1000 Φ Γ cx lo
        let (h, excl) ← trBound 1000 Φ Γ cx hi
        let (l, h) := if excl then exclBounds l h else (l, h)
        return Tm.mem (← (← v Γ).at .int "an integer") (Tm.rangeSet l h)
    | .set t =>
      let τt ← cx.lay t
      let some p ← tyOk cx main fuel t (xv τt) | return none
      return some fun Γ => do
        return Tm.forallIn x (← (← v Γ).at (.set τt) "a set") (← p (Γ.extend x τt))
    | .map k w =>
      let kt ← cx.lay k
      let wt ← cx.lay w
      let vm : Open Φ (.map kt wt) := fun Γ => do (← v Γ).at (.map kt wt) "a map"
      let pk ← tyOk cx main fuel k (xv kt)
      let pw ← tyOk cx main fuel w fun Γ => do
        return ⟨wt, Tm.mapIdx (← vm Γ) (← varAt x kt)⟩
      match [pk, pw].filterMap id with
      | [] => return none
      | ps => return some fun Γ => do
        return Tm.forallIn x (Tm.mapDom (← vm Γ)) (← andsO ps (Γ.extend x kt))
    | .option t =>
      let τt ← cx.lay t
      let some p ← tyOk cx main fuel t (xv τt) | return none
      return some fun Γ => do
        return Tm.matchSum (← (← v Γ).at (.sum .bool τt) "an option") "_" (Tm.boolLit true) x
          (← p (Γ.extend x τt))
    | .tuple cs => fields cs
    | .seq t =>
      let τt ← cx.lay t
      let some p ← tyOk cx main fuel t (xv τt) | return none
      return some fun Γ => do
        let s ← seqElems s!"type_ok.s{fuel}" s!"type_ok.i{fuel}" (← (← v Γ).at (.seq τt) "a sequence")
        return Tm.forallIn x s (← p (Γ.extend x τt))
    | .def_ id =>
      -- A handle of the effect form is no value with ranges.
      if cx.st.opaqueTys.contains id then return none
      match cx.st.types[id]?, cx.st.typeUnits[id]? with
      | some { kind := .atoms _, .. }, _ | some { kind := .abstract, .. }, _ => return none
      | some { kind := .struct fs, .. }, some u =>
        if u != main then return none
        fields (fs.map (·.ty))
      | some { kind := .variant cs, .. }, _ =>
        -- Per constructor, the ranges of its payload's fields.
        let pts ← cx.payloadTys c
        let pv := s!"type_ok.p{fuel}"
        let ps ← cs.mapM fun k => do
          let ts ← k.fields.mapM (cx.lay ·.ty)
          let fs ← k.fields.zipIdx.mapM fun (f, j) =>
            tyOk cx main fuel f.ty (fieldS ts j (fun _ => Tm.var pv))
          pure (fs.filterMap _root_.id)
        if ps.all (·.isEmpty) then return none
        return some fun Γ => do
          chain s!"type_ok.m{fuel}" (fun k => match ps[k]? with
              | some [] | none => ⟨"_", fun _ _ => pure (Tm.boolLit true)⟩
              | some fs => ⟨pv, fun p Γ' => andsO fs (Γ'.extend pv p)⟩)
            pts 0 Γ (← (← v Γ).at (Front.sumTy pts) "a variant")
      | _, _ => throw "translator: an unknown type"

/-- How a model's steps are read: as actions (`Steps.act`), or in the effect form as actions
with operations (`Tr/Fx.lean`). -/
structure Steps where
  F : TyEnv → Type
  alg : Alg .empty F
  out : Out .empty F

/-- Steps as actions yielding states of type `S`. -/
def Steps.act (S : Ty) : Steps := ⟨_, Alg.act .empty S, Out.top S⟩

/-- A fairness condition: whether it is strong, and its action. -/
structure TFairF (F : TyEnv → Type) (Γ : TyEnv) where
  strong : Bool
  act : F Γ

abbrev TFair (Φ : FnTyEnv) (Γ : TyEnv) (S : Ty) := TFairF (fun Γ => Ta Φ Γ S) Γ

/-- A fairness setting: `weakly_fair(a)` and `strongly_fair(a)` of an action
of the state or a closure over it, lists of them, `all x: D { .. }` over a closed domain, and
functions without parameters that return them. -/
def trFairIn (sp : Steps) : Nat → (Γ : TyEnv) → Cx → SExpr → E (List (TFairF sp.F Γ))
  | 0, _, _, _ => fuelErr
  | fuel + 1, Γ, cx, e => do
    match e with
    | .mk (.seq es) _ => return (← es.mapM (trFairIn sp fuel Γ cx)).flatten
    | .mk (.block (.mk [] tail _)) _ => trFairIn sp fuel Γ cx tail
    | .mk (.call (.mk (.path ⟨[kind], _⟩) _) [.mk none a]) sp' =>
      let strong ← match kind.text with
        | "weakly_fair" => pure false
        | "strongly_fair" => pure true
        | k => throw s!"translator: fairness: {k}"
      match a with
      | .mk (.path p) _ =>
        let key := pathKey cx.st cx.unit p
        let act ← inlineA 1000 .empty Γ cx _ sp.alg key (some (.mk .selfValue sp')) [] sp.out
        return [⟨strong, act⟩]
      | .mk (.closure [.mk x _ _] body) _ =>
        let act ← trA 1000 .empty Γ (cx.bindVar x.text "self") _ sp.alg sp.out body
        return [⟨strong, act⟩]
      | _ => throw "translator: fairness: not an action or a closure over the state"
    | .mk (.quant .all [] (.mk [] body _)) _ => trFairIn sp fuel Γ cx body
    | .mk (.quant .all (.mk pat dom _ :: bs) body) sp' =>
      let (d, c, _) ← binderDom 1000 .empty Γ cx pat.sp dom
      let t ← setElem "fairness" d.ty
      let (v, lets, cx') ← bindPat (Φ := .empty) 1000 (cx.quantScope pat) pat c t
      if !lets.isEmpty then throw "translator: fairness over a pattern"
      let elems : List (Tm .empty Γ t) ← closedElems "fairness" t d.tm.e
      let inner ← trFairIn sp fuel (Γ.extend v t) cx' (.mk (.quant .all bs body) sp')
      return (elems.map fun e => inner.map fun f =>
        (⟨f.strong, sp.alg.letAct v e f.act⟩ : TFairF _ _)).flatten
    | .mk (.path p) _ =>
      let key := pathKey cx.st cx.unit p
      let some (f, u) := cx.st.fnDefs.get? key | throw s!"translator: fairness: no function {key}"
      if f.selfParam.isSome || !f.params.isEmpty then
        throw s!"translator: fairness: {key} takes parameters"
      let .mk stmts tail _ := f.body
      if !stmts.isEmpty then throw s!"translator: fairness: {key} has statements"
      trFairIn sp fuel Γ { cx with unit := u, key, fn := cx.freshScope f.name.text } tail
    | _ => throw "translator: fairness: not a list of fairness conditions"

def trFair (S : Ty) (fuel : Nat) (Γ : TyEnv) (cx : Cx) (e : SExpr) : E (List (TFair .empty Γ S)) :=
  trFairIn (Steps.act S) fuel Γ cx e

/-- Expand the checked model's single spec in the entry file's scope. Its init, next
and fairness are written in the spec's unit, even when the import uses an alias. -/
def entriesIn (st : _root_.Surface.Check.St) : E (List _root_.Surface.ModelEntry × Nat) := do
  let mut entries := []
  let mut unit := 0
  for e in st.model.entries do
    match e with
    | .spec p _ =>
      let ((sp, u), _) ← ((_root_.Surface.Check.findSpec p).run { st with cur := 0 }).mapError (·.msg)
      unit := u
      entries := sp.entries.reverse ++ entries
    | _ => entries := e :: entries
  return (entries.reverse, unit)

/-- Metadata readers can still inspect the source on a lookup error. Translation of
behavior requires successful expansion in `behaviorOf`. -/
def entriesOf (st : _root_.Surface.Check.St) : List _root_.Surface.ModelEntry :=
  ((entriesIn st).toOption.map Prod.fst).getD st.model.entries

def settingIn (entries : List _root_.Surface.ModelEntry) (key : String) : Option SExpr :=
  entries.reverse.findSome? fun
    | .set k v _ => if k.text == key then some v else none
    | _ => none

/-- The model's setting `key`, the child's winning. -/
def setting (st : _root_.Surface.Check.St) (key : String) : Option SExpr :=
  settingIn (entriesOf st) key

def listOf (e : SExpr) : List SExpr := match e with
  | .mk (.seq items) _ => items
  | e => [e]

abbrev ResolvedFn := _root_.Surface.FnItem × Nat × String

def refPath (ref : SExpr) : E _root_.Surface.Path :=
  match ref with
  | .mk (.path p) _ | .mk (.genericPath p _ (some _)) _ => pure p
  | _ => throw "translator: a reference that is not a name"

/-- The function a model setting names in the entry file, or a synthetic predicate. -/
def refFn (st : _root_.Surface.Check.St) (ref : SExpr) : E ResolvedFn := do
  let key := pathKey st 0 (← refPath ref)
  let some (f, u) := st.fnDefs.get? key | throw s!"translator: no function {key}"
  return (f, u, key)

structure Behavior where
  unit : Nat
  state : String
  init : ResolvedFn
  next : ResolvedFn

/-- Only the checker's recorded actions may supply behavior. A textual fallback could
select a same-named action of the entry file with an entirely different body. -/
def behaviorOf (st : _root_.Surface.Check.St) : E Behavior := do
  let (entries, unit) ← entriesIn st
  let action (ref : SExpr) : E ResolvedFn := do
    let p ← refPath ref
    let some (.fn key) := st.resAt.get? (unit, p.span.lo, p.span.hi)
      | throw "translator: unresolved behavior action"
    let some (f, u) := st.fnDefs.get? key | throw s!"translator: no action {key}"
    return (f, u, key)
  let some initRef := settingIn entries "init" | throw "translator: the model has no init"
  let some nextRef := settingIn entries "next" | throw "translator: the model has no next"
  let init ← action initRef
  -- Handles.settingActs only follows qualified state actions.
  if !st.effects.isEmpty then
    if let .mk (.path ⟨[_], _⟩) _ := initRef then
      throw "translator: free init with effects is outside handle tracking"
  -- Keep the state name used by spock, including generic instances like Ring<Node>.
  let state := match initRef with
    | .mk (.genericPath _ _ (some m)) _ => (init.2.2.dropEnd (m.text.length + 2)).toString
    | .mk (.path ⟨[_], _⟩) _ =>
      -- A free init has no textual owner. Use the checked result type.
      match st.stateTy with
      | some (.def_ id) => (st.types[id]?.map (·.name)).getD ""
      | _ => ""
    | .mk (.path p) _ => (p.segments.dropLast.getLast?.map (·.text)).getD ""
    | _ => ""
  return ⟨unit, state, init, ← action nextRef⟩

/-- The checker includes a receiver in the parameter list of a callable.
A single named parameter occupies the same state slot in a checked next
action or state predicate. The source name is local to the body. -/
def Cx.bindState (cx : Cx) (f : SFn) : Cx :=
  match f.selfParam, f.params with
  | none, [.mk x _ _] => cx.bindVar x.text "self"
  | _, _ => { cx with self := some "self" }

/-- Handles.action and Handles.function track a syntactic receiver only.
Both the plain and ambient translations retain the checked effects here. -/
def Cx.checkedState (cx : Cx) (f : SFn) : E Cx := do
  if !cx.st.effects.isEmpty && f.selfParam.isNone then
    throw s!"translator: named state parameter of {f.name.text} with effects is outside handle tracking"
  return cx.bindState f

/-- A checked predicate over the current record (`elabPred`). -/
def statePredFn (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (Γ : TyEnv)
    (fu : _root_.Surface.FnItem × Nat × String) : E (Tm .empty (Γ.extend "self" S) .bool) := do
  let (f, u, key) := fu
  unless f.selfParam.toList.length + f.params.length == 1 do
    throw s!"translator: {f.name.text} is not a predicate"
  let fname := f.name.text
  let cx : Cx := { st, unit := u, key, fn := fname, stack := [fname] }
  let .mk stmts tail _ := f.body
  trBlockAt 1000 .empty (Γ.extend "self" S) (← cx.checkedState f) .bool stmts tail

/-- The predicate a setting names, `Owner::f`. -/
def statePredIn (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (Γ : TyEnv) (ref : SExpr) :
    E (Tm .empty (Γ.extend "self" S) .bool) := do
  statePredFn st S Γ (← refFn st ref)

def statePred (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (ref : SExpr) :
    E (Tm .empty (Pipeline.Model.selfTy S) .bool) :=
  statePredIn st S (fun _ => none) ref

/-- The step a function `check` resolved takes, read by `sp`. -/
def stepIn (sp : Steps) (st : _root_.Surface.Check.St) (fu : _root_.Surface.FnItem × Nat × String)
    (Γ : TyEnv) (withSelf : Bool) (scope : Cx → Cx) : E (sp.F Γ) := do
  let (f, u, key) := fu
  let fname := f.name.text
  let cx := scope { st, unit := u, key, fn := fname, stack := [fname] }
  let cx ← if withSelf then cx.checkedState f else pure cx
  let .mk stmts tail _ := f.body
  trBlockA 1000 .empty Γ cx _ sp.alg sp.out stmts tail

/-- The action of a function `check` resolved. -/
def stepActOf (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (fu : _root_.Surface.FnItem × Nat × String)
    (Γ : TyEnv) (withSelf : Bool) : E (Ta .empty Γ S) :=
  stepIn (Steps.act S) st fu Γ withSelf (fun cx => cx)

/-- A predicate of a step, `fn f(self, next: State) -> Bool` of a function `check` resolved,
over `self` and `next` (`elabStepPred`). -/
def stepPredFn (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (Γ : TyEnv)
    (fu : _root_.Surface.FnItem × Nat × String) : E (Tm .empty ((Γ.extend "self" S).extend "next" S) .bool) := do
  let (f, u, key) := fu
  let [.mk x _ _] := f.params | throw s!"translator: {f.name.text} is not a predicate of a step"
  if f.selfParam.isNone then throw s!"translator: {f.name.text} is not a predicate of a step"
  let fname := f.name.text
  let cx : Cx := { st, unit := u, key, fn := fname, self := some "self", stack := [fname] }
  let .mk stmts tail _ := f.body
  trBlockAt 1000 .empty ((Γ.extend "self" S).extend "next" S) (cx.bindVar x.text "next") .bool
    stmts tail

/-- The predicate of a step a setting names, `Owner::f`. -/
def stepPredIn (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (Γ : TyEnv) (ref : SExpr) :
    E (Tm .empty ((Γ.extend "self" S).extend "next" S) .bool) := do
  stepPredFn st S Γ (← refFn st ref)

def stepPred (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (ref : SExpr) :
    E (Tm .empty (Pipeline.Model.stepTy S) .bool) :=
  stepPredIn st S (fun _ => none) ref

/-- An assumption: a closed predicate. -/
def assumption (st : _root_.Surface.Check.St) (ref : SExpr) :
    E (Tm .empty (fun _ => none) .bool) := do
  let (f, u, key) ← refFn st ref
  if f.selfParam.isSome || !f.params.isEmpty then
    throw s!"translator: the assumption {f.name.text} takes parameters"
  let fname := f.name.text
  let cx : Cx := { st, unit := u, key, fn := fname, stack := [fname] }
  let .mk stmts tail _ := f.body
  trBlockAt 1000 .empty (fun _ => none) cx .bool stmts tail

/-- The model's state type, laid out. -/
def stateOf (st : _root_.Surface.Check.St) : E (CTy × TypedTLA.Ty) := do
  let some c := st.stateTy | throw "translator: the model has no state type"
  let some S := Front.lay st Front.layDepth c | throw "translator: a state type elab does not lay out"
  return (c, S)

/-- The declared-types invariant (`elabEntries`' `typeOk`). -/
def typeOkOf (st : _root_.Surface.Check.St) (c : CTy) (S : TypedTLA.Ty) (main : Nat) :
    E (Option (Tm .empty (Pipeline.Model.selfTy S) .bool)) := do
  let cx : Cx := { st, unit := main, fn := "type_ok" }
  match ← tyOk (Φ := .empty) cx main 400 c (fun _ => Tm.var "self") with
  | some p => return some (← p _)
  | none => return none

/-- Only absence supplies a default. A present list must translate in full. -/
def fairOf (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (unit : Nat) :
    E (List (TFair .empty (Pipeline.Model.selfTy S) S)) :=
  match setting st "fairness" with
  | none => .ok []
  | some e =>
    let cx : Cx := { st, unit, fn := "fair", self := some "self" }
    (trFair S 1000 _ cx e).mapError fun reason =>
      s!"translator: the model's fairness is not modelled ({reason})"

/-- After `check`, only an assumption-only model lacks both a spec and explicit behavior. -/
def stateless (st : _root_.Surface.Check.St) : Bool :=
  !st.model.entries.any fun
    | .spec .. => true
    | .set k _ _ => k.text == "init" || k.text == "next"
    | _ => false

def deadlockOf (st : _root_.Surface.Check.St) : E Bool :=
  match setting st "deadlock" with
  | none => pure true
  | some (.mk (.bool b) _) => pure b
  | some _ => throw "translator: deadlock: not a Boolean"

/-- A model with its typing. -/
structure TModel where
  M : Pipeline.Model
  S : TypedTLA.Ty
  ok : M.Typed S

theorem mem_map_e {Γ : TyEnv} {τ : TypedTLA.Ty} (ts : List (Tm .empty Γ τ)) :
    ∀ φ ∈ ts.map (·.e), HasTypeM .empty Γ φ τ := by
  intro φ h
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  exact t.ok

/-- Assemble the checked components using the selected fairness translator.
The projected-obligation diagnostic additionally reads views at each action. -/
def trModelWith (st : _root_.Surface.Check.St)
    (readFair : (S : Ty) → Nat → E (List (TFair .empty (Pipeline.Model.selfTy S) S))) :
    E TModel := do
  let refs (k : String) : List SExpr := ((setting st k).map listOf).getD []
  if stateless st then
    -- `check` refused any other setting of a model without `init` and `next`.
    let assumes ← (refs "assumptions").mapM (assumption st)
    let deadlock ← deadlockOf st
    return ⟨{ assumes := assumes.map (·.e), init := .any [], next := .any [], invs := []
              deadlock, cfg := elabCfg }, .bool, {
      init := (Ta.any (Φ := .empty) (Γ := fun _ => none) (τ := .bool) []).ok
      next := (Ta.any (Φ := .empty) (Γ := Pipeline.Model.selfTy .bool) (τ := .bool) []).ok
      invs := by intro φ h; cases h
      fairness := by intro f h; cases h
      constraints := by intro φ h; cases h
      stepConstraints := by intro φ h; cases h
      stepProps := by intro φ h; cases h
      terminal := by intro φ h; cases h
      assumes := mem_map_e _ }⟩
  let (c, S) ← stateOf st
  let behavior ← behaviorOf st
  let (_, main, _) := behavior.init
  let assumes ← (refs "assumptions").mapM (assumption st)
  let init ← stepActOf st S behavior.init (fun _ => none) false
  let next ← stepActOf st S behavior.next (Pipeline.Model.selfTy S) true
  let typeOk ← typeOkOf st c S main
  let invs ← (refs "invariants").mapM (statePred st S)
  let fair ← readFair S behavior.unit
  let constraints ← (refs "constraints").mapM (statePred st S)
  let stepConstraints ← (refs "step_constraints").mapM (stepPred st S)
  let stepProps ← (refs "step_properties").mapM (stepPred st S)
  let terminal ← (setting st "terminal").mapM (statePred st S)
  let deadlock ← deadlockOf st
  let M : Pipeline.Model :=
    { assumes := assumes.map (·.e), init := init.a, next := next.a, deadlock
      invs := (typeOk.toList ++ invs).map (·.e)
      fairness := fair.map fun f => ⟨f.strong, f.act.a⟩, cfg := elabCfg
      constraints := constraints.map (·.e), stepConstraints := stepConstraints.map (·.e)
      stepProps := stepProps.map (·.e), terminal := terminal.map (·.e) }
  return ⟨M, S, {
    init := init.ok, next := next.ok
    invs := mem_map_e _
    fairness := by
      intro f h
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 h
      exact g.act.ok
    constraints := mem_map_e _, stepConstraints := mem_map_e _, stepProps := mem_map_e _
    terminal := by
      intro φ h
      cases terminal with
      | none => cases h
      | some t => cases h; exact t.ok
    assumes := mem_map_e _ }⟩

/-- **The model `check` accepted, translated, with its typing.** -/
def trModel (st : _root_.Surface.Check.St) : E TModel :=
  trModelWith st (fairOf st)

end Pipeline.Surface.Tr

namespace Pipeline.Surface.Tr

/-- **Every model the translator gives is well typed** (F0019 S4e, part (A)): its `init`,
`next`, invariants, fairness, constraints and assumptions have the types `Model.Typed`
asks, under the state type `t.S`. The derivations are built with the terms. -/
theorem trModel_typed {st : _root_.Surface.Check.St} {t : TModel} (_ : trModel st = .ok t) :
    t.M.Typed t.S := t.ok

end Pipeline.Surface.Tr
