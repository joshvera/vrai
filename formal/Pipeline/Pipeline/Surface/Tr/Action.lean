import Pipeline.Surface.Tr.Expr

/-!
# The translator's actions (F0019 S4e)

`trA` translates a step of `check`'s tree into a `Ta`, a Typed TLA action with its typing
(`HasActionTypeM`), in `elab`'s encoding (`Elab.elabA`, `elabBlockA`, `elabAny`, `inlineA`,
`elabLetCall`): a choice is `oneOf`, a guard `req`, a branch of `any` or of an `if` an `any`
branch, and the value of a step goes to the step's `Out`. An action called inside a step is
inlined, and its value goes on with the rest of the caller's block: the rest is translated
again at each step of the callee, in that step's typing context.

Operations of an effect's handler (the effect form) are refused.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- Where a step's value goes (`Elab.Out`): its type, and the action it becomes. -/
structure Out (Φ : FnTyEnv) (τ : Ty) where
  ty : Ty
  k : (Γ : TyEnv) → Tm Φ Γ ty → E (Ta Φ Γ τ)

/-- The next state itself. -/
def Out.top {Φ} (τ : Ty) : Out Φ τ := ⟨τ, fun _ v => pure (Ta.ret v)⟩

/-- `Elab.letsF`: a pattern's bindings around an action built under them. -/
def wrapLetsA {Φ} {τ : Ty} : List (PLet Φ) → (Γ : TyEnv) → ((Γ' : TyEnv) → E (Ta Φ Γ' τ)) →
    E (Ta Φ Γ τ)
  | [], Γ, body => body Γ
  | l :: ls, Γ, body => do
    return Ta.letAct l.x (← l.v Γ) (← wrapLetsA ls (Γ.extend l.x l.ty) body)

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
  | .mk (.method recv m args) _ => match cx.st.resAt.get? (cx.unit, m.span.lo, m.span.hi) with
    | some (.fn key) => if action key then some (key, some recv, args) else none
    | _ => none
  | .mk (.call (.mk (.path p) _) args) _ =>
    match cx.st.resAt.get? (cx.unit, p.span.lo, p.span.hi) with
    | some (.fn key) => if action key then some (key, none, args) else none
    | _ => none
  | _ => none

/-- Whether a receiver is the state: `self` or a local (`Elab.elabA`'s `state`). -/
def stateRecv (cx : Cx) : SExpr → Bool
  | .mk .selfValue _ => cx.self.isSome
  | .mk (.path ⟨[x], _⟩) _ => (cx.locals.lookup x.text).isSome
  | _ => false

mutual

/-- A step. -/
def trA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → Out Φ τ → SExpr → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, out, e => do
    let ret : E (Ta Φ Γ τ) := do out.k Γ (← trAt fuel Φ Γ cx out.ty e)
    match e with
    | .mk (.any binders body) _ => trAny fuel Φ Γ cx τ out binders body
    | .mk (.block (.mk stmts tail _)) _ => trBlockA fuel Φ Γ cx τ out stmts tail
    | .mk (.if_ c (.mk stmts tail _) (some otherwise)) _ =>
      let c ← trAt fuel Φ Γ cx .bool c
      return Ta.any [Ta.req c (← trBlockA fuel Φ Γ cx τ out stmts tail),
                     Ta.req (Tm.not c) (← trA fuel Φ Γ cx τ out otherwise)]
    | .mk (.method recv m _) _ =>
      match calledAction cx e with
      | some (key, _, args) =>
        if stateRecv cx recv then inlineA fuel Φ Γ cx τ key (some recv) args out else ret
      | none => let _ := m; ret
    | .mk (.match_ scrut arms) _ => trMatchA fuel Φ Γ cx τ out scrut arms
    | .mk (.random ..) _ => throw "translator: random"
    | _ => ret

/-- A block of a step: `let`s, choices and guards, then the step. -/
def trBlockA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → Out Φ τ → List SStmt →
    SExpr → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, out, stmts, tail => do
    match stmts with
    | [] => trA fuel Φ Γ cx τ out tail
    | .let_ (.mk (.path ⟨[x], _⟩) _) _
        (.mk (.call (.mk (.path ⟨[oneOf], _⟩) _) [.mk _ (.mk (.call (.mk (.path ⟨[maps], _⟩) _)
          [.mk _ d, .mk _ r]) _)]) _) _ :: rest =>
      if oneOf.text == "one_of" && maps.text == "maps" then
        trOneOfMaps fuel Φ Γ cx τ x.text d r fun Γ' cx' => trBlockA fuel Φ Γ' cx' τ out rest tail
      else trLet fuel Φ Γ cx τ out stmts tail
    | .let_ (.mk (.path ⟨[x], _⟩) _) _
        (.mk (.call (.mk (.path ⟨[oneOf], _⟩) _) [.mk _ s]) _) _ :: rest =>
      if oneOf.text == "one_of" then
        let s ← tr fuel Φ Γ cx s
        let t ← setElem "one_of" s.ty
        let v := cx.name x.text
        return Ta.oneOf v (← s.at (.set t) "one_of's set")
          (← trBlockA fuel Φ (Γ.extend v t) (cx.bind x.text) τ out rest tail)
      else trLet fuel Φ Γ cx τ out stmts tail
    | .let_ .. :: _ => trLet fuel Φ Γ cx τ out stmts tail
    | .require c _ :: rest =>
      return Ta.req (← trAt fuel Φ Γ cx .bool c) (← trBlockA fuel Φ Γ cx τ out rest tail)
    | .requireLet pat v _ :: rest =>
      -- The step is disabled where the pattern does not match.
      let c ← cx.checkTy v.sp
      let e ← tr fuel Φ Γ cx v
      let tmp := cx.name s!"__l{fuel}"
      let r ← matchPat fuel cx pat c e.ty (fun _ => varAt tmp e.ty)
      let Γt := Γ.extend tmp e.ty
      return Ta.letAct tmp e.tm (Ta.req (← r.cond Γt)
        (← wrapLetsA r.lets Γt fun Γ' => trBlockA fuel Φ Γ' r.cx τ out rest tail))

/-- A `let` that is not a choice: a call of an action, or a value bound to a pattern. -/
def trLet : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → Out Φ τ → List SStmt →
    SExpr → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, out, stmts, tail => do
    let .let_ pat _ v _ :: rest := stmts | throw "translator: not a let"
    let tmp := cx.name s!"__l{fuel}"
    match calledAction cx v with
    | some (key, recv, args) =>
      -- Each step of the action, its value bound to the pattern, then the rest of the block.
      let (_, _, _, retC) ← actionOf cx key
      let ret ← cx.lay retC
      let r ← matchPat fuel cx pat retC ret (fun _ => varAt tmp ret)
      if !r.isTrue then throw "translator: a let with a pattern that may not match"
      let k : (Γ' : TyEnv) → Tm Φ Γ' ret → E (Ta Φ Γ' τ) := fun Γ' w => do
        return Ta.letAct tmp w (← wrapLetsA r.lets (Γ'.extend tmp ret) fun Γ'' =>
          trBlockA fuel Φ Γ'' r.cx τ out rest tail)
      inlineA fuel Φ Γ cx τ key recv args ⟨ret, k⟩
    | none =>
      let e ← tr fuel Φ Γ cx v
      match pat with
      | .mk (.path ⟨[x], _⟩) _ =>
        let xv := cx.name x.text
        return Ta.letAct xv e.tm (← trBlockA fuel Φ (Γ.extend xv e.ty) (cx.bind x.text) τ out rest tail)
      | pat =>
        let c ← cx.checkTy v.sp
        let r ← matchPat fuel cx pat c e.ty (fun _ => varAt tmp e.ty)
        if !r.isTrue then throw "translator: a let with a pattern that may not match"
        return Ta.letAct tmp e.tm (← wrapLetsA r.lets (Γ.extend tmp e.ty) fun Γ' =>
          trBlockA fuel Φ Γ' r.cx τ out rest tail)

/-- `let x = one_of(maps(d, r))`: one choice from `r` for each element of the closed set
`d`, then the map; a choice from the set of the maps where the keys depend on the state. -/
def trOneOfMaps : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → String → SExpr → SExpr →
    ((Γ' : TyEnv) → Cx → E (Ta Φ Γ' τ)) → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, x, d, r, rest => do
    let dT ← tr fuel Φ Γ cx d
    let rT ← tr fuel Φ Γ cx r
    let kt ← setElem "maps" dT.ty
    let vt ← setElem "maps" rT.ty
    let xv := cx.name x
    let cx' := cx.bind x
    let keys? : E (List (Tm Φ Γ kt)) := closedElems "maps" kt dT.tm.e
    match keys? with
    | .error _ =>
      return Ta.oneOf xv (Tm.setMaps (← dT.at (.set kt) "a set") (← rT.at (.set vt) "a set"))
        (← rest (Γ.extend xv (.map kt vt)) cx')
    | .ok keys =>
      let pick (i : Nat) : Var := cx.name s!"{x}#{i}"
      -- The choices, innermost the map and the rest.
      let rec picks : List Nat → (Γ' : TyEnv) → E (Ta Φ Γ' τ)
        | [], Γ' => do
          let ks : List (Tm Φ Γ' kt) ← closedElems "maps" kt dT.tm.e
          let m ← (ks.zipIdx).foldlM (fun m (k, i) => do
            return Tm.mapUpdate m k (← varAt (pick i) vt)) (Tm.mapEmpty kt vt)
          return Ta.letAct xv m (← rest (Γ'.extend xv (.map kt vt)) cx')
        | i :: is, Γ' => do
          let r' ← trAt fuel Φ Γ' cx (.set vt) r
          return Ta.oneOf (pick i) r' (← picks is (Γ'.extend (pick i) vt))
      picks (List.range keys.length) Γ

/-- `any binders { .. }`: a choice per binder, then the arms or the block. -/
def trAny : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → Out Φ τ → List SBinder →
    _root_.Surface.AnyBody → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, out, binders, body => do
    match binders, body with
    | [], .arms arms => return Ta.any (← arms.mapM (trA fuel Φ Γ cx τ out))
    | [], .block (.mk stmts tail _) => trBlockA fuel Φ Γ cx τ out stmts tail
    | .mk (.mk (.path ⟨[x], _⟩) _)
        (.in_ (.mk (.call (.mk (.path ⟨[maps], _⟩) _) [.mk _ d, .mk _ r]) _)) _ :: bs, body =>
      if maps.text != "maps" then throw "translator: not yet this any"
      trOneOfMaps fuel Φ Γ cx τ x.text d r fun Γ' cx' => trAny fuel Φ Γ' cx' τ out bs body
    | .mk pat dom _ :: bs, body =>
      let (d, c, _) ← binderDom fuel Φ Γ cx pat.sp dom
      let t ← setElem "a choice's domain" d.ty
      let d ← d.at (.set t) "a choice's domain"
      let (v, lets, cx') ← bindPat fuel cx pat c t
      return Ta.oneOf v d (← wrapLetsA lets (Γ.extend v t) fun Γ' =>
        trAny fuel Φ Γ' cx' τ out bs body)

/-- A match as a step (`Elab.elabA`): one guarded branch per constructor, its first arm. -/
def trMatchA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → Out Φ τ → SExpr →
    List _root_.Surface.Arm → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, out, scrut, arms => do
    let c ← cx.checkTy scrut.sp
    let s ← tr fuel Φ Γ cx scrut
    let ctors ← cx.ctorInfo c
    let pts ← cx.payloadTys c
    let (sv, pv, tmp) := (cx.name "__s", cx.name "__p", cx.name "__m")
    let sty := Front.sumTy pts
    let Γs := Γ.extend sv s.ty
    let svO : Open Φ sty := fun Γ' => varAt sv sty
    let branches ← ctors.zipIdx.mapM fun ((name, fs), i) => do
      let some (binds, body) := arms.findSome? fun (.mk pat body _) =>
          (patBinds name (fs.map (·.name)) fuel pat).map (·, body)
        | throw s!"translator: a match without an arm for {name}"
      let binds ← binds
      let ts ← fs.mapM (cx.lay ·.ty)
      let P := pts.getD i .bool
      let b ← if binds.isEmpty then trA fuel Φ Γs cx τ out body else do
        let Γp := Γs.extend pv P
        pure (Ta.letAct pv (← payloadAt tmp pv pts i svO P Γs)
          (← trBindsA fuel Φ Γp cx τ out ts pv binds body))
      return Ta.req (← isCtor tmp pts i svO Γs) b
    return Ta.letAct sv s.tm (Ta.any branches)

/-- An arm's step under its bound fields: `let v = fld i n pv` for each, in order. -/
def trBindsA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → Out Φ τ → (ts : List Ty) →
    Var → List (Nat × String) → SExpr → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, out, ts, pv, binds, body => do
    match binds with
    | [] => trA fuel Φ Γ cx τ out body
    | (i, v) :: rest =>
      let f ← Tm.field ts i (← varAt (Φ := Φ) (Γ := Γ) pv (Front.tupTy ts))
      let x := cx.name v
      return Ta.letAct x f.tm (← trBindsA fuel Φ (Γ.extend x f.ty) (cx.bind v) τ out ts pv rest body)

/-- A call of an action, inlined (`Elab.inlineA`): `self` bound if it is not a variable, then
each argument, then the action's body, each of whose steps goes on with `out`. -/
def inlineA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → String → Option SExpr →
    List SArg → Out Φ τ → E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, key, recv, args, out => do
    let (f, u, params, retC) ← actionOf cx key
    let fname := f.name.text
    if cx.stack.contains fname then throw (recErr fname)
    let ptys ← params.mapM cx.lay
    let ret ← cx.lay retC
    let callee : Cx := { st := cx.st, unit := u, fn := fname, stack := fname :: cx.stack,
                         recs := cx.recs }
    -- The callee's steps, as values of its result type, go on as the caller's.
    let out' : Out Φ τ := ⟨ret, fun Γ' v => do out.k Γ' (← v.at? out.ty "a step's value")⟩
    let .mk stmts tail _ := f.body
    match f.selfParam, recv, ptys with
    | some _, some recv, _ :: pts =>
      let r ← tr fuel Φ Γ cx recv
      match r.tm.e with
      | .var v =>
        bindParamsA fuel Φ Γ cx { callee with self := some v } τ f.params pts args out' stmts tail
      | _ =>
        let sv := callee.name "self"
        return Ta.letAct sv r.tm (← bindParamsA fuel Φ (Γ.extend sv r.ty) cx
          { callee with self := some sv } τ f.params pts args out' stmts tail)
    | none, none, pts => bindParamsA fuel Φ Γ cx callee τ f.params pts args out' stmts tail
    | _, _, _ => throw s!"translator: {fname}: self and the receiver do not match"

/-- An action's parameters bound to the arguments in order (`letAct`), then its body. -/
def bindParamsA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → Cx → (τ : Ty) →
    List _root_.Surface.Param → List Ty → List SArg → Out Φ τ → List SStmt → SExpr →
    E (Ta Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, callee, τ, params, ptys, args, out, stmts, tail => do
    match params, ptys, args with
    | [], [], [] => trBlockA fuel Φ Γ callee τ out stmts tail
    | .mk p _ _ :: ps, t :: ts, .mk _ a :: as =>
      let v ← trAt fuel Φ Γ cx t a
      let x := callee.name p.text
      return Ta.letAct x v (← bindParamsA fuel Φ (Γ.extend x t) cx (callee.bind p.text) τ ps ts
        as out stmts tail)
    | _, _, _ => throw "translator: wrong number of arguments"

end

end Pipeline.Surface.Tr
