import Lean.Elab.Tactic
import Lean.Meta.Tactic.Split
import Pipeline.Surface.Tr.Whole.Records.CheckerEffects

/-! Follow the checker program, one monadic constructor at a time.
Every leaf is a proof about that very computation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

theorem sameFields {b : Bool} {s t : St} (input : Stable s t) (cur : t.cur = s.cur)
    (flags : modeBits t = modeBits s)
    (names : t.names = s.names) (generic : t.genericStructs = s.genericStructs)
    (order : t.callableOrder = s.callableOrder) (calls : t.callables = s.callables)
    (defs : t.fnDefs = s.fnDefs) (queue : t.pending = s.pending)
    (impls : t.genericImpls = s.genericImpls) (builtin : t.builtinImpls = s.builtinImpls)
    (clear : t.opaqueTys = s.opaqueTys) (kinds : t.genericTypes = s.genericTypes)
    (globals : t.ctors = s.ctors) (types : t.types = s.types)
    (origin : t.monoOrigin = s.monoOrigin) (cache : t.aliasTys = s.aliasTys)
    (values : t.boundExprs = s.boundExprs) (owners : t.boundNames = s.boundNames)
    (plain : t.resAt = s.resAt) (mono : t.monoRes = s.monoRes) (clash : t.resClash = s.resClash)
    (plan : constantPlan t = constantPlan s) (marks : t.monoClash = s.monoClash)
    (rows : t.derived = s.derived) (patterns : BodyQuant.PatternTrail s t) :
    Progress b s t :=
  ⟨.same input cur flags (fun _ => ⟨names,generic⟩) order calls defs queue,clear,.same order queue,
    by unfold Located; rw [impls,builtin,queue,show t.units = s.units from congrArg BodyLimits.Cache.Source.units input]; exact id,
    (fun _ => .same (congrArg BodyLimits.Cache.Source.units input) names kinds globals types origin cache),
    .same values owners,.same plain mono clash,plan,.same marks,.same rows calls,patterns,fun _ => .same values⟩

theorem arrayMap {b r} {α β : Type} {xs : Array α} {step : α → M β}
    (h : ∀ a, From b r (step a)) : From b r (xs.mapM step) := by
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp]
  exact seq (listMap fun a _ => h a) fun _ => ret

theorem beforeHeaders {s t : St} (input : Stable s t) (cur : t.cur = s.cur)
    (flags : modeBits t = modeBits s)
    (order : t.callableOrder = s.callableOrder) (calls : t.callables = s.callables)
    (defs : t.fnDefs = s.fnDefs) (queue : t.pending = s.pending)
    (impls : t.genericImpls = s.genericImpls) (builtin : t.builtinImpls = s.builtinImpls)
    (clear : t.opaqueTys = s.opaqueTys)
    (values : t.boundExprs = s.boundExprs) (owners : t.boundNames = s.boundNames)
    (plain : t.resAt = s.resAt) (mono : t.monoRes = s.monoRes) (clash : t.resClash = s.resClash)
    (plan : constantPlan t = constantPlan s) (marks : t.monoClash = s.monoClash)
    (rows : t.derived = s.derived) (patterns : BodyQuant.PatternTrail s t) :
    Progress false s t :=
  ⟨.same input cur flags (by simp) order calls defs queue,clear,.same order queue,
    by unfold Located; rw [impls,builtin,queue,show t.units = s.units from congrArg BodyLimits.Cache.Source.units input]; exact id,by simp,
    .same values owners,.same plain mono clash,plan,.same marks,.same rows calls,patterns,fun _ => .same values⟩

theorem arrayLoop {b r} {α β : Type} {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a c, From b r (step a c)) : From b r (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact loop h

open Lean Meta Elab Tactic in
private def closeField (g : MVarId) : TacticM Unit := do
  unless (← g.getType).isAppOf ``BodyQuant.PatternTrail do return ← g.refl
  if let some _ ← observing? (do
      for h in ← g.applyConst ``BodyQuant.PatternTrail.same do h.refl) then return
  let goal ← instantiateMVars (← g.getType)
  let target := goal.appArg!
  let field ← mkAppM ``St.typeClash #[target]
  let flags ← withReducible (whnf field)
  unless flags.isAppOfArity ``St.afterType 5 do throwError "expected a type conflict update, found {flags}"
  let rule := mkAppN (mkConst ``BodyQuant.PatternTrail.after)
    (goal.getAppArgs ++ flags.getAppArgs.extract 1 5)
  for h in ← g.apply rule do h.refl

open Lean Meta Elab Tactic in
private def writeStep (g : MVarId) : TacticM Unit := do
  if let some [] ← observing? (g.applyConst ``Progress.mark) then return
  for goal in ← g.applyConst ``sameFields do closeField goal

open Lean Meta Elab Tactic in
private def writeProof (g : MVarId) : TacticM Unit := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  for decl in (← getLCtx) do
    let ty ← instantiateMVars decl.type
    unless ty.isAppOf ``Progress do continue
    if ← isDefEq ty.appFn! t.appFn! then
      try
        let m ← mkFreshExprMVar (← mkAppM ``Progress
          #[t.getAppArgs[0]!,ty.appArg!,t.appArg!])
        let proof ← mkAppM ``Progress.trans #[decl.toExpr,m]
        writeStep m.mvarId!
        g.assign proof
        return
      catch _ => continue
  if t.getAppArgs[0]!.isConstOf ``Bool.false then
    for goal in ← g.applyConst ``beforeHeaders do closeField goal
    return
  writeStep g

open Lean in
private def stepRule (head : Name) : Name :=
  let scope := if [``Check.fairAt, ``Check.temporalAt, ``Check.fairnessInAt].contains head
    then `Formula else `Step
  match head with
  | .str _ id => (``Safe).getPrefix ++ scope ++ id.toName
  | _ => .anonymous

open Lean Meta Elab Tactic in
private partial def proveEffect (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall && t.bindingDomain!.isAppOf ``Located then return ← g.assumption
  if t.isForall then
    let (_,g) ← g.intro1
    return ← proveEffect g
  if t.isAppOf ``Progress then return ← writeProof g
  if t.isAppOf ``Safe then
    let (_,g) ← g.introN 2
    return ← proveEffect g
  unless t.isAppOf ``From do return ← g.assumption
  let mut e := t.appArg!
  repeat
    e := e.headBeta.consumeMData
    if e.isApp then
      let fn := e.getAppFn
      if fn.isMData then
        e := mkAppN fn.consumeMData e.getAppArgs
        continue
      if fn.isLambda then continue
      if fn.isLet then
        e := mkAppN (fn.letBody!.instantiate1 fn.letValue!) e.getAppArgs
        continue
    unless e.isLet do break
    -- Check the shared continuation of a do-block once, even when
    -- several successful branches of a match jump to it.
    if e.letName!.eraseMacroScopes == `__do_jp && e.letType!.isForall && e.letType!.getForallBody.isAppOf ``M then
      let ty ← forallTelescope e.letType! fun args _ => do
        let call := mkAppN e.letValue! args
        mkForallFVars args (← mkAppM ``From #[t.getAppArgs[1]!, t.getAppArgs[2]!, call])
      let p ← mkFreshExprMVar ty
      proveEffect p.mvarId!
      let proof ← mkAuxTheorem ty (← instantiateMVars p)
      return ← withLocalDeclD e.letName! e.letType! fun jp => do
        let prop ← forallTelescope e.letType! fun args _ => do
          mkForallFVars args (← mkAppM ``From #[t.getAppArgs[1]!, t.getAppArgs[2]!, mkAppN jp args])
        withLocalDeclD `cont prop fun rule => do
          let q ← mkFreshExprMVar (mkApp t.appFn! (e.letBody!.instantiate1 jp))
          proveEffect q.mvarId!
          let f ← mkLambdaFVars #[jp,rule] (← instantiateMVars q)
          g.assign (mkApp2 f e.letValue! proof)
    e := e.letBody!.instantiate1 e.letValue!
  let head := e.getAppFn.constName?.getD .anonymous
  let rule ← match head with
    | ``Bind.bind => pure <| if e.appFn!.appArg!.isAppOf ``MonadState.get then ``read else ``seq
    | ``Pure.pure => pure <| ``ret
    | ``MonadState.get => pure <| ``query
    | ``MonadStateOf.set => pure <| ``replaceState
    | ``modify => pure <| ``changeState
    | ``MonadExcept.throw | ``Check.err | ``Check.bad => pure <| ``failure
    | ``MonadExcept.tryCatch => pure <| ``attempt
    | ``ite => pure <| ``either
    | ``dite => pure <| ``dependent
    | ``ForIn.forIn => do
      let xs ← inferType e.appFn!.appFn!.appArg!
      pure <| if xs.isAppOf ``Array then ``arrayLoop
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``loop
    | ``Array.mapM => pure ``arrayMap
    | ``List.mapM => pure <| ``listMap
    | ``Option.mapM => pure <| ``optMap
    | ``List.allM => pure <| ``allM
    | ``List.findM? => pure <| ``findM
    | ``Check.inUnit => pure <| ``localUnit
    | _ => pure <| if head.isAnonymous then .anonymous else ``Safe ++ head.getString!.toName
  let g ← if e == t.appArg! then pure g else g.change (mkApp t.appFn! e)
  let sub ← if (← matchMatcherApp? e).isSome then Split.splitMatch g e
    else if (← getEnv).contains rule && (← Term.getDeclName?) != some rule then g.applyConst rule
    else if !head.isAnonymous && (← getEnv).contains (stepRule head) then
      g.applyConst (stepRule head)
    else if isPrivateName head then do
      let some body ← unfoldDefinition? e true | throwError "cannot unfold {head}"
      pure [← g.change (mkApp t.appFn! body)]
    else do
      for d in (← getLCtx).decls.toList.reverse do
        if let some d := d then
          if d.userName == rule || d.kind == .auxDecl then continue
          let type ← instantiateMVars d.type
          if d.userName == `cont then
            if e.getAppFn == type.getForallBody.appArg!.getAppFn then
              let app := mkAppN d.toExpr e.getAppArgs
              unless ← isDefEq (← inferType app) t do throwError "continuation changed scope"
              g.assign app
              return
            continue
          if type.isForall || type.isAppOf ``From || type.isAppOf ``Safe then
            if let some gs ← observing? (g.apply d.toExpr) then
              for m in gs do proveEffect m
              return
      throwError "no effect rule for {head} in {e}\n{g}"
  for m in sub do proveEffect m

open Lean Elab Tactic in
elab "checker_effect" : tactic => do
  let g ← getMainGoal
  proveEffect g
  replaceMainGoal []

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
