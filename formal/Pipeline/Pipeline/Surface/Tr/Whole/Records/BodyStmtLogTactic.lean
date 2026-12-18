import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogFlow

/-! F0019, #440. Specialize the CheckerTactic traversal to resolution
history. The field rule checks both the saved state and the restored
scope. Only noteRes can change a dispatch table. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M)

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
        for goal in ← m.mvarId!.applyConst ``sameFields do goal.refl
        g.assign proof
        return
      catch _ => continue
  for goal in ← g.applyConst ``sameFields do goal.refl

open Lean in
private def stepRule (head : Name) : Name :=
  let scope := if [``Check.fairAt, ``Check.temporalAt, ``Check.fairnessInAt].contains head
    then `Formula else `Step
  match head with
  | .str _ id => (``Safe).getPrefix ++ scope ++ id.toName
  | _ => .anonymous

open Lean Meta Elab Tactic in
private partial def proveLog (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then
    let (_,g) ← g.intro1
    return ← proveLog g
  if t.isAppOf ``Progress then return ← writeProof g
  if t.isAppOf ``Safe then
    let (_,g) ← g.intro1
    return ← proveLog g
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
        mkForallFVars args (← mkAppM ``From #[t.getAppArgs[1]!,t.getAppArgs[2]!, call])
      let p ← mkFreshExprMVar ty
      proveLog p.mvarId!
      let proof ← mkAuxTheorem ty (← instantiateMVars p)
      return ← withLocalDeclD e.letName! e.letType! fun jp => do
        let prop ← forallTelescope e.letType! fun args _ => do
          mkForallFVars args (← mkAppM ``From #[t.getAppArgs[1]!,t.getAppArgs[2]!, mkAppN jp args])
        withLocalDeclD `cont prop fun rule => do
          let q ← mkFreshExprMVar (mkApp t.appFn! (e.letBody!.instantiate1 jp))
          proveLog q.mvarId!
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
              for m in gs do proveLog m
              return
      throwError "no resolution rule for {head} in {e}\n{g}"
  for m in sub do proveLog m

open Lean Elab Tactic in
elab "check_log" : tactic => do
  let g ← getMainGoal
  proveLog g
  replaceMainGoal []

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
