import Pipeline.Surface.Tr.Whole.Records.BodyBoundFlow
import Pipeline.Surface.Tr.Whole.Records.BodySlotTactic

/-! F0019, #440. Thread the endpoint invariant through the checker.
Reuse the slot induction for syntax and the lexical traversal for
queries that never record bounds. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open Lean Meta Elab Tactic

private def preserveFrame (g : MVarId) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if (← observing? g.assumption).isSome then return
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if !(← instantiateMVars d.type).consumeMData.isAppOf ``Frame then continue
    if (← observing? do
      let rule ← mkAppOptM ``Frame.move #[none,none,none,none,some t.appArg!,some d.toExpr]
      for m in ← g.apply rule do m.refl).isSome then return
  throwError "unaccounted checker write {t}"

elab "bound_leaf" : tactic => do
  BodyExpr.Lexical.preserveProof ((``Frame).getPrefix ++ `Leaf) preserveFrame (← getMainGoal)
  replaceMainGoal []

private def reduce (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut e := e
  repeat
    let start := e
    e := e.headBeta.consumeMData
    if start != e then continue
    if e.isAppOf ``id then
      e := e.appArg!
      continue
    if e.isLet then
      if e.letName!.eraseMacroScopes == `__do_jp && e.letType!.isForall &&
          e.letType!.getForallBody.isAppOf ``Check.M then return e
      e := e.letBody!.instantiate1 e.letValue!
      continue
    if e.isApp then
      let f := e.getAppFn
      if f.isMData then
        e := mkAppN f.consumeMData e.getAppArgs
        continue
      if f.isLet then
        e := mkAppN (f.letBody!.instantiate1 f.letValue!) e.getAppArgs
        continue
      if let some r ← reduceProj? e then
        e := r
        continue
    break
  return e

private partial def prove (g : MVarId) : TacticM Unit := g.withContext do
  if ← g.isAssigned then return
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then return ← prove (← g.intro1).2
  if t.isAppOf ``Frame then return ← preserveFrame g
  unless t.isAppOf ``Safe do
    if (← observing? g.assumption).isSome then return
    let p ← mkFreshExprMVar t
    let goals ← run p.mvarId! (evalTactic (← `(tactic| checker_slots)))
    unless goals.isEmpty do throwError "remaining source obligation {t}"
    g.assign (← instantiateMVars p)
    return
  let n := t.appFn!.appArg!
  let e ← reduce t.appArg!
  if e.isLet then
    let jpType : Lean.Expr → TacticM Lean.Expr := fun (fn : Lean.Expr) =>
      forallTelescope e.letType! fun args _ => do
        let mut post ← mkAppM ``Safe #[t.appFn!.appFn!.appArg!,n,mkAppN fn args]
        for x in args.reverse do post ← mkArrow (← mkAppM ``Good #[n,x]) post
        mkForallFVars args post
    let ty ← jpType e.letValue!
    let p ← mkFreshExprMVar ty
    prove p.mvarId!
    let proof ← mkAuxTheorem ty (← instantiateMVars p)
    return ← withLocalDeclD e.letName! e.letType! fun jp => do
      withLocalDeclD `cont (← jpType jp) fun rule => do
        let q ← mkFreshExprMVar (mkApp t.appFn! (e.letBody!.instantiate1 jp))
        prove q.mvarId!
        let f ← mkLambdaFVars #[jp,rule] (← instantiateMVars q)
        g.assign (mkApp2 f e.letValue! proof)
  let head := e.getAppFn.constName?.getD .anonymous
  let g ← if e == t.appArg! then pure g else g.change (mkApp t.appFn! e)
  -- Concrete impl arguments are checked at the declaration unit.
  if head == ``ForIn.forIn then
    let xs := e.appFn!.appFn!.appArg!
    if xs.isAppOf ``List.zip && xs.getAppArgs[0]?.any (·.isConstOf ``_root_.Surface.TypeExpr) then
      let left := xs.appFn!.appArg!
      let unit ← if left.isAppOf ``_root_.Surface.ImplItem.tyArgs then do
          let v := left.appArg!
          if v.isAppOf ``Prod.snd then mkAppM ``Prod.fst #[v.appArg!]
          else if let .proj _ _ p := v then pure <| mkProj ``Prod 0 p
          else throwError "missing implementation unit for {left}"
        else do
          let some h := (← getLCtx).findDecl? fun d =>
            if d.type.isAppOf ``Good && d.type.appFn!.appArg!.isAppOf ``FocusFor.home
            then some d.type.appFn!.appArg!.appArg! else none
            | throwError "missing pattern unit for {left}"
          pure h
      let home ← mkAppM ``FocusFor.home #[n,unit]
      let a := (← inferType xs).appArg!
      let b ← inferType e.appFn!.appArg!
      let rule ← mkAppOptM ``loop #[none,some t.appFn!.appFn!.appArg!,some n,some a,some b,none,none,
        some xs,some e.appFn!.appArg!,some e.appArg!,some home]
      for m in ← g.apply rule do prove m
      return
  if Name.isPrefixOf `Surface.Check head then
    let leaf := (``Safe).getPrefix ++ `Leaf ++ head.getString!.toName
    if (← getEnv).contains leaf then
      let [keep,out] ← g.applyConst ``simple | throwError "expected query"
      for m in ← keep.applyConst leaf do prove m
      return ← prove out
  let rule ← match head with
    | ``Bind.bind => do
      let first := e.appFn!.appArg!
      let ty ← inferType first
      pure <| if first.isAppOf ``Check.unit then ``readUnit
        else if first.isAppOf ``MonadState.get then ``read
        else if ty.isApp && ty.appArg!.isConstOf ``Unit then ``seqUnit else ``seq
    | ``Pure.pure => pure <| ``ret
    | ``MonadStateOf.set => pure <| ``assign
    | ``modify => pure <| ``update
    | ``MonadExcept.throw | ``Check.err | ``Check.bad => pure <| ``failure
    | ``MonadExcept.tryCatch => pure <| ``attempt
    | ``ite => pure <| ``either
    | ``dite => pure <| ``dependent
    | ``ForIn.forIn => do
      let xs ← inferType e.appFn!.appFn!.appArg!
      pure <| if xs.isAppOf ``Array && xs.appArg!.isConstOf ``_root_.Surface.Span then ``eachSpan
        else if xs.isAppOf ``Array then ``arrayLoop
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``each
    | ``Array.mapM => pure ``arrayMap
    | ``List.mapM => pure <| ``listMap
    | ``Option.mapM => pure <| ``optMap
    | ``List.allM => pure <| ``allFor
    | ``List.findM? => pure <| ``findM
    | _ => pure <| if head.isAnonymous then .anonymous else ``Safe ++ head.getString!.toName
  let group := if [``Check.temporalAt,``Check.fairAt,``Check.fairnessInAt].contains head
    then `Formula else `Step
  let recRule := if head.isAnonymous then Name.anonymous else
    (``Safe).getPrefix ++ group ++ head.getString!.toName
  let sub ← if (← matchMatcherApp? e).isSome then Split.splitMatch g e
    else if (← getEnv).contains rule && (← Term.getDeclName?) != some rule then g.applyConst rule
    else if (← getEnv).contains recRule then g.applyConst recRule
    else if isPrivateName head then do
      let some body ← unfoldDefinition? e true | throwError "cannot unfold {head}"
      pure [← g.change (mkApp t.appFn! body)]
    else do
      for d in (← getLCtx).decls.toList.reverse do
        let some d := d | continue
        if d.kind == .auxDecl then continue
        if (← instantiateMVars d.type).getForallBody.isAppOf ``Safe then
          if let some gs ← observing? (g.apply d.toExpr) then
            for m in gs do prove m
            return
      throwError "no rule for {head} in {e}"
  for m in sub do prove m

elab "bound_flow" : tactic => do
  let g ← getMainGoal
  prove g
  let left ← getMVars (← instantiateMVars (mkMVar g))
  for m in left do
    if !(← m.isAssigned) then throwError "unassigned slot proof {m}"
  replaceMainGoal []

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
