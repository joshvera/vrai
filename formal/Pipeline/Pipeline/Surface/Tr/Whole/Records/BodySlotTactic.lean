import Lean.Elab.Tactic
import Lean.Meta.Tactic.Split
import Pipeline.Surface.Tr.Whole.Records.BodySlotWrites

/-! Follow the flow of source occurrences through matches, binds and state updates.
Each rule is a theorem about the actual value or checker call. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open Lean Meta Elab Tactic

private def splitValue : Name → Name
  | ``Prod.mk => ``Good.prod
  | ``List.cons => ``Good.uncons
  | ``Option.some => ``Good.unsome
  | ``_root_.Surface.Expr.mk => ``Good.ofMk
  | ``_root_.Surface.ExprKind.genericPath => ``Good.takeExprKind_genericPath
  | ``_root_.Surface.ExprKind.tuple => ``Good.takeExprKind_tuple
  | ``_root_.Surface.ExprKind.set => ``Good.takeExprKind_set
  | ``_root_.Surface.ExprKind.setOf => ``Good.takeExprKind_setOf
  | ``_root_.Surface.ExprKind.map => ``Good.takeExprKind_map
  | ``_root_.Surface.ExprKind.mapOf => ``Good.takeExprKind_mapOf
  | ``_root_.Surface.ExprKind.seq => ``Good.takeExprKind_seq
  | ``_root_.Surface.ExprKind.seqOf => ``Good.takeExprKind_seqOf
  | ``_root_.Surface.ExprKind.struct => ``Good.takeExprKind_struct
  | ``_root_.Surface.ExprKind.call => ``Good.takeExprKind_call
  | ``_root_.Surface.ExprKind.method => ``Good.takeExprKind_method
  | ``_root_.Surface.ExprKind.field => ``Good.takeExprKind_field
  | ``_root_.Surface.ExprKind.component => ``Good.takeExprKind_component
  | ``_root_.Surface.ExprKind.index => ``Good.takeExprKind_index
  | ``_root_.Surface.ExprKind.unary => ``Good.takeExprKind_unary
  | ``_root_.Surface.ExprKind.binary => ``Good.takeExprKind_binary
  | ``_root_.Surface.ExprKind.range => ``Good.takeExprKind_range
  | ``_root_.Surface.ExprKind.if_ => ``Good.takeExprKind_if_
  | ``_root_.Surface.ExprKind.match_ => ``Good.takeExprKind_match_
  | ``_root_.Surface.ExprKind.block => ``Good.takeExprKind_block
  | ``_root_.Surface.ExprKind.within => ``Good.takeExprKind_within
  | ``_root_.Surface.ExprKind.quant => ``Good.takeExprKind_quant
  | ``_root_.Surface.ExprKind.any => ``Good.takeExprKind_any
  | ``_root_.Surface.ExprKind.random => ``Good.takeExprKind_random
  | ``_root_.Surface.ExprKind.closure => ``Good.takeExprKind_closure
  | ``_root_.Surface.Arg.mk => ``Good.takeArg_mk
  | ``_root_.Surface.Param.mk => ``Good.takeParam_mk
  | ``_root_.Surface.Binder.mk => ``Good.takeBinder_mk
  | ``_root_.Surface.Arm.mk => ``Good.takeArm_mk
  | ``_root_.Surface.Stmt.let_ => ``Good.takeStmt_let_
  | ``_root_.Surface.Stmt.require => ``Good.takeStmt_require
  | ``_root_.Surface.Stmt.requireLet => ``Good.takeStmt_requireLet
  | ``_root_.Surface.Domain.in_ => ``Good.takeDomain_in_
  | ``_root_.Surface.Domain.type => ``Good.takeDomain_type
  | ``_root_.Surface.AnyBody.arms => ``Good.takeAnyBody_arms
  | ``_root_.Surface.AnyBody.block => ``Good.takeAnyBody_block
  | ``_root_.Surface.TypeDef.alias => ``Good.takeTypeDef_alias
  | ``_root_.Surface.TypeDef.variant => ``Good.takeTypeDef_variant
  | ``_root_.Surface.Payload.named => ``Good.takePayload_named
  | ``_root_.Surface.Payload.positional => ``Good.takePayload_positional
  | ``_root_.Surface.ModelEntry.set => ``Good.takeModelEntry_set
  | ``_root_.Surface.ModelEntry.const => ``Good.takeModelEntry_const
  | ``_root_.Surface.Block.mk => ``Good.unwrapBlock
  | ``Check.TypeName.alias => ``Good.alias
  | ``Check.Callable.formula => ``Good.formula
  | _ => .anonymous

private def valueRule : Name → Name
  | ``List.findSome? => ``Good.findSome
  | ``Option.map => ``Good.optionMap
  | ``Option.orElse => ``Good.alternative
  | ``Option.get! => ``Good.getBang
  | ``List.foldl => ``Good.fold
  | ``List.toArray => ``Good.toArray
  | ``Array.push => ``Good.arrayPush
  | ``Array.toList => ``Good.toList
  | ``List.filterMap => ``Good.filt
  | ``Array.set! => ``Good.setArray
  | ``Array.map => ``Good.mapArray
  | ``Array.modify => ``Good.modifyArray
  | ``List.reverse => ``Good.reverse
  | ``List.filter => ``Good.filter
  | ``List.cons => ``Good.cons
  | ``List.nil => ``Good.nil
  | ``Option.some => ``Good.some
  | ``Option.none => ``Good.none
  | ``Option.getD => ``Good.getD
  | ``List.lookup => ``Good.lookup
  | ``List.find? => ``Good.find
  | ``List.zip => ``Good.zip
  | ``List.zipIdx => ``Good.zipIdx
  | ``List.head! => ``Good.headBang
  | ``List.head? => ``Good.head
  | ``List.tail => ``Good.tail
  | ``List.take => ``Good.take
  | ``List.map => ``Good.listMap
  | ``HAppend.hAppend => ``Good.append
  | ``Prod.mk => ``Good.makePair
  | ``Prod.fst => ``Good.first
  | ``Prod.snd => ``Good.second
  | ``ForInStep.yield => ``Good.yielding
  | ``ForInStep.done => ``Good.done
  | ``Std.HashMap.get? => ``Good.read
  | ``Std.HashMap.insert => ``Good.insert
  | ``ite => ``Good.branch
  | ``_root_.Surface.Expr.k => ``Good.ofExpr
  | ``_root_.Surface.CtorDecl.payload => ``Good.payload
  | ``_root_.Surface.TypeItem.def_ => ``Good.defType
  | ``_root_.Surface.StructItem.fields => ``Good.defFields
  | ``_root_.Surface.FieldDecl.ty => ``Good.fieldTy
  | ``_root_.Surface.ImplItem.tyArgs => ``Good.argsImpl
  | ``_root_.Surface.ImplItem.items => ``Good.methods
  | ``_root_.Surface.FnItem.params => ``Good.fnParams
  | ``_root_.Surface.FnItem.ret => ``Good.fnRet
  | ``_root_.Surface.SpecItem.entries => ``Good.specEntries
  | ``Check.ResolvedModel.entries => ``Good.settings
  | ``Check.Callable.fn => ``Good.makeFn
  | ``Check.Callable.action => ``Good.makeAction
  | ``_root_.Surface.TypeExpr.mk => ``Good.headTy
  | _ => .anonymous


private def stateField : Name → Name
  | ``Check.St.names => ``Tables.names
  | ``Check.St.consts => ``Tables.consts
  | ``Check.St.genericStructs => ``Tables.structs
  | ``Check.St.genericTypes => ``Tables.types
  | ``Check.St.genericImpls => ``Tables.impls
  | ``Check.St.builtinImpls => ``Tables.builtin
  | ``Check.St.model => ``Tables.model
  | ``Check.St.specs => ``Tables.specs
  | ``Check.St.callables => ``Tables.calls
  | _ => .anonymous

private partial def component (want p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let t := (← inferType p).consumeMData
  if t.isAppOf ``And then
    if let some h ← component want (← mkAppM ``And.left #[p]) then return some h
    return ← component want (← mkAppM ``And.right #[p])
  if !t.isAppOf ``Good then return none
  let a := t.appArg!.consumeMData
  if a == want then return some p
  let mut rule := splitValue (a.getAppFn.constName?.getD .anonymous)
  if a.isAppOf ``Prod.mk then
    for split in [``Good.forType,``Good.forImpl,``Good.forStruct,``Good.forSpec] do
      if let some q ← observing? (mkAppM split #[p]) then return ← component want q
  if a.isAppOf ``_root_.Surface.TypeExpr.mk then
    for split in [``Good.tpath,``Good.ttuple,``Good.trange] do
      if let some q ← observing? (mkAppM split #[p]) then return ← component want q
  if rule.isAnonymous then return none
  component want (← mkAppM rule #[p])

private partial def free (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isForall then return ← free (← g.intro1).2
  let inst := t.getAppArgs[1]!.getAppFn.constName?.getD .anonymous
  if inst == ``trivialSupport then return ← g.assign (mkConst ``True.intro)
  let rule := match t.getAppArgs[0]!.getAppFn.constName?.getD .anonymous with
    | ``List => ``allList
    | ``Array => ``allArray
    | ``Std.HashMap => ``allTable
    | ``Option => ``allOpt
    | ``Prod => ``allPair
    | ``ForInStep => ``allStep
    | _ => .anonymous
  if rule.isAnonymous then throwError "nontrivial value"
  for m in ← g.applyConst rule do free m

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

private def source (v : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let field := stateField (v.getAppFn.constName?.getD .anonymous)
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOf ``State then
      if t.appArg! == v then return some (← mkAppM ``goodState #[d.toExpr])
      if !field.isAnonymous && t.appArg! == v.appArg! then
        return some (← mkAppM field #[← mkAppM ``State.toTables #[d.toExpr]])
    if !t.isAppOf ``Good then continue
    if let some p ← component v d.toExpr then return some p
  return none

private def project (e : Lean.Expr) : MetaM Lean.Expr := do
  if let some info ← getProjectionFnInfo? (e.getAppFn.constName?.getD .anonymous) then
    if let some x := e.getAppArgs[info.numParams]? then
      let x ← reduce x
      if x.isAppOf info.ctorName then return ← reduce x.getAppArgs[info.numParams+info.i]!
  return e

private partial def proveSlots (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then return ← proveSlots (← g.intro1).2

  if t.isAppOf ``Eq || t.isAppOf ``Ne || t.isAppOf ``Not then
    if (← observing? g.refl).isSome then return
    if (← observing? g.assumption).isSome then return
    let gs ← run g (evalTactic (← `(tactic| grind)))
    unless gs.isEmpty do throwError "mode mismatch {g}"
    return
  if t.isAppOf ``And then
    for m in ← g.applyConst ``And.intro do proveSlots m
    return
  if t.isAppOf ``Focus.clear then
    if (← observing? g.assumption).isSome then return
    for m in ← g.applyConst ``Good.span do proveSlots m
    return
  unless t.isAppOf ``Good || t.isAppOf ``State || t.isAppOf ``Safe do
    return ← g.assumption
  let n := t.appFn!.appArg!
  let e ← project (← reduce t.appArg!)
  if t.isAppOf ``Safe && e.isLet then
    let jpType : Lean.Expr → TacticM Lean.Expr := fun (fn : Lean.Expr) =>
      forallTelescope e.letType! fun args _ => do
        let mut post ← mkAppM ``Safe #[n,mkAppN fn args]
        for x in args.reverse do post ← mkArrow (← mkAppM ``Good #[n,x]) post
        mkForallFVars args post
    let ty ← jpType e.letValue!
    let p ← mkFreshExprMVar ty
    proveSlots p.mvarId!
    let proof ← mkAuxTheorem ty (← instantiateMVars p)
    return ← withLocalDeclD e.letName! e.letType! fun jp => do
      withLocalDeclD `cont (← jpType jp) fun rule => do
        let q ← mkFreshExprMVar (mkApp t.appFn! (e.letBody!.instantiate1 jp))
        proveSlots q.mvarId!
        let f ← mkLambdaFVars #[jp,rule] (← instantiateMVars q)
        g.assign (mkApp2 f e.letValue! proof)
  let head := e.getAppFn.constName?.getD .anonymous
  let g ← if e == t.appArg! then pure g else g.change (mkApp t.appFn! e)
  if t.isAppOf ``State then
    if (← observing? g.assumption).isSome then return
    if !e.isAppOf ``Check.St.mk then return ← proveSlots (← g.applyConst ``sameState).head!
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if !d.type.isAppOf ``State then continue
      if (← observing? do
          for m in ← g.apply (← mkAppOptM ``State.plain #[none,none,some e,some d.toExpr]) do m.refl).isSome then return
    throwError "missing write {e}"
  if t.isAppOf ``Good then
    if (← observing? (free g)).isSome then return
    if let some h ← source e then
      if ← isDefEq t (← inferType h) then return ← g.assign h
    if e.isAppOf ``default then
      for r in [``Good.hole,``Good.blockDefault,``Good.emptyTy,``Good.emptyArm,``Good.emptyBinder] do
        if (← observing? (g.applyConst r)).isSome then return
    if (← matchMatcherApp? e).isSome then
      for m in ← Split.splitMatch g e do proveSlots m
      return
    let mut rule := valueRule head
    if let .proj ``Prod i _ := e then
      rule := if i == 0 then ``Good.first else ``Good.second
    if head == ``GetElem?.getElem? || head == ``GetElem?.getElem! then
      let arr := e.getAppArgs[0]!.isAppOf ``Array
      rule := if head == ``GetElem?.getElem? then (if arr then ``Good.arrayIndex else ``Good.index)
        else (if arr then ``Good.arrayBang else ``Good.bang)
    if !rule.isAnonymous then
      for m in ← g.applyConst rule do proveSlots m
      return
    if head == ``default then
      let v ← whnf e
      if v != e then return ← proveSlots (← g.change (mkApp t.appFn! v))
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      let eq := d.type.consumeMData
      if !eq.isAppOf ``Eq then continue
      let left := eq.appFn!.appArg!
      if left == e then continue
      let v ← mkFreshExprMVar (← mkAppM ``Good #[n,left])
      let h ← mkAppM ``Good.rewrite #[d.toExpr,v]
      if let some p ← component e h then
        proveSlots v.mvarId!
        g.assign p
        return
    throwError "missing value {e} ({head})\n{g}"
  let rule ← match head with
    | ``Bind.bind => do
      let first := e.appFn!.appArg!
      let ty ← inferType first
      pure <| if first.isAppOf ``MonadState.get then ``read
        else if ty.isApp && ty.appArg!.isConstOf ``Unit then ``seqUnit else ``seq
    | ``Pure.pure => pure <| ``ret
    | ``MonadState.get => pure <| ``query
    | ``MonadStateOf.set => pure <| ``assign
    | ``modify => pure <| ``modifyState
    | ``MonadExcept.throw | ``Check.err | ``Check.bad => pure <| ``failure
    | ``MonadExcept.tryCatch => pure <| ``attempt
    | ``ite => pure <| ``either
    | ``dite => pure <| ``dependent
    | ``ForIn.forIn => do
      let xs ← inferType e.appFn!.appFn!.appArg!
      pure <| if xs.isAppOf ``Array then ``arrayLoop
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``eachStep
    | ``Array.mapM => pure ``arrayMap
    | ``List.mapM => pure <| if e.appFn!.appArg!.isConstOf ``Check.showTy then ``mapMembers else ``listMap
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
            for m in gs do proveSlots m
            return
      throwError "no rule for {head} in {e}\n{g}"
  for m in sub do proveSlots m

elab "checker_slots" : tactic => do
  proveSlots (← getMainGoal)
  replaceMainGoal []

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
