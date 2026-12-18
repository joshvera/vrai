import Lean.Elab.Tactic
import Lean.Meta.Tactic.Split
import Pipeline.Surface.Tr.Whole.Records.BodySlotInputs

/-! Follow the flow of source occurrences through matches, binds and state updates.
Each rule is a theorem about the actual value or checker call. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open Lean Meta Elab Tactic

variable {ρ : SlotRole}

theorem FocusFor.markedOther {names : Bool} {k : FocusAt names} {sp} : k.marked sp := by
  cases names <;> exact True.intro

theorem Good.fieldValue {k : FocusFor ρ} {x : _root_.Surface.Ident × Option _root_.Surface.Expr}
    (h : Good k x) : Good k x.2 := h.2

theorem Good.shorthand {k : FocusFor ρ} {x : _root_.Surface.Ident × Option _root_.Surface.Expr}
    (h : Good k x) (empty : x.2 = Option.none) : k.named x.1.span := by
  have allowed := h.1
  rw [empty] at allowed
  exact allowed

theorem Good.implRight {k : FocusFor ρ} {x : Nat × ImplItem} (h : Good k x) :
    Good (k.home x.1) x.2 := h

variable {α β : Type} [Support α] [Support β] {n : FocusFor ρ}
open _root_.Surface.Check (M)

theorem eachAt (u : Nat) {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (items : Good (n.home u) xs) (acc : Good n init)
    (body : ∀ a c, Good (n.home u) a → Good n c → Safe n (step a c)) :
    Safe n (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret acc
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (body x init (items _ (.head _)) acc)
    intro out good
    cases out with
    | done v => exact ret good
    | yield v => exact ih (fun _ i => items _ (.tail _ i)) good


omit [Support α] in
theorem skipItems {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (acc : Good n init)
    (body : ∀ a c, Good n c → Safe n (step a c)) :
    Safe n (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact ret acc
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply seq (body x init acc)
    intro out good
    cases out with
    | done v => exact ret good
    | yield v => exact ih good


omit [Support α] in
theorem skipUnits {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (acc : Good n init) (body : ∀ a c, Good n c → Safe n (step a c)) :
    Safe n (forIn xs init step) := by
  rw [← Array.forIn_toList]; exact skipItems acc body

private def splitValue : Name → Name
  | ``_root_.Surface.Item.use => ``Good.Item_use
  | ``_root_.Surface.Item.type => ``Good.Item_type
  | ``_root_.Surface.Item.model => ``Good.Item_model
  | ``_root_.Surface.Item.struct => ``Good.Item_struct
  | ``_root_.Surface.Item.fn => ``Good.Item_fn
  | ``_root_.Surface.Item.spec => ``Good.Item_spec
  | ``_root_.Surface.Item.impl => ``Good.Item_impl
  | ``_root_.Surface.Item.const => ``Good.Item_const
  | ``_root_.Surface.Given.type => ``Good.typedGiven
  | ``Prod.mk => ``Good.prod
  | ``List.cons => ``Good.uncons
  | ``Option.some => ``Good.unsome
  | ``_root_.Surface.Expr.mk => ``Good.ofMk
  | ``_root_.Surface.ExprKind.path => ``Good.takeExprKind_path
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
  | ``_root_.Surface.ExprKind.guardedMatch => ``Good.takeExprKind_guardedMatch
  | ``_root_.Surface.ExprKind.try_ => ``Good.takeExprKind_try_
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
  | ``_root_.Surface.Block.mk => ``Good.unwrapBlock
  | ``Check.TypeName.alias => ``Good.alias
  | ``Check.Callable.formula => ``Good.formula
  | _ => .anonymous

private def valueRule : Name → Name
  | ``_root_.Surface.File.items => ``Good.fileItems
  | ``_root_.Surface.Check.SrcUnit.used => ``Good.used
  | ``_root_.Surface.Check.SrcUnit.file => ``Good.file
  | ``_root_.Surface.StructItem.derived => ``Good.derived
  | ``_root_.Surface.Check.constItems => ``Good.constants
  | ``_root_.Surface.UseItem.givens => ``Good.givens
  | ``_root_.Surface.ConstItem.ty => ``Good.declared
  | ``_root_.Surface.Check.ConstDef.mk => ``Good.putConst
  | ``_root_.Surface.Check.TypeName.alias => ``Good.putName
  | ``_root_.Surface.Check.TypeName.def_ => ``Good.putId
  | ``_root_.Surface.Check.Callable.formula => ``Good.putFormula
  | ``EmptyCollection.emptyCollection => ``Good.emptyTable
  | ``Std.HashMap.getD => ``Good.mapD
  | ``Std.HashMap.get! => ``Good.atBang
  | ``List.findSome? => ``Good.findSome
  | ``_root_.Surface.Arg.value => ``Good.argValue
  | ``Check.blockTail => ``Good.blockTail
  | ``Check.listOf => ``Good.listOf
  | ``Check.chain => ``Good.chain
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
  if t.isAppOf ``FocusFor.named || t.isAppOf ``FocusFor.marked then
    if (want.isAppOf ``FocusFor.named || want.isAppOf ``FocusFor.marked) && (← isDefEq t want) then return some p
    return none
  if !t.isAppOf ``Good then return none
  let a := t.appArg!.consumeMData
  if a == want then return some p
  let mut rule := splitValue (a.getAppFn.constName?.getD .anonymous)
  if a.isAppOf ``Prod.mk then
    if want.isAppOf ``FocusFor.named then
      if let some q ← observing? (mkAppM ``Good.fieldShort #[p]) then
        if ← isDefEq want (← inferType q) then return some q
    for split in [``Good.fieldRow,``Good ++ `unpack,``Good.fromUse,``Good.fromAlias,``Good.defGiven,
        ``Good.forType,``Good.forImpl,``Good.forStruct,``Good.forSpec] do
      if (← getEnv).contains split then
        if let some q ← observing? (mkAppM split #[p]) then return ← component want q
  if a.isAppOf ``_root_.Surface.TypeExpr.mk then
    for split in [``Good.tpath,``Good.ttuple,``Good.trange] do
      if let some q ← observing? (mkAppM split #[p]) then return ← component want q
  if rule.isAnonymous then return none
  component want (← mkAppM rule #[p])

private partial def free (g : MVarId) (fuel : Nat := 18) : MetaM Unit := g.withContext do
  if fuel == 0 then throwError "nontrivial value"
  let t ← instantiateMVars (← g.getType)
  if t.isForall then return ← free (← g.intro1).2 (fuel-1)
  let inst := t.getAppArgs[1]!.getAppFn.constName?.getD .anonymous
  if inst == ``trivialSupport || inst == ``Good.opaqueReturns || inst == ``Good.deferredValue then return ← g.assign (mkConst ``True.intro)
  let rule := match t.getAppArgs[0]!.getAppFn.constName?.getD .anonymous with
    | ``List => ``allList
    | ``Array => ``allArray
    | ``Std.HashMap => ``allTable
    | ``Option => ``allOpt
    | ``Prod => ``allPair
    | ``ForInStep => ``allStep
    | _ => .anonymous
  if rule.isAnonymous then throwError "nontrivial value"
  for m in ← g.applyConst rule do free m (fuel-1)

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

private def matchState (g : MVarId) (r : Name) (d : LocalDecl) (v : Lean.Expr) :
    TacticM (List MVarId) := do
  let a ← mkAppOptM r #[none,none,none,some v,some d.toExpr]
  g.apply a

private def checkMode (g : MVarId) : TacticM Unit := do
  let mut h := g
  for d in ← getLCtx do
    if !d.type.isAppOf ``State then continue
    for field in [``State.instance_,``State.synthetic,``State.cur,``State.within] do
      let p ← mkAppM field #[d.toExpr]
      h := (← (← h.assert `flag (← inferType p) p).intro1).2
  let gs ← run h (evalTactic (← `(tactic| (unfold Mode.owner; grind))))
  unless gs.isEmpty do throwError "owner not fixed {g}"

private def observed (g : MVarId) (d : LocalDecl) (_v : Lean.Expr) :
    TacticM (List MVarId) := do
  for r in [``Address.same,``Address.ordinary,``Address.mono,``Address.clash,``Address.new] do
    if let some gs ← observing? do
        let gs ← g.applyConst r
        let some g0 := gs.head? | throwError "state"
        unless ← isDefEq (← g0.getType) d.type do throwError "wrong owner"
        g0.assign d.toExpr
        let gs := gs.drop 1
        for m in gs.take 5 do m.refl
        pure (gs.drop 5)
      then return gs
  throwError "unclassified side table update"

private partial def proveSlots (g : MVarId) : TacticM Unit := g.withContext do
  if ← g.isAssigned then return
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
  if t.isAppOf ``FocusFor.clear then
    if (← observing? g.assumption).isSome then return
    for m in ← g.applyConst ``Good.span do proveSlots m
    return
  if t.isAppOf ``FocusFor.named || t.isAppOf ``FocusFor.marked then
    if (← observing? g.assumption).isSome then return
    if (← observing? (g.applyConst ``True.intro)).isSome then return
    if t.isAppOf ``FocusFor.marked && (← observing? (g.applyConst ``FocusFor.markedOther)).isSome then return
    if let some h ← source t then return ← g.assign h
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      let eq := d.type.consumeMData
      if !eq.isAppOf ``Eq then continue
      let left := eq.appFn!.appArg!
      if left.isAppOf ``Prod.snd || left.isProj then
        for row in ← getLCtx do
          if !row.type.isAppOf ``Good then continue
          if let some p ← observing? (mkAppM ``Good.shorthand #[row.toExpr,d.toExpr]) then
            if ← isDefEq t (← inferType p) then return ← g.assign p
      let v ← mkFreshExprMVar (← mkAppM ``Good #[t.appFn!.appArg!,left])
      let h ← mkAppM ``Good.rewrite #[d.toExpr,v]
      if let some p ← component t h then
        proveSlots v.mvarId!
        g.assign p
        return
    throwError "missing source occurrence {t}\n{g}"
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
          for m in ← g.apply (← mkAppOptM ``State.plain #[none,none,none,some e,some d.toExpr]) do m.refl).isSome then return
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if !d.type.isAppOf ``State then continue
      if let some more ← observing? do
          let goals ← matchState g ``State.keep d e
          for m in goals.take 8 do m.refl
          goals[9]!.refl
          goals[11]!.refl
          goals[12]!.refl
          let rest ← observed goals[10]! d e
          pure (goals[8]! :: rest)
        then
          for m in more do
            if ← m.isAssigned then continue
            let ty ← instantiateMVars (← m.getType)
            if ty.isAppOf ``Eq then
              if ty.appFn!.appArg!.isAppOf ``Mode.owner then checkMode m
              else
                let eq ← mkAppM ``State.cur #[d.toExpr]
                if ← isDefEq (← inferType eq) ty then m.assign eq else checkMode m
            else proveSlots m
          return
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if !d.type.isAppOf ``State then continue
      if let some remaining ← observing? do
          let goals ← matchState g ``State.register d e
          for m in goals.take 7 do m.refl
          pure (goals.drop 7)
        then
          for m in remaining do proveSlots m
          return
    throwError "missing write {e}"

  if t.isAppOf ``Good then
    if (← observing? (free g)).isSome then return
    if head == ``Check.SrcUnit.used then
      if let some h ← source e.appArg! then
        let p ← mkAppM ``Good.used #[h]
        if ← isDefEq t (← inferType p) then return ← g.assign p
    if n.isAppOf ``FocusFor.home && n.appArg!.isAppOf ``Check.St.cur then
      for d in ← getLCtx do
        if !d.type.isAppOf ``State || d.type.appArg! != n.appArg!.appArg! then continue
        let p ← mkAppM ``State.cur #[d.toExpr]
        let res ← g.rewrite t p
        return ← proveSlots (← g.replaceTargetEq res.eNew res.eqProof)
    if head == ``_root_.Surface.Check.SrcUnit.file && e.appArg!.isAppOf ``GetElem?.getElem! then
      for m in ← g.applyConst ``Good.fileAt do proveSlots m
      return
    if head == ``Prod.mk then
      for put in [``Good.putAlias,``Good.putSpec,``Good.putGiven,``Good.putType,
          ``Good.putImpl,``Good.putStruct] do
        if let some gs ← observing? (g.applyConst put) then
          for m in gs do proveSlots m
          return
    if head == ``HAppend.hAppend && t.getAppArgs[0]!.isAppOf ``Array then
      if let some gs ← observing? (g.applyConst ``Good.appendArray) then
        for m in gs do proveSlots m
        return
    if (← observing? (g.applyConst ``emptySpans)).isSome then return
    if let some gs ← observing? (g.applyConst ``pushSpan) then
      for m in gs do proveSlots m
      return
    if head == ``Prod.mk && (← getEnv).contains (``Good ++ `pack) then
      if let some gs ← observing? (g.applyConst (``Good ++ `pack)) then
        for m in gs do proveSlots m
        return
    if head == ``Prod.snd || e.isProj then
      for d in ← getLCtx do
        if d.type.isAppOf ``Good then
          for r in [``Good.implRight, ``Good.fieldValue] do
            if let some p ← observing? (mkAppM r #[d.toExpr]) then
              if ← isDefEq t (← inferType p) then return ← g.assign p
    if head == ``_root_.Surface.ConstItem.ty && e.appArg!.isAppOf ``Check.ConstDef.item then
      for m in ← g.applyConst ``Good.constType do proveSlots m
      return
    if let some h ← source e then
      if ← isDefEq t (← inferType h) then return ← g.assign h
    if e.isAppOf ``default then
      for r in [``Good.emptyDef,``Good.hole,``Good.blockDefault,``Good.emptyTy,``Good.emptyArm] do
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
  if head == ``ForIn.forIn then
    let xs := e.appFn!.appFn!.appArg!
    if (← Term.getDeclName?) == some (``Safe ++ `checkGivens) then
      let rule := if (← inferType xs).isAppOf ``Array then ``skipUnits else ``skipItems
      for m in ← g.applyConst rule do proveSlots m
      return
    if xs.isAppOf ``_root_.Surface.UseItem.givens || (xs.isAppOf ``_root_.Surface.File.items &&
        xs.appArg!.isAppOf ``Check.SrcUnit.file && xs.appArg!.appArg!.isAppOf ``GetElem?.getElem!) then
      let mut unit := none
      if xs.isAppOf ``_root_.Surface.UseItem.givens then
        for d in ← getLCtx do
          let ty := d.type
          if !ty.isAppOf ``Eq then continue
          let p := ty.appArg!
          if p.isAppOf ``Option.some && p.appArg!.isAppOf ``Prod.mk &&
              p.appArg!.appFn!.appArg! == xs.appArg! then unit := some p.appArg!.appArg!
      else unit := some xs.appArg!.appArg!.appArg!
      let some u := unit | throwError "missing unit {xs}"
      let a := (← inferType xs).appArg!
      let b ← inferType e.appFn!.appArg!
      for m in ← g.apply (← mkAppOptM ``eachAt #[none,some a,some b,none,none,some n,some u]) do proveSlots m
      return
    if xs.isAppOf ``List.zip && xs.getAppArgs[0]!.isConstOf ``_root_.Surface.TypeExpr then
      let left := xs.appFn!.appArg!
      let u ← if left.isAppOf ``_root_.Surface.ImplItem.tyArgs then do
          let v := left.appArg!
          if v.isAppOf ``Prod.snd then mkAppM ``Prod.fst #[v.appArg!]
          else if let .proj _ _ p := v then pure <| mkProj ``Prod 0 p
          else throwError "impl expr {v}"
        else do
          let some p ← source left | throwError "missing list {left}"
          let mode := (← inferType p).appFn!.appArg!
          unless mode.isAppOf ``FocusFor.home do throwError "expected home for {left}"
          pure mode.appArg!
      let a := (← inferType xs).appArg!
      let b ← inferType e.appFn!.appArg!
      for m in ← g.apply (← mkAppOptM ``eachAt #[none,some a,some b,none,none,some n,some u]) do proveSlots m
      return
  if head == ``Check.expectedV && e.appArg!.isAppOf ``Option.some then
    if let some gs ← observing? (g.applyConst (``Safe ++ `expectedInt)) then
      for m in gs do proveSlots m
      return
  let rule ← match head with
    | ``Bind.bind => do
      let first := e.appFn!.appArg!
      let ty ← inferType first
      pure <| if first.isAppOf ``Check.specSettings then (``Safe).getPrefix ++ `seqSpec
        else if first.isAppOf ``MonadState.get then ``read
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
      pure <| if xs.isAppOf ``Array && xs.appArg!.isConstOf ``_root_.Surface.Span then ``eachSpan
        else if xs.isAppOf ``Array then ``arrayLoop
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
  let g ← getMainGoal
  proveSlots g
  let left ← getMVars (← instantiateMVars (mkMVar g))
  for m in left do
    if !(← m.isAssigned) then throwError "unassigned slot proof {m}"
  replaceMainGoal []

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
