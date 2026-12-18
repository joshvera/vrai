import Lean.Elab.Tactic
import Lean.Meta.Tactic.Split
import Pipeline.Surface.Tr.Whole.Records.CheckerIndexValues

/-! Follow the flow of types through matches, binds and state updates.
Each rule is a theorem about the actual value or checker call. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open Lean Meta Elab Tactic

private def splitValue : Name → Name
  | ``Prod.mk => ``Good.prod
  | ``List.cons => ``Good.uncons
  | ``Option.some => ``Good.unsome
  | ``Check.Ty.option => ``Good.optTy
  | ``Check.Ty.set => ``Good.setTy
  | ``Check.Ty.seq => ``Good.seqTy
  | ``Check.Ty.map => ``Good.mapTy
  | ``Check.Ty.tuple => ``Good.tupleTy
  | ``Check.TypeName.def_ => ``Good.named
  | ``Check.Callable.fn => ``Good.fn
  | ``Check.Callable.action => ``Good.action
  | ``Check.DefKind.struct => ``Good.records
  | ``Check.DefKind.variant => ``Good.variants
  | _ => .anonymous

private def valueRule : Name → Name
  | ``List.findSome? => ``Good.findSome
  | ``Option.map => ``Good.optionMap
  | ``Check.TypeDef.mk => ``Good.row
  | ``Check.DefKind.atoms => ``Good.atoms
  | ``Check.DefKind.abstract => ``Good.abstractKind
  | ``Check.freshBody => ``Good.fresh
  | ``Check.coerce => ``Good.coerce
  | ``Check.coerceTy => ``Good.coerceTy
  | ``Check.tupleTys? => ``Good.asTuple
  | ``Check.siblingTy => ``Good.siblingTy
  | ``Check.erase => ``Good.erase
  | ``Check.bvType? => ``Good.bv
  | ``Check.bvLiteral? => ``Good.bvLiteral
  | ``Check.decimalType? => ``Good.dec
  | ``Check.probeTy => ``Good.probe
  | ``Check.operandTy => ``Good.operand
  | ``Check.arithmeticTy => ``Good.arith
  | ``Check.joinSiblings => ``Good.siblings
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
  | ``Std.HashMap.get! => ``Good.readBang
  | ``Check.TypeName.def_ => ``Good.name
  | ``Check.TypeName.alias => ``Good.alias
  | ``Check.Callable.formula => ``Good.formula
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
  | ``Std.HashMap.insertIfNew => ``Good.insertIfNew
  | ``Check.V.ty => ``Good.val
  | ``Check.Field.ty => ``Good.field
  | ``Check.Ctor.fields => ``Good.fields
  | ``Check.TypeDef.kind => ``Good.kind
  | ``Check.Body.scopes => ``Good.scopes
  | ``Check.Body.owner => ``Good.owner
  | ``Check.Body.selfTy => ``Good.selfTy
  | ``Check.Pending.owner => ``Good.jobOwner
  | ``Check.Pending.subst => ``Good.jobSubst
  | ``Check.ActionCall.params => ``Good.params
  | ``Check.ActionCall.state => ``Good.result
  | ``Check.Ty.option => ``Good.makeOption
  | ``Check.Ty.set => ``Good.makeSet
  | ``Check.Ty.seq => ``Good.makeSeq
  | ``Check.Ty.tuple => ``Good.makeTuple
  | ``Check.Ty.map => ``Good.makeMap
  | ``Check.Field.mk => ``Good.makeField
  | ``Check.Body.mk => ``Good.makeBody
  | ``Check.V.mk => ``Good.makeV
  | ``Check.Ctor.mk => ``Good.makeCtor
  | ``Check.DefKind.struct => ``Good.makeRecords
  | ``Check.DefKind.variant => ``Good.makeVariants
  | ``Check.Callable.action => ``Good.makeAction
  | ``Check.Callable.fn => ``Good.makeFn
  | ``Check.ActionCall.mk => ``Good.makeCall
  | ``Check.Pending.mk => ``Good.makeJob
  | ``ite => ``Good.branch
  | _ => .anonymous

private def stateField : Name → Name
  | ``Check.St.types => ``Indexed.types
  | ``Check.St.tyAt => ``Indexed.tyAt
  | ``Check.St.monoTy => ``Indexed.monoTy
  | ``Check.St.patTy => ``Indexed.patTy
  | ``Check.St.monoPat => ``Indexed.monoPat
  | ``Check.St.names => ``Indexed.names
  | ``Check.St.ctors => ``Indexed.ctors
  | ``Check.St.atoms => ``Indexed.atoms
  | ``Check.St.aliasTys => ``Indexed.aliases
  | ``Check.St.constTys => ``Indexed.consts
  | ``Check.St.callables => ``Indexed.callables
  | ``Check.St.derived => ``Indexed.derived
  | ``Check.St.body => ``Indexed.body
  | ``Check.St.selfTy? => ``Indexed.self
  | ``Check.St.tySubst => ``Indexed.subst
  | ``Check.St.monoTypes => ``Indexed.monoTypes
  | ``Check.St.monoOrigin => ``Indexed.origin
  | ``Check.St.pending => ``Indexed.pending
  | _ => .anonymous

private partial def less (u v : Lean.Expr) : MetaM Lean.Expr := do
  if u == v || (← isDefEq u v) then return ← mkAppM ``Extent.refl #[u]
  for l in (← getLCtx).decls.toList.reverse do
    if let some l := l then
      let t := (← instantiateMVars l.type).consumeMData
      if (t.isAppOf ``LE.le) && t.appArg! == v &&
          t.appFn!.appArg! != v then
        let p ← less u t.appFn!.appArg!
        return ← mkAppM ``Extent.trans #[p,l.toExpr]
  if ← isDefEq u v then return ← mkAppM ``Extent.refl #[u]
  throwError "not an earlier bound {u} ≤ {v}"

private partial def component (want p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let t := (← inferType p).consumeMData
  if t.isAppOf ``And then
    if let some h ← component want (← mkAppM ``And.left #[p]) then return some h
    return ← component want (← mkAppM ``And.right #[p])
  if !t.isAppOf ``Good then return none
  let a := t.appArg!.consumeMData
  if a == want then return some p
  let rule := splitValue (a.getAppFn.constName?.getD .anonymous)
  if rule.isAnonymous then return none
  component want (← mkAppM rule #[p])

private partial def free (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isForall then return ← free (← g.intro1).2
  let inst := t.getAppArgs[1]!.getAppFn.constName?.getD .anonymous
  if inst == ``trivialBound then return ← g.assign (mkConst ``True.intro)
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
        return some (← mkAppM field #[d.toExpr])
    if !t.isAppOf ``Good then continue
    if let some p ← component v d.toExpr then return some p
  return none

private def extend (n p : Lean.Expr) : MetaM Lean.Expr := do
  let t ← inferType p
  let m := t.appFn!.appArg!
  if m == n then return p
  let h ← less m n
  mkAppM (if t.isAppOf ``Ids then ``idsLater else ``Bound.more) #[h,p]

private def project (e : Lean.Expr) : MetaM Lean.Expr := do
  if let some info ← getProjectionFnInfo? (e.getAppFn.constName?.getD .anonymous) then
    if let some x := e.getAppArgs[info.numParams]? then
      let x ← reduce x
      if x.isAppOf info.ctorName then return ← reduce x.getAppArgs[info.numParams+info.i]!
  return e

/-- Pattern writes only affect the conflict flags. Flattened binary chains
use the same conflict check before updating the corresponding type map. -/
private theorem afterPattern (s z : Check.St) (site : Check.TypeSite) (owner : Option String)
    (sp : Span) (ty : Check.Ty) (flag : z.typeClash = s.afterType site owner sp ty)
    (ordinary : z.tyAt = s.tyAt) (mono : z.monoTy = s.monoTy) (same : z.monoClash = s.monoClash) :
    PreservesTypes (cells s) (cells z) := .flags ordinary mono same flag

private theorem afterChain (s z : Check.St) (site : Check.TypeSite) (owner : Option String)
    (sp : Span) (ty : Check.Ty) (flag : z.typeClash = s.afterType site owner sp ty)
    (ordinary : z.tyAt = s.tyAt)
    (mono : z.monoTy = s.monoTy.insertIfNew (owner.getD "",s.cur,sp.lo,sp.hi) ty)
    (same : z.monoClash = s.monoClash) : PreservesTypes (cells s) (cells z) :=
  .chain ordinary mono same flag

private theorem afterPlain (s z : Check.St) (_ : Check.TypeSite) (_ : Option String)
    (sp : Span) (ty : Check.Ty) (flag : z.typeClash = s.afterType .expression none sp ty)
    (ordinary : z.tyAt = s.tyAt.insert (s.cur,sp.lo,sp.hi) ty)
    (mono : z.monoTy = s.monoTy) (same : z.monoClash = s.monoClash) :
    PreservesTypes (cells s) (cells z) := .plain (.inl rfl) ordinary mono same flag

private def preserveTypes (g : MVarId) (s z : Lean.Expr) : TacticM Unit := do
  if (← observing? (do
    let [] ← g.applyConst ``PreservesTypes.refl | throwError "changed slots"
    pure ())).isSome then return
  if (← observing? g.assumption).isSome then return
  let flag ← project (mkApp (mkConst ``Check.St.typeClash) (← reduce z))
  if flag.isAppOf ``Check.St.afterType then
    let args := #[s,z] ++ flag.getAppArgs.extract 1 5
    for name in [``afterPattern,``afterPlain,``afterChain] do
      if (← observing? (do
        for h in ← g.apply (← mkAppM name args) do h.refl)).isSome then return
  throwError "unclassified type agreement {g}"

private def preserveSlots (slots : MVarId) (rule : Name) : TacticM Unit := do
  for h in ← slots.applyConst rule do
    let ok ← [``keepSame,``KeepsSlots.insert,``KeepsSlots.insertIfNew].anyM fun name =>
      return (← observing? (do
        let [] ← h.applyConst name | throwError "incomplete slot preservation"
        pure ())).isSome
    unless ok do throwError "unclassified recording table write {h}"

private def preserveTrail (g : MVarId) : TacticM Unit := do
  let t ← instantiateMVars (← g.getType)
  if (← observing? g.assumption).isSome then return
  let [slots,types,names] ← g.applyConst ``TypeTrail.mk | throwError "expected a type trail"
  preserveTypes types t.appFn!.appArg! t.appArg!
  if (← observing? names.assumption).isNone then
    for h in ← names.applyConst ``Pass.ResFrame.same do h.refl
  preserveSlots slots ``KeepsSlots.ofTables

private def advance (g : MVarId) (t : Lean.Expr) : TacticM Unit := do
  if let some proof ← observing? (less t.appFn!.appArg! t.appArg!) then
    g.assign proof
    return
  for h in ← g.applyConst ``Extent.write do
    if (← h.getType).isAppOf ``Eq then h.refl else preserveTrail h

private partial def proveIndex (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then return ← proveIndex (← g.intro1).2
  if t.isAppOf ``Eq then return ← g.refl
  if t.isAppOf ``And then
    for m in ← g.applyConst ``And.intro do proveIndex m
    return
  if t.isAppOf ``LE.le then return ← advance g t
  if t.isAppOf ``Owned then
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if d.type.isAppOf ``State then
        let h ← mkAppM ``Indexed.owned #[d.toExpr]
        if ← isDefEq t (← inferType h) then return ← g.assign h
    for rule in [``Owned.marked,``Owned.quiet] do
      if (← observing? (do
        for h in ← g.applyConst rule do h.refl)).isSome then return
    throwError "missing specialization owner {g}"
  if t.isAppOf ``GetterIndex then
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if !d.type.isAppOf ``State then continue
      let old ← mkAppM ``Indexed.getters #[d.toExpr]
      if ← isDefEq t (← inferType old) then return ← g.assign old
      if (← observing? (do
        let rule ← mkAppOptM ``GetterIndex.keep #[some d.type.appArg!,some t.appArg!,some old]
        for h in ← g.apply rule do
          if (← h.getType).isAppOf ``CallTrail then h.assumption else h.refl)).isSome then return
    throwError "missing derived field signature {g}"
  if t.isAppOf ``Entries then
    let values ← project (mkApp (mkConst ``Check.St.boundExprs) (← reduce t.appArg!))
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if d.type.isAppOf ``State && values.isAppOf ``Check.St.boundExprs &&
          d.type.appArg! == values.appArg! then
        let old ← mkAppM ``Indexed.entries #[d.toExpr]
        if ← isDefEq (← inferType old) t then return ← g.assign old
        let rule ← mkAppOptM ``Entries.keep #[some d.type.appArg!,some t.appArg!,some old]
        for h in ← g.apply rule do
          if (← h.getType).isAppOf ``Eq then
            h.refl
            continue
          if (← h.getType).isAppOf ``PopulatedRows then
            if (← observing? (do
              let [] ← h.applyConst ``PopulatedRows.refl | throwError "changed nominal rows"
              pure ())).isNone then
              h.assumption
            continue
          if (← h.getType).isAppOf ``Pass.Published then
            if (← observing? (do
              let [] ← h.applyConst ``Pass.Published.refl | throwError "changed constructor table"
              pure ())).isNone then
              let [] ← h.applyConst ``Pass.Published.insert | throwError "unclassified constructor write"
            continue
          if (← h.getType).isAppOf ``KeepsConstants then
            if (← observing? (do
              let [] ← h.applyConst ``KeepsConstants.refl | throwError "changed constants"
              pure ())).isNone then
              let [] ← h.applyConst ``KeepsConstants.insert | throwError "unclassified constant write"
            continue
          if (← h.getType).isAppOf ``CallTrail then
            if (← observing? (do
              for eq in ← h.applyConst ``CallTrail.same do eq.refl)).isNone then
              h.assumption
            continue
          if (← h.getType).isAppOf ``PatternSlots then
            preserveSlots h ``And.intro
            continue
          preserveTrail h
        return
    throwError "missing sources for range table {values}"
  if t.isAppOf ``Homes then
    let rows ← project (← reduce t.appFn!.appArg!)
    if rows.isAppOf ``Array.modify then return ← proveIndex (← g.applyConst ``Homes.modify).head!
    let units ← project (← reduce t.appArg!)
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      if d.type.isAppOf ``State && units.isAppOf ``Check.St.typeUnits &&
          d.type.appArg! == units.appArg! then
        return ← g.assign (← mkAppM ``Indexed.homes #[d.toExpr])
    throwError "missing declaration units for {rows}"
  if t.isAppOf ``Membership.mem then return ← g.assumption
  unless t.isAppOf ``Good || t.isAppOf ``State || t.isAppOf ``Ids || t.isAppOf ``Safe do
    return ← g.assumption
  let n := t.appFn!.appArg!
  let e ← project (← reduce t.appArg!)
  -- A continuation that writes a previously read state must run at
  -- that size. Inline it at its uses. Otherwise prove the continuation
  -- once at any later size.
  if t.isAppOf ``Safe && e.isLet then
    if e.letValue!.find? (·.isConstOf ``MonadStateOf.set) |>.isSome then
      return ← proveIndex (← g.change (mkApp t.appFn! (e.letBody!.instantiate1 e.letValue!)))
    let jpType : Lean.Expr → TacticM Lean.Expr := fun (fn : Lean.Expr) =>
      withLocalDeclD `atExtent (mkConst ``Extent) fun m => do
        let ty ← forallTelescope e.letType! fun args _ => do
          let mut post ← mkAppM ``Safe #[m,mkAppN fn args]
          for x in args.reverse do post ← mkArrow (← mkAppM ``Good #[m,x]) post
          mkForallFVars args post
        mkForallFVars #[m] (← mkArrow (← mkAppM ``LE.le #[n,m]) ty)
    let ty ← jpType e.letValue!
    let p ← mkFreshExprMVar ty
    proveIndex p.mvarId!
    let proof ← mkAuxTheorem ty (← instantiateMVars p)
    return ← withLocalDeclD e.letName! e.letType! fun jp => do
      withLocalDeclD `cont (← jpType jp) fun rule => do
        let q ← mkFreshExprMVar (mkApp t.appFn! (e.letBody!.instantiate1 jp))
        proveIndex q.mvarId!
        let f ← mkLambdaFVars #[jp,rule] (← instantiateMVars q)
        g.assign (mkApp2 f e.letValue! proof)
  let head := e.getAppFn.constName?.getD .anonymous
  let g ← if e == t.appArg! then pure g else g.change (mkApp t.appFn! e)
  if t.isAppOf ``State then
    if e.isAppOf ``Check.St.mk then
      for m in ← g.applyConst ``Indexed.mk do proveIndex m
      return
    return ← proveIndex (← g.applyConst ``sameState).head!
  if t.isAppOf ``Good || t.isAppOf ``Ids then
    if t.isAppOf ``Good && (← observing? (free g)).isSome then return
    if let some h ← source e then
      g.assign (← extend n h)
      return
    if (← matchMatcherApp? e).isSome then
      for m in ← Split.splitMatch g e do proveIndex m
      return
    let mut rule := valueRule head
    if let .proj ``Prod i _ := e then
      rule := if i == 0 then ``Good.first else ``Good.second
    if head == ``GetElem?.getElem? || head == ``GetElem?.getElem! then
      let arr := e.getAppArgs[0]!.isAppOf ``Array
      rule := if head == ``GetElem?.getElem? then (if arr then ``Good.arrayIndex else ``Good.index)
        else (if arr then ``Good.arrayBang else ``Good.bang)
    if t.isAppOf ``Ids && head == ``Std.HashMap.insert then rule := ``appendId
    if !rule.isAnonymous then
      for m in ← g.applyConst rule do proveIndex m
      return
    if head == ``default then
      let v ← whnf e
      if v != e then return ← proveIndex (← g.change (mkApp t.appFn! v))
    if !head.isAnonymous && head.getPrefix == ``Check.Ty && head != ``Check.Ty.def_ && head != ``Check.Ty.range then
      for m in ← g.applyConst ``Good.scalar do m.assign (mkConst ``True.intro)
      return
    for d in (← getLCtx).decls.toList.reverse do
      let some d := d | continue
      let eq := d.type.consumeMData
      if !eq.isAppOf ``Eq then continue
      let left := eq.appFn!.appArg!
      if left == e then continue
      let v ← mkFreshExprMVar (← mkAppM ``Good #[n,left])
      let h ← mkAppM ``Good.rewrite #[d.toExpr,v]
      if let some p ← component e h then
        proveIndex v.mvarId!
        g.assign p
        return
    if head == ``Check.Ty.def_ then
      for d in (← getLCtx) do
        let ty ← instantiateMVars d.type
        if ty.isForall && ty.getForallBody.isAppOf ``Good then
          if ty.getForallBody.appArg! == e then
            for h in (← getLCtx) do
              if !h.type.isAppOf ``Eq then continue
              if let some p ← observing? (mkAppM' d.toExpr #[h.toExpr]) then
                g.assign (← extend n p)
                return
        if !ty.isAppOf ``State then continue
        for h in (← getLCtx) do
          let ht ← instantiateMVars h.type
          if !ht.isAppOf ``Eq || !ht.appFn!.appArg!.isAppOf ``Std.HashMap.get? then continue
          let table := ht.appFn!.appArg!.appFn!.appArg!
          if table.isAppOf ``Check.St.ctors then
            if let some p ← observing? (mkAppM ``Good.ctorHit #[d.toExpr,h.toExpr]) then
              if (← inferType p).appArg! == e then
                g.assign (← extend n p)
                return
          if table.isAppOf ``Check.St.atoms then
            for s in (← getLCtx) do
              let st ← instantiateMVars s.type
              if !st.isAppOf ``Eq || !st.appArg!.isAppOf ``Option.some then continue
              if let some p ← observing? (mkAppM ``Good.atomHit #[d.toExpr,h.toExpr,s.toExpr]) then
                if (← inferType p).appArg! == e then
                  g.assign (← extend n p)
                  return
    throwError "missing value {e} ({head})\n{g}"
  let rule ← match head with
    | ``Bind.bind => do
      let first := e.appFn!.appArg!
      let ty ← inferType first
      pure <| if first.isAppOf ``MonadState.get then ``read
        else if first.isAppOf ``Check.pushType then ``push
        else if first.isAppOf ``Check.defOf then ``seqRow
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
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``loop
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
            for m in gs do proveIndex m
            return
      throwError "no rule for {head} in {e}\n{g}"
  for m in sub do proveIndex m

elab "checker_index" : tactic => do
  proveIndex (← getMainGoal)
  replaceMainGoal []

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
