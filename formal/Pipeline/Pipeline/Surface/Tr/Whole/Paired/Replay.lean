import Lean
import Pipeline.Surface.Tr.Whole.Paired.Tables

/-! Replay only the demanded reads of the recording checker. Unfold the
mutual translator by equation lemmas, then follow the discriminant to the
next blocked read. Lift each equality by congruence. The last equality
against the separately written target must hold by reduction. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Paired
open _root_.Surface TypedTLA

private def tableReads : List (Lean.Name × Lean.Name) :=
  [(``Check.St.boundExprs,``Lookup.bounds), (``Check.St.fnDefs,``Lookup.bodies),
   (``Check.St.callables,``Lookup.calls), (``Check.St.resAt,``Lookup.sites)]

private def arrayReads : List (Lean.Name × Lean.Name) :=
  [(``Check.St.types,``Lookup.tags), (``Check.St.opaqueTys,``Lookup.clear),
   (``Check.St.effects,``Lookup.fx), (``Check.St.fxOps,``Lookup.ops),
   (``Check.St.typeUnits,``Lookup.units), (``Check.St.stateTy,``Lookup.state)]

private def siteReads : List (Lean.Name × Lean.Name) :=
  [(``Cx.wantAtRec,``Lookup.want), (``Cx.tyAtRec,``Lookup.ty),
   (``Cx.patTyRec,``Lookup.pat), (``Cx.resAtRec,``Lookup.res)]

private def recursiveReads : List Lean.Name :=
  [``tr, ``trAt, ``trDest, ``trList, ``trListAt, ``trEntries, ``trPath, ``trBinary,
   ``trResultBlock, ``trBlock, ``trLetValue, ``trBlockAt, ``trBound, ``tyDom, ``tyVals,
   ``variantVals, ``typeDom, ``trFields, ``trArms, ``trArmsSeq, ``trGuarded, ``trAlternatives, ``trBinds,
   ``trSeqOf, ``binderDom, ``trUnion, ``trQuant, ``trMethod, ``trCall, ``trArgs,
   ``inlineFn, ``unpack, ``bindParams, ``trA, ``trBlockA, ``trLet, ``trOneOfMaps,
   ``trPicks, ``trAny, ``trMatchA, ``trArmsSeqA, ``inlineA, ``bindParamsA]

open Lean Meta Elab Tactic in
private partial def computeReads (h e : Lean.Expr) : MetaM Simp.Result := do
  let mut es := #[]
  let mut term := e
  for _ in [:200] do
    let v ← whnf term
    if (← isConstructorApp v) || !v.hasFVar then
      let mut p ← mkEqRefl v
      for q in es.reverse do p ← mkEqTrans q p
      return {expr := v, proof? := some p}
    let r ← readStep h term
    term := r.expr
    es := es.push (← r.getProof)
  throwError "checker replay depth exceeded"
where
 readStep (h : Lean.Expr) (e : Lean.Expr) : MetaM Simp.Result := do
   let v ← if e.isAppOf ``GetElem?.getElem? || e.isAppOf ``Std.HashMap.get? then pure e else whnf e
   let b := v.getAppFn
   let args := v.getAppArgs
   let key := b.constName?.getD .anonymous
   if recursiveReads.contains key then
     let some eqn ← getUnfoldEqnFor? key | throwError "no eqn {key}"
     let pr := mkAppN (mkConst eqn b.constLevels!) args
     let some (_,_,rhs) := (← inferType pr).eq? | throwError "no rhs {key}"
     return {expr := rhs, proof? := some pr}
   if let some (_,name) := siteReads.find? (·.1 == key) then
     let ht ← mkEqRefl (← mkAppM ``Cx.st #[args[0]!])
     let pr ← mkAppM name (#[h] ++ args ++ #[ht])
     return {expr := (← inferType pr).eq?.get!.2.2,proof? := some pr}
   if key == ``Std.HashMap.get? then
     let obj ← whnf args[args.size - 2]!
     let some (_,n) := tableReads.find? (·.1 == obj.getAppFn.constName?.getD .anonymous)
       | throwError "unlisted checker table {obj.getAppFn.constName?}"
     let pr ← mkAppM n #[h,args.back!]
     return {expr := (← inferType pr).eq?.get!.2.2,proof? := some pr}
   for (k,n) in arrayReads do
     if k == key then
       let pr ← mkAppM n #[h]
       return {expr := (← inferType pr).eq?.get!.2.2,proof? := some pr}
   if let .proj s i p := v then
     let r ← computeReads h p
     let f := Lean.mkLambda `x .default (← inferType p) (.proj s i (.bvar 0))
     return {expr := .proj s i r.expr, proof? := some (← mkCongrArg f (← r.getProof))}
   if key == ``Bool.rec || key == ``Decidable.decide || key == ``Decidable.rec then
     let a := if key == ``Bool.rec then args[3]! else args[0]!
     let sub := if a.isAppOf ``Decidable.decide then a.getAppArgs[0]! else a
     let x := if sub.isAppOf ``Eq then sub.getAppArgs[1]! else sub
     let r ← computeReads h x
     let f := Lean.mkLambda `x .default (← inferType x) (← kabstract v x)
     return {expr := f.beta #[r.expr], proof? := some (← mkCongrArg f (← r.getProof))}
   let (start,stop) ← match ← getMatcherInfo? key with
     | some info => pure (info.numParams+1, info.numParams+1+info.numDiscrs)
     | none => pure (0,args.size)
   for i in [start:stop] do
       let a := args[i]!
       if a.hasFVar && !a.isLambda && (← whnf a).hasFVar && !(← isConstructorApp (← whnf a)) then
         let r ← computeReads h a
         let f := Lean.mkLambda `x .default (← inferType a) (mkAppN b (args.set! i (.bvar 0)))
         return {expr := f.beta #[r.expr], proof? := some (← mkCongrArg f (← r.getProof))}
   let ks := args.map fun a => a.getAppFn.constName?
   throwError "stuck at {key} args {ks}"

open Lean Meta Elab Tactic in
elab "replay_recording " src:ident : tactic => withMainContext do
 let h := (← getLocalDeclFromUserName src.getId).toExpr
 let blocked := recursiveReads ++ [``Std.HashMap.get?] ++
   (siteReads ++ arrayReads ++ tableReads).map Prod.fst
 withTransparency .all <| withCanUnfoldPred (fun _ c => pure (!blocked.contains c.name)) do
   let g ← getMainGoal
   let some (_,lhs,rhs) := (← getMainTarget).eq? | throwError "expected a translation equation"
   let r ← computeReads h lhs
   let proof ← mkEqTrans (← r.getProof) (← mkEqRefl rhs)
   unless ← isDefEq (← inferType proof) (← getMainTarget) do throwError "target mismatch"
   g.assign proof
   replaceMainGoal []

end Pipeline.Surface.Tr.Fragment.Whole.Paired
