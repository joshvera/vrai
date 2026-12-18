import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdinary

/-! F0019, #440. Publication of field lists into the checker's type
table, including specializations reached again from a cache hit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St M Field)
open BodyHistory (bindRun)

/-- A reservation has no fields. Every populated struct has a
successful field check followed by a write at this very index. -/
inductive FieldPublication (id : Nat) (fs : List Field) : Prop where
  | reserved (empty : fs = [])
  | ordinary {b m z decls}
      (checked : (Check.fields decls).run b = .ok (fs,m))
      (posted : (Check.setKind id (.struct fs)).run m = .ok ((),z))
  | specialized {b m z unit sub d decls}
      (checked : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,m))
      (posted : (Check.setKind id (.struct fs)).run m = .ok ((),z))

variable {id : Nat} {fs : List Field}

theorem FieldPublication.names (publication : FieldPublication id fs) :
    (fs.map (·.name)).Nodup := by
  cases publication with
  | reserved eq => simp [eq]
  | ordinary checked _ => exact (fieldNames checked).1
  | specialized checked _ => exact (genericFieldNames checked).1

/-- A single invariant covers both kinds of field-bearing declarations.
For variants, each constructor has its own field namespace. -/
def PublishedKind (id : Nat) : Check.DefKind → Prop
  | .struct fs => FieldPublication id fs
  | .variant cs => DistinctPayloads cs
  | _ => True

def PublishedRows (rows : Array Check.TypeDef) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃name kind⦄, rows[i]? = some ⟨name,kind⟩ → PublishedKind i kind

theorem PublishedRows.record {rows name} (all : PublishedRows rows)
    (slot : rows[id]? = some ⟨name,.struct fs⟩) : FieldPublication id fs := all slot

theorem PublishedRows.variant {rows name cs} (all : PublishedRows rows)
    (slot : rows[id]? = some ⟨name,.variant cs⟩) : DistinctPayloads cs := all slot

theorem PublishedRows.distinct {rows} (all : PublishedRows rows) : DistinctRows rows :=
  fun _ _ _ slot => (all.record slot).names

variable {b m z : St} {α β : Type} {f : M α}

/-- A reservation or builtin result extends the table without changing
any earlier declaration. -/
theorem PublishedRows.push {rows name kind} (all : PublishedRows rows)
    (initial : PublishedKind rows.size kind) :
    PublishedRows (rows.push ⟨name,kind⟩) := by
  intro i key entry slot
  rw [Array.getElem?_push] at slot
  split at slot
  · rename_i eq
    cases slot
    exact eq.symm ▸ initial
  · exact all slot

theorem PublishedRows.write {kind} (all : PublishedRows m.types)
    (run : (Check.setKind id kind).run m = .ok ((),z))
    (source : PublishedKind id kind) : PublishedRows z.types := by
  cases run
  intro i name entry slot
  simp only [Array.getElem?_modify] at slot
  split at slot
  · rename_i eq
    cases eq
    obtain ⟨_,_,hit⟩ := Option.map_eq_some_iff.mp slot
    have same : kind = entry := congrArg Check.TypeDef.kind hit
    exact same ▸ source
  · exact all slot

theorem PublishedRows.generic {unit sub d decls}
    (checked : (Check.inDeclaration unit sub (declaredAt d decls)).run b = .ok (fs,m))
    (all : PublishedRows m.types)
    (posted : (Check.setKind id (.struct fs)).run m = .ok ((),z)) :
    PublishedRows z.types :=
  all.write posted (FieldPublication.specialized checked posted)


/-- A single property of the type table, independent of the active
unit, the lexical environment and the order of cache lookups. -/
abbrev KeepsRows (f : M α) := Across (fun rows _ => PublishedRows rows) f

namespace Publication

private theorem read {k : St → M α} (more : ∀ s : St, PublishedRows s.types → KeepsRows (k s)) :
    KeepsRows (get >>= k) := by
  intro b z a pre run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  exact more b pre pre run

private theorem restore {s : St} (ok : PublishedRows s.types) :
    KeepsRows (set s : M Unit) := by
  intro b z a pre run
  cases run
  exact ok

private theorem attempt {g : Check.Diag → M α} (x : KeepsRows f) (y : ∀ d, KeepsRows (g d)) :
    KeepsRows (tryCatch f g) := by
  intro s t a pre ok
  change tryCatch (f.run s) (fun d => (g d).run s) = _ at ok
  cases eq : f.run s with
  | error d => rw [eq] at ok; exact y d pre ok
  | ok p => cases p; rw [eq] at ok; cases ok; exact x pre eq

private theorem dependent {c : Prop} [Decidable c] {f : c → M α} {g : ¬c → M α}
    (x : ∀ h, KeepsRows (f h)) (y : ∀ h, KeepsRows (g h)) :
    KeepsRows (if h : c then f h else g h) := by split <;> solve_by_elim

private theorem rangeLoop {xs : Std.Legacy.Range} {init : β} {step : Nat → β → M (ForInStep β)}
    (h : ∀ a b, KeepsRows (step a b)) : KeepsRows (forIn xs init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loopRows h

private theorem arrayLoop {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (h : ∀ a b, KeepsRows (step a b)) : KeepsRows (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact loopRows h

private theorem members {xs : List α} {step : α → M β}
    (h : ∀ a ∈ xs, KeepsRows (step a)) : KeepsRows (xs.mapM step) := by
  induction xs with
  | nil => exact pureRows
  | cons a xs ih =>
    rw [List.mapM_cons]
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp h
    exact sequenceRows ha fun _ => sequenceRows (ih hs) fun _ => pureRows

private theorem arrayMap {xs : Array α} {step : α → M β}
    (h : ∀ a, KeepsRows (step a)) : KeepsRows (xs.mapM step) := by
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp]
  exact sequenceRows (mapRows h) fun _ => pureRows

private theorem optMap {x : Option α} {step : α → M β}
    (h : ∀ a, KeepsRows (step a)) : KeepsRows (x.mapM step) := by
  cases x with
  | none => exact pureRows
  | some a => exact sequenceRows (h a) fun _ => pureRows

private theorem allM {xs : List α} {step : α → M Bool}
    (h : ∀ a, KeepsRows (step a)) : KeepsRows (xs.allM step) := by
  induction xs with
  | nil => exact pureRows
  | cons a xs ih =>
    rw [List.allM_cons]
    exact sequenceRows (h a) fun _ => branchRows ih pureRows

private theorem findM {xs : List α} {step : α → M Bool}
    (h : ∀ a, KeepsRows (step a)) : KeepsRows (xs.findM? step) := by
  induction xs with
  | nil => exact pureRows
  | cons a xs ih =>
    rw [List.findM?]
    apply sequenceRows (h a)
    intro c; cases c
    · exact ih
    · exact pureRows

private theorem inDecl {unit sub} (inside : KeepsRows f) :
    KeepsRows (Check.inDeclaration unit sub f) := by
  intro b z a pre run
  obtain ⟨_,_,u,v,checked,_,_,before,after⟩ := declarationRun run
  change PublishedRows z.types
  rw [← after]
  exact inside (b := u) (z := v) (by change PublishedRows u.types; rwa [before]) checked

private theorem postOrdinary {decls} {rest : M α}
    (inside : KeepsRows (Check.fields decls)) (tail : KeepsRows rest) :
    KeepsRows (do
      Check.setKind id (.struct (← Check.fields decls))
      rest) := by
  intro b z a pre run
  obtain ⟨fields,m,checked,next⟩ := bindRun run
  obtain ⟨⟨⟩,t,posted,last⟩ := bindRun next
  exact tail ((inside pre checked).write posted (FieldPublication.ordinary checked posted)) last

private theorem postGeneric {unit sub d decls} {rest : M α}
    (inside : KeepsRows (declaredAt d decls)) (tail : KeepsRows rest) :
    KeepsRows (do
      let fields ← Check.inDeclaration unit sub (declaredAt d decls)
      Check.setKind id (.struct fields)
      rest) := by
  intro b z a pre run
  obtain ⟨fields,m,checked,next⟩ := bindRun run
  obtain ⟨⟨⟩,t,posted,last⟩ := bindRun next
  exact tail (PublishedRows.generic checked (inDecl inside pre checked) posted) last

private theorem emptyRecord : PublishedKind id (.struct []) := FieldPublication.reserved rfl

private theorem emptyVariant : PublishedKind id (.variant []) := by
  simp [PublishedKind,DistinctPayloads]

private theorem resultVariant {ok err} :
    PublishedKind id (.variant [⟨"Ok",[⟨"0",ok⟩]⟩,⟨"Err",[⟨"0",err⟩]⟩]) := by
  simp [PublishedKind,DistinctPayloads]

private theorem atoms {names} : PublishedKind id (.atoms names) := trivial

private def BuildsPayloads (f : M (List Check.Ctor)) : Prop :=
  ∀ ⦃b z cs⦄, f.run b = .ok (cs,z) → DistinctPayloads cs

private theorem ordinaryPayloads {owner id} {xs : List (CtorDecl × Nat)} :
    BuildsPayloads (forIn xs [] (ordinaryCtor owner id)) :=
  fun _ _ _ run => ordinaryPayloadNames run

private theorem genericPayloads {unit sub d owner ds} :
    BuildsPayloads (Check.inDeclaration unit sub (specializedCtors d owner ds)) := by
  intro b z cs run
  obtain ⟨_,_,_,_,checked,_⟩ := declarationRun run
  exact specializedNames checked

private theorem postVariant {build : M (List Check.Ctor)} {rest : M α}
    (valid : BuildsPayloads build) (inside : KeepsRows build) (tail : KeepsRows rest) :
    KeepsRows (do
      let ctors ← build
      Check.setKind id (.variant ctors)
      rest) := by
  intro b z a pre run
  obtain ⟨cs,m,checked,next⟩ := bindRun run
  obtain ⟨⟨⟩,t,posted,last⟩ := bindRun next
  exact tail ((inside pre checked).write posted (valid checked)) last


private theorem discardResult (h : KeepsRows f) : KeepsRows (Functor.discard f) := by
  change KeepsRows ((fun _ => PUnit.unit) <$> f)
  rw [← bind_pure_comp]
  exact sequenceRows h fun _ => pureRows

private theorem bound {s : St} {payload name}
    (ok : PublishedRows s.types) : KeepsRows (do
      let (key,after) ← liftM <| Check.recordBound s payload name
      set after
      return key : M String) := by
  intro b z a pre run
  obtain ⟨⟨_,_⟩,_,hit,next⟩ := bindRun run
  cases next
  cases eq : Check.recordBound s payload name with
  | error _ => rw [eq] at hit; contradiction
  | ok p =>
    rw [eq] at hit
    cases hit
    unfold Check.recordBound at eq
    dsimp only at eq
    split at eq
    · contradiction
    split at eq
    · split at eq <;> first | contradiction | (cases eq; exact ok)
    · cases eq; exact ok

open Lean Meta Elab Tactic

-- Project the induction hypothesis only for the recursive call at
-- hand. No local copy of every conjunct is needed at each branch.
private def lookupCall (effect : Name) (type proof e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let mut t := type
  let mut h := proof
  while t.isAppOf ``And do
    let claim := t.appFn!.appArg!.getForallBody
    if claim.isAppOf effect && claim.appArg!.getAppFn == e.getAppFn then
      let p := mkAppN (.proj ``And 0 h) (e.getAppArgs.extract 1)
      return some p
    t := t.appArg!
    h := .proj ``And 1 h
  return none

-- Share the recursive call inventory and continuation handling.
-- Each observation supplies its own state-write and sequencing proofs.
structure CheckerWalk where
  effect : Name
  accepts : Lean.Expr → Bool
  action : MVarId → Lean.Expr → Name → TacticM (Option (List MVarId))
  finish : MVarId → TacticM Unit := fun g => g.assumption
  wrapper : MVarId → Name → TacticM Bool := fun _ _ => pure false

private def rowAction (g : MVarId) (e : Lean.Expr) (n : Name) :
    TacticM (Option (List MVarId)) := do
  if n == ``modify then
    if (e.find? (·.isConstOf ``Array.modify)).isSome then
      throwError "unpaired kind write {e}"
    let [m] ← g.applyConst ``sameRows | throwError "expected one row transition"
    let (_,m) ← m.introN 2
    if (← observing? m.assumption).isSome then return some []
    let [pre,empty] ← m.applyConst ``PublishedRows.push | throwError "unsupported type write"
    pre.assumption
    for rule in [``emptyRecord,``emptyVariant,``resultVariant,``atoms] do
      if let some [] ← observing? (empty.applyConst rule) then return some []
    throwError "unhandled type allocation {← empty.getType}"
  if n == ``Bind.bind then
    let left := e.appFn!.appArg!.getAppFn
    if (left.isConstOf ``ForIn.forIn || left.isConstOf ``Check.inDeclaration) &&
        (e.appArg!.find? (·.isConstOf ``Check.DefKind.variant)).isSome then
      let ty ← inferType e.appFn!.appArg!
      if ty.isApp && ty.appArg!.isAppOf ``List && ty.appArg!.appArg!.isConstOf ``Check.Ctor then
        let [valid,inside,tail] ← g.applyConst ``postVariant | throwError "expected variant publication"
        let rule := if left.isConstOf ``ForIn.forIn then ``ordinaryPayloads else ``genericPayloads
        let [] ← valid.applyConst rule | throwError "expected payload builder"
        return some [inside,tail]
    for (head,rule) in [(``Check.fields,``postOrdinary),(``Check.inDeclaration,``postGeneric),
                        (``liftM,``bound)] do
      if left.isConstOf head then
        -- Alias and variant bodies use inDeclaration too.
        if head == ``Check.inDeclaration &&
            !(e.appArg!.find? (·.isConstOf ``Check.DefKind.struct)).isSome then continue
        if let some ms ← observing? (g.applyConst rule) then
          return some ms
  let rule ← match n with
    | ``Bind.bind => pure <| if e.appFn!.appArg!.isAppOf ``MonadState.get then ``read else ``sequenceRows
    | ``Functor.discard => pure ``discardResult
    | ``Pure.pure => pure ``pureRows
    | ``MonadState.get => pure ``readRows
    | ``MonadStateOf.set => pure ``restore
    | ``MonadExcept.throw | ``Check.err | ``Check.bad => pure ``failRows
    | ``MonadExcept.tryCatch => pure ``attempt
    | ``ite => pure ``branchRows
    | ``dite => pure ``dependent
    | ``Check.inUnit => pure ``unitRows
    | ``Check.inDeclaration => pure ``inDecl
    | ``Check.setKind => throwError "unpaired kind write {e}"
    | ``ForIn.forIn => do
      let xs ← inferType e.appFn!.appFn!.appArg!
      pure <| if xs.isAppOf ``Array then ``arrayLoop
        else if xs.isConstOf ``Std.Legacy.Range then ``rangeLoop else ``loopRows
    | ``Array.mapM => pure ``arrayMap
    | ``List.mapM => pure ``members
    | ``Option.mapM => pure ``optMap
    | ``List.allM => pure ``allM
    | ``List.findM? => pure ``findM
    | _ => pure Name.anonymous
  if rule.isAnonymous then return none
  return some (← g.applyConst rule)

private def rowWalk : CheckerWalk where
  effect := ``KeepsRows
  accepts t := t.isAppOf ``Across || t.isAppOf ``KeepsRows
  action := rowAction

partial def CheckerWalk.prove (walk : CheckerWalk) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then return ← walk.prove (← g.intro1).2
  unless walk.accepts t do return ← walk.finish g
  let mut e := t.appArg!
  repeat
    e := e.consumeMData.headBeta
    if e.isApp then
      let f := e.getAppFn
      if f.isLet then
        e := mkAppN (f.letBody!.instantiate1 f.letValue!) e.getAppArgs
        continue
      if f.isLambda then continue
    unless e.isLet do break
    -- A do-block can jump to the same tail from many branches.
    -- Check the tail once, then use its local proof at every jump.
    if e.letName!.eraseMacroScopes == `__do_jp && e.letType!.isForall &&
        e.letType!.getForallBody.isAppOf ``M then
      let claim (cont : Lean.Expr) : MetaM Lean.Expr := forallTelescope e.letType! fun xs _ => do
        mkForallFVars xs (← mkAppM walk.effect #[mkAppN cont xs])
      let ty ← claim e.letValue!
      let p ← mkFreshExprMVar ty
      walk.prove p.mvarId!
      let proof ← mkAuxTheorem ty (← instantiateMVars p)
      return ← withLocalDeclD e.letName! e.letType! fun jp => do
        withLocalDeclD `jump (← claim jp) fun h => do
          let goal ← mkFreshExprMVar (mkApp t.appFn! (e.letBody!.instantiate1 jp))
          walk.prove goal.mvarId!
          let body ← mkLambdaFVars #[jp,h] (← instantiateMVars goal)
          g.assign (mkApp2 body e.letValue! proof)
    e := e.letBody!.instantiate1 e.letValue!
  let g ← if e == t.appArg! then pure g else g.change (mkApp t.appFn! e)
  let n := e.getAppFn.constName?.getD .anonymous

  let actions ← walk.action g e n
  let ms ← if let some goals := actions then pure goals
    else if (← matchMatcherApp? e).isSome then Split.splitMatch g e
    else do
      for d in (← getLCtx).decls.toList.reverse do
        let some d := d | continue
        if d.kind == .auxDecl then continue
        let hyp := (← instantiateMVars d.type).consumeMData
        if hyp.isAppOf ``And then
          if let some p ← lookupCall walk.effect hyp d.toExpr e then
            unless ← isDefEq (← inferType p) (← g.getType) do throwError "depth mismatch {n}"
            return ← g.assign p
        let ty := hyp.getForallBody.consumeMData
        unless walk.accepts ty do continue
        unless ty.appArg!.headBeta.getAppFn == e.getAppFn do continue
        if let some gs ← observing? (g.apply d.toExpr) then
          for m in gs do walk.prove m
          return
      let helpers := [(``Check.showTy,`showRows),(``Check.boundText.text,`textRows),
        (``Check.finite.go,`finiteRows),(``Check.uncoveredAt,`uncoveredRows),
        (``Check.needsContextAt,`contextRows),(``Check.stateFormulaAt,`stateRows),
        (``Check.historyPredicateAt,`predicateRows)]
      if let some lemmaName := helpers.lookup n then
        if let some name ← observing? (resolveGlobalConstNoOverload (mkIdent lemmaName)) then
          if (← Term.getDeclName?) != some name then
            for m in ← g.applyConst name do walk.prove m
            return
        throwError "missing induction hypothesis for {n}\n{g}"
      unless (`Surface.Check).isPrefixOf n || isPrivateName n || n == ``declaredAt do
        throwError "unhandled checker action {n}"
      let some body ← unfoldDefinition? e true | throwError "cannot unfold {e}"
      pure [← g.change (mkApp t.appFn! body)]
  for m in ms do walk.prove m

elab "publish_rows" : tactic => do
  rowWalk.prove (← getMainGoal)
  replaceMainGoal []

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem showRows (t : Check.Ty) : KeepsRows (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> publish_rows

private theorem textRows (d : Nat) (e : _root_.Surface.Expr) :
    KeepsRows (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; publish_rows; done)
          | (simp only [Check.boundText.text]; publish_rows)

private theorem finiteRows t xs n : KeepsRows (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> publish_rows

private theorem uncoveredRows (n : Nat) ts rows : KeepsRows (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> publish_rows

private theorem contextRows (n : Nat) e : KeepsRows (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> publish_rows

-- Use Lean's own mutual block inventory. A new checker entry adds
-- a conjunct and a proof obligation, without a second syntax list.
elab "checkerGroup% " effect:ident fn:ident d:term : term => do
  let prop ← resolveGlobalConstNoOverload effect
  let depth ← Term.elabTerm d (some (mkConst ``Nat))
  let info ← getConstInfo (← resolveGlobalConstNoOverload fn)
  let mut out := mkConst ``True
  for name in info.all.reverse do
    let run := mkApp (mkConst name) depth
    let claim ← forallTelescope (← inferType run) fun args _ => do
      mkForallFVars args (← mkAppM prop #[mkAppN run args])
    out := mkApp2 (mkConst ``And) claim out
  return out

partial def CheckerWalk.groupStep (walk : CheckerWalk) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOf ``True then return ← g.assign (mkConst ``True.intro)
  if t.isAppOf ``And then
    for sub in ← g.applyConst ``And.intro do walk.groupStep sub
    return
  if t.isForall then return ← walk.groupStep (← g.intro1).2
  unless t.isAppOf walk.effect do throwError "unexpected group goal {t}"
  let fn := t.appArg!.getAppFn.constName!
  if ← walk.wrapper g fn then return
  let eq ← g.rewrite t (mkConst (fn ++ `eq_def))
  let step ← g.replaceTargetEq eq.eNew eq.eqProof
  let some action ← reduceRecMatcher? eq.eNew.appArg! | throwError "unknown depth at {fn}"
  let sub ← step.change (mkApp eq.eNew.appFn! action)
  withRef (← getRef) do
    try walk.prove sub
    catch ex => throwError "{fn}: {ex.toMessageData}"

elab "publish_group" : tactic => withMainContext do
  rowWalk.groupStep (← getMainGoal)
  replaceMainGoal []

set_option maxHeartbeats 850000 in
private theorem expressions (d : Nat) : checkerGroup% KeepsRows Check.tyAt d := by
  induction d <;> publish_group

private theorem stateRows n t sp : KeepsRows (Check.stateFormulaAt n t sp) := by
  induction n generalizing t <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> publish_rows

private theorem predicateRows n t sp : KeepsRows (Check.historyPredicateAt n t sp) := by
  induction n generalizing t <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> publish_rows

private theorem formulas (d : Nat) : checkerGroup% KeepsRows Check.temporalAt d := by
  induction d
  all_goals
    have exprs := expressions checkDepth
    publish_group

private theorem run : KeepsRows (Check.run false) := by
  have exprs := expressions checkDepth
  have temporal := formulas checkDepth
  unfold Check.run
  publish_rows

end Publication

/-- The final table comes from the successful recording pass. Resolving
the graph starts with no rows, and installing effects changes none. -/
theorem checkedPublications {g model st} (history : BodyHistory.History g model st) :
    PublishedRows st.types := by
  have empty : history.source.types = #[] := by
    rw [BodyHistory.recordingStartOfStable (w := history)
      (BodyHistory.resolvedInputStability history)]
    rfl
  have initial : PublishedRows history.source.types := by
    rw [empty]
    simp [PublishedRows]
  have same := congrArg Check.St.types history.output
  change st.types = history.final.types at same
  rw [same]
  exact Publication.run initial history.run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
