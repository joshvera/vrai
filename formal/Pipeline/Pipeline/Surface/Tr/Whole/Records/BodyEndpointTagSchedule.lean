import Pipeline.Surface.Tr.Whole.Records.BodyEndpointTagVisits

/-! F0019, #440. Preserve recorded tags across declaration fills, header
registration, ordinary bodies, model lowering and both queue drains. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstructorHistory
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory
open BodyExpr.Lexical (Keeps seq ret)

variable {r s t st : St} {g : Graph} {m : String}
local notation "Tracks" => Keeps (Frame r)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem Safe.pushType a : Tracks (Check.pushType a) := by unfold Check.pushType; tag_effect

theorem Safe.stepBranch a b : Tracks (Check.stepBranch a b) := by
  exact (step checkDepth).stepBranchAt a b

theorem Safe.names a b : Tracks (Check.names a b) := by
  exact (step checkDepth).namesAt a b

theorem Safe.binders a b : Tracks (Check.binders a b) := by
  exact (step checkDepth).bindersAt a b

theorem Safe.ty a : Tracks (Check.ty a) := by
  exact (step checkDepth).tyAt a

theorem Safe.namedType a : Tracks (Check.namedType a) := by
  exact (step checkDepth).namedTypeAt a

theorem Safe.constTy a b : Tracks (Check.constTy a b) := by
  exact (step checkDepth).constTyAt a b

theorem Safe.expr a b : Tracks (Check.expr a b) := by
  exact (step checkDepth).exprAt a b

theorem Safe.block a b : Tracks (Check.block a b) := by
  exact (step checkDepth).blockAt a b

theorem Safe.stepBlock a b : Tracks (Check.stepBlock a b) := by
  exact (step checkDepth).stepBlockAt a b

theorem Safe.instGeneric a b c : Tracks (Check.instGeneric a b c) := by
  exact (step checkDepth).instGenericAt a b c

theorem Safe.ensureMono a : Tracks (Check.ensureMono a) := by
  exact (step checkDepth).ensureMonoAt a

theorem Safe.collect {f : M Unit} (h : Tracks f) : Tracks (Check.collect f) := by unfold Check.collect; tag_effect

theorem Safe.builtinHead a : Tracks (Check.builtinHead a) := by unfold Check.builtinHead; tag_effect

theorem Safe.monoImpl a : Tracks (Check.monoImpl a) := by unfold Check.monoImpl; tag_effect

theorem Safe.fnItems : Tracks (Check.fnItems) := by unfold Check.fnItems; tag_effect

theorem Safe.callableKey a b c : Tracks (Check.callableKey a b c) := by unfold Check.callableKey; tag_effect

theorem Safe.resultParts a : Tracks (Check.resultParts a) := by unfold Check.resultParts; tag_effect

theorem Safe.resultStmt a b : Tracks (Check.resultStmt a b) := by
  have prev := step checkDepth
  unfold Check.resultStmt; tag_effect

theorem Safe.resultBlock a b : Tracks (Check.resultBlock a b) := by unfold Check.resultBlock; tag_effect

theorem Safe.fnBlock a b : Tracks (Check.fnBlock a b) := by unfold Check.fnBlock; tag_effect

theorem Safe.defineCallable a b c : Tracks (Check.defineCallable a b c) := by unfold Check.defineCallable; tag_effect

theorem Safe.defineMono a : Tracks (Check.defineMono a) := by unfold Check.defineMono; tag_effect

/- Temporal checks and model lowering. -/
theorem Safe.stateFormulaAt a b c : Tracks (Check.stateFormulaAt a b c) := by
  induction a generalizing b c <;> rw [Check.stateFormulaAt.eq_def] <;> dsimp only <;> tag_effect

theorem Safe.stateFormula a b : Tracks (Check.stateFormula a b) := by unfold Check.stateFormula; tag_effect

theorem Safe.historyPredicateAt a b c : Tracks (Check.historyPredicateAt a b c) := by
  induction a generalizing b c <;> rw [Check.historyPredicateAt.eq_def] <;> dsimp only <;> tag_effect

theorem Safe.historyPredicate a b : Tracks (Check.historyPredicate a b) := by unfold Check.historyPredicate; tag_effect

theorem Safe.branchingOp a b c : Tracks (Check.branchingOp a b c) := by unfold Check.branchingOp; tag_effect

theorem Safe.captures a : Tracks (Check.captures a) := by unfold Check.captures; tag_effect

theorem Safe.liftFn a b c d e : Tracks (Check.liftFn a b c d e) := by unfold Check.liftFn; tag_effect

theorem Safe.liftAction a b c : Tracks (Check.liftAction a b c) := by unfold Check.liftAction; tag_effect

private theorem formulas (n : Nat) :
    (∀ a b c, Tracks (Check.fairnessInAt n a b c)) ∧
    (∀ a b c d e, Tracks (Check.temporalAt n a b c d e)) ∧
    (∀ a b c, Tracks (Check.fairAt n a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩ <;> intros <;> tag_step
  | succ n ih =>
    obtain ⟨fairness,temporal,fair⟩ := ih
    refine ⟨?_,?_,?_⟩ <;> intros <;> tag_step

theorem Safe.fairnessIn a b c : Tracks (Check.fairnessIn a b c) := by
  exact (formulas checkDepth).1 a b c

theorem Safe.temporal a b c d e : Tracks (Check.temporal a b c d e) := by
  exact (formulas checkDepth).2.1 a b c d e

theorem Safe.fair a b c : Tracks (Check.fair a b c) := by
  exact (formulas checkDepth).2.2 a b c

theorem Safe.callable a b : Tracks (Check.callable a b) := by unfold Check.callable; tag_effect

theorem Safe.findSpec a : Tracks (Check.findSpec a) := by unfold Check.findSpec; tag_effect

theorem Safe.specSettings a b : Tracks (Check.specSettings a b) := by unfold Check.specSettings; tag_effect

theorem Safe.behavior a b c : Tracks (Check.behavior a b c) := by unfold Check.behavior; tag_effect

theorem Safe.reached a : Tracks (Check.reached a) := by unfold Check.reached; tag_effect

theorem Safe.actionsOf a b c d e : Tracks (Check.actionsOf a b c d e) := by unfold Check.actionsOf; tag_effect

theorem Safe.expectSetting a b c : Tracks (Check.expectSetting a b c) := by unfold Check.expectSetting; tag_effect

theorem Safe.refinement a b : Tracks (Check.refinement a b) := by unfold Check.refinement; tag_effect

theorem Safe.noStates a b : Tracks (Check.noStates a b) := by unfold Check.noStates; tag_effect

theorem Safe.lowerModel a : Tracks (Check.lowerModel a) := by unfold Check.lowerModel; tag_effect

theorem Safe.job (j : Job) : Tracks j.check := by
  cases j with
  | ordinary u h => obtain ⟨o,i,f⟩ := h; unfold Job.check; tag_effect
  | instanceOf mb => unfold Job.check; tag_effect

theorem Safe.visit (j : Job) : Tracks (visit j) := by
  unfold BodyHistory.visit
  apply BodyExpr.Lexical.read
  intro _ _
  apply seq (Safe.job j)
  intro _
  tag_effect

theorem Safe.headers u hs : Tracks (headers u hs) := by unfold BodyHistory.headers; tag_effect

theorem Safe.ordinary us : Tracks (ordinary us) := by
  induction us <;> rw [BodyHistory.ordinary] <;> tag_effect

theorem Safe.queue (n : Nat) : Tracks (queue n) := by
  induction n <;> rw [BodyHistory.queue] <;> tag_effect

theorem Safe.modelHasInductive : Tracks (Check.modelHasInductive) := by unfold Check.modelHasInductive; tag_effect

theorem Safe.declareTypeName a b : Tracks (Check.declareTypeName a b) := by unfold Check.declareTypeName; tag_effect

theorem Safe.givenType a : Tracks (Check.givenType a) := by unfold Check.givenType; tag_effect

theorem Safe.givenConst a : Tracks (Check.givenConst a) := by unfold Check.givenConst; tag_effect

theorem Safe.declareGeneric a b : Tracks (Check.declareGeneric a b) := by unfold Check.declareGeneric; tag_effect

theorem Safe.declareTypes : Tracks (Check.declareTypes) := by unfold Check.declareTypes; tag_effect

theorem Safe.checkGivens : Tracks (Check.checkGivens) := by unfold Check.checkGivens; tag_effect

theorem Safe.declareSpecs : Tracks (Check.declareSpecs) := by unfold Check.declareSpecs; tag_effect

theorem Safe.fields a : Tracks (Check.fields a) := by unfold Check.fields; tag_effect

theorem Safe.declareConsts a : Tracks (Check.declareConsts a) := by unfold Check.declareConsts; tag_effect

theorem Safe.defineConsts : Tracks (Check.defineConsts) := by unfold Check.defineConsts; tag_effect

theorem Safe.declareDerived : Tracks (Check.declareDerived) := by unfold Check.declareDerived; tag_effect

theorem Safe.declareCallables : Tracks Check.declareCallables := by
  unfold Check.declareCallables
  tag_effect

private theorem fill {id key kind} (ok : Frame r s)
    (blank : Pass.OrderedTypes s.units → Pass.Reserved s.types id key)
    (write : (Check.setKind id kind).run s = .ok ((),t))
    (ordered : Pass.OrderedTypes t.units) : Frame r t := by
  cases write
  exact ok.fill (kind := kind) (blank ordered)

/-- Between declarations the global table may already contain rows
whose payload declarations are still being checked. Only the ordered
declaration pass fills reservations. -/
theorem definitions (steps : Pass.Fills s t) :
    t.units = s.units ∧ (Frame r s → Pass.OrderedTypes t.units → Frame r t) := by
  induction steps with
  | refl | unit => exact ⟨rfl,fun h _ => h⟩
  | trans _ _ left right =>
    exact ⟨right.1.trans left.1,fun h ordered =>
      right.2 (left.2 h (right.1 ▸ ordered)) ordered⟩
  | fields read blank write =>
    refine ⟨?_,fun pre order => fill (Safe.fields _ pre read) blank write order⟩
    cases write
    exact ((Pass.Safe.fields _).tables read).units
  | @ctors s t z id key ds x cs owner read blank _ write =>
    have tags : Tracks (forIn (ds.zip (List.range ds.length)) [] (Pass.extendVariant x id)) := by
      unfold Pass.extendVariant
      tag_effect
    refine ⟨?_,fun pre order => fill (tags pre read) blank write order⟩
    cases write
    have uses : Pass.From false s (forIn (ds.zip (List.range ds.length)) [] (Pass.extendVariant x id)) := by
      unfold Pass.extendVariant
      checker_effect
    exact congrArg BodyLimits.Cache.Source.units (uses (.refl _) read).input
  | @mark s t id xs run =>
    have tags : Tracks (Pass.markPlain id xs) := by unfold Pass.markPlain; tag_effect
    have uses : Pass.Safe (Pass.markPlain id xs) := by unfold Pass.markPlain; checker_effect
    exact ⟨(uses.tables run).units,fun h _ => tags h run⟩
  | alias read =>
    exact ⟨((Pass.Safe.namedType _).tables read).units,fun h _ => Safe.namedType _ h read⟩


variable {rs : BodyLimits.RequestRoots st}

/-- Unlike signatures, constructor indices need no exclusion for
formula writes. A formula can overwrite a slot but cannot invent a
constructor. -/
theorem recorded (hist : History g m st) (selected : BodyLimits.roots st = .ok rs) : Valid st := by
  obtain ⟨p⟩ := phases hist
  have h := p.setup
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at h
  unfold declarations at h
  obtain ⟨⟨⟩,a,types,h⟩ := bindRun h
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,c,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,derived,h⟩ := bindRun h
  obtain ⟨⟨⟩,_,specs,finish⟩ := bindRun h
  have owners : Pass.Owners (BodyEntry.recordingStart st) :=
    ⟨rfl,by intro name i hit; simp [BodyEntry.recordingStart] at hit⟩
  have fills := (Pass.definitionFills defs (Pass.beforeDefinition owners types consts givens)).2
  have after := (Pass.declare calls).tables.trans ((Pass.Safe.declareDerived.tables derived).trans
    ((Pass.Safe.declareSpecs.tables specs).trans ((Pass.Safe.defineConsts.tables finish).trans
    (Pass.intervals p).total.toTables)))
  have ordered : Pass.OrderedTypes d.units := by
    rw [← after.units]
    exact Pass.ownerKeysUnique (BodyLimits.roots_distinctDeclarations selected)
  have start : Valid (BodyEntry.recordingStart st) := by simp [Valid,BodyEntry.recordingStart]
  have one := Safe.declareTypes (.refl start) types
  have two := Safe.checkGivens (Safe.declareConsts _ one consts) givens
  have three := Safe.declareCallables ((definitions fills).2 two ordered) calls
  have ready := Safe.defineConsts (Safe.declareSpecs (Safe.declareDerived three derived) specs) finish
  have early := Safe.queue _ (Safe.ordinary _ ready p.calls) p.first
  have lowered := Safe.inUnit (Safe.lowerModel _) early p.model
  have last := Safe.queue _ lowered p.second
  rw [← p.finished] at last
  rw [hist.output]
  exact last.1

variable {c : BodyLimits.ScanCx} {chosen : BodyLimits.RequestRoots c.st} {ty : Check.Ty} {idx : Nat}

theorem Known.row
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok chosen)
    (known : Known c.st ty idx) :
    ∃ k, (BodyLimits.ctors c ty)[idx]? = some k := by
  rcases known with ⟨cs,k,decl,slot⟩ | ⟨id,key,rfl,pub⟩
  · cases ty <;> try contradiction
    case option =>
      simp only [BodyStmt.Guard.variants] at decl
      cases decl
      exact ⟨k,slot⟩
    obtain ⟨_,hit⟩ := localRow decl
    exact ⟨k,by rw [BodyLimits.ctors,hit]; exact slot⟩
  exact publishedConstructor hc selected pub


/-- Both the first specialized write and the last ordinary write have
a row. This also covers an ordinary fallback inside a specialization. -/
theorem resolvedRow {pos}
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok chosen)
    (read : BodyLimits.resolved c pos = some (.ctor ty idx)) :
    ∃ k, (BodyLimits.ctors c ty)[idx]? = some k := by
  obtain ⟨hist⟩ := checkedHistory hc
  have ok := recorded hist selected
  apply Known.row hc selected
  change (c.st.monoRes.get? (c.key,c.unit,pos.lo,pos.hi)).orElse _ = _ at read
  cases hit : c.st.monoRes.get? (c.key,c.unit,pos.lo,pos.hi) with
  | none =>
    rw [hit] at read
    exact ok.1 (c.unit,pos.lo,pos.hi) _ _ read
  | some r =>
    rw [hit] at read
    have eq : some r = some (.ctor ty idx) := read
    exact ok.2 _ _ _ (hit.trans eq)

theorem missingImpossible {kind pos}
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok chosen)
    (missing : MissingConstructor c kind pos) : False := by
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨_,ty,idx,read,miss⟩ := missing
  obtain ⟨_,row⟩ := Known.row hc selected ((recorded hist selected).1 _ _ _ read)
  exact nomatch miss.symm.trans row

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.ConstructorHistory

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx roots RequestRoots)
variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}

/-- A constructor lookup by recorded index cannot explain a missing
record at any call site, even if a different visit wrote the index. -/
theorem Requirements.CallGap.missingSignature {pos loc}
    (gap : CallGap c pos loc) (hc : Check.checkModel g m true = .ok c.st)
    (selected : roots c.st = .ok rs) :
    ∃ name, BodyLimits.resolved c pos = some (.fn name) ∧
      BodyHistory.signature (c.st.callables.get? name) = none ∧ loc = pos := by
  rcases gap.unresolved hc selected with fn | ⟨_,_,read,absent⟩
  · exact fn
  obtain ⟨_,row⟩ := ConstructorHistory.resolvedRow (c := c) hc selected read
  exact nomatch absent.symm.trans row

theorem ChildPath.declarationBoundary {key e u adj te lo hi inc outer kind pos i n j fuel s err}
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (source : DeclarationType c.st u te)
    (inside : NamedDispatch.HeaderName.Nested (.mk (.range lo hi inc) outer) te)
    (side : e = lo ∨ e = hi) (site : DispatchSite kind pos)
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk kind s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel (.value (.mk kind s)))) :
    NameBoundary g m (endpoint c key u) i j (.job (endpoint c key u) fuel (.value (.mk kind s))) := by
  rcases path.declaredDispatch hc selected stored source inside side site gap with out | ⟨miss,_⟩
  · exact out
  exact (ConstructorHistory.missingImpossible (c := endpoint c key u) hc selected miss).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
