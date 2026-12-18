import Pipeline.Surface.Tr.Whole.Records.BodyRecordReceiver
import Pipeline.Surface.Tr.Whole.Records.BodyExprDispatch
import Pipeline.Surface.Tr.Whole.Records.BodyExprShort
import Pipeline.Surface.Tr.Whole.Records.BodyExprImmediate
import Pipeline.Surface.Tr.Whole.Records.BodyExprVisitScan
import Pipeline.Surface.Tr.Whole.Records.BodyExprCachePath
import Pipeline.Surface.Tr.Whole.Records.BodyExprAtoms
import Pipeline.Surface.Tr.Whole.Records.BodyQuantValues
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals
import Pipeline.Surface.Tr.Whole.Records.BodyExprConstantArithmetic
import Pipeline.Surface.Tr.Whole.Records.BodyRecordWantRun
import Pipeline.Surface.Tr.Whole.Records.BodyRecordMatchScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScanCases

/-! F0019, #440. The effective source and destination of a
conversion must come from compatible recordings. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {st a b z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d n : Nat} {x : SExpr} {w : Option Check.Ty} {y v : V} {s : Span}
  {src dst : Check.Ty}

/-- A specialized visit never falls back to an ordinary type at
its own span. For a queued formula use the ordinary recording frame. -/
theorem SavedAddress.noCrossedType {q}
    (saved : SavedAddress q x a st) (selected : BodyLimits.roots st = .ok rs)
    (specific : st.monoTy.get? (q.key,a.cur,x.sp.lo,x.sp.hi) ≠ none) :
    st.tyAt.get? (a.cur,x.sp.lo,x.sp.hi) = none := by
  cases on : (a.inMono || a.synthetic) with
  | false => exact (specific (saved.plain on).1).elim
  | true =>
    cases inst : a.inMono with
    | false => exact saved.fallback inst on
    | true =>
      by_cases ordinary : st.tyAt.get? (a.cur,x.sp.lo,x.sp.hi) = none
      · exact ordinary
      have overlap := Registry.formulaOnly selected (saved.overlap inst ordinary)
      have frames := ordinaryFrames st fun u pos =>
        let values := Ordinary.pairValues (a := ⟨u,none,pos,none,none⟩) rfl
        RecordingFrame.Rules.ofIntrinsic Ordinary.passive values (Ordinary.intrinsic Ordinary.passive values)
      exact overlap.absent selected (.inl rfl) frames.1

theorem SavedAddress.conversion {g model q}
    (saved : SavedAddress q x a st) (history : History g model st)
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st)
    (unit : a.cur = c.unit) (key : c.key = q.key)
    (site : BodyLimits.site c x.sp = .ok ())
    (read : c.checkTy x.sp = .ok src) (want : c.wantAtRec c.unit x.sp = some dst) :
    BodyRecords.ConversionPair src dst := by
  have valid : BodyRecords.ConversionSources c.st := by
    rw [state]
    exact BodyRecords.checkedSources history
  apply (valid.pairOrCrossed site read want).resolve_right
  rintro ⟨specific,_,ordinary,_⟩
  rw [state,key,← unit] at specific
  rw [state,← unit] at ordinary
  exact ordinary (saved.noCrossedType selected specific)

/-- Read a nominal receiver before deciding whether its syntax is
self, a path, or a computed expression. The destination table cannot
supply a conversion for that nominal type. -/
theorem VisitPath.receiverPlain {f id j fuel}
    (path : ValuePath rs c (d+3) b (.mk (.field x f) s) w (n+1))
    (selected : BodyLimits.roots st = .ok rs)
    (child : (Check.exprAt d x none).run b = .ok (y,a)) (ty : y.ty = .def_ id)
    (base : c.tyAtRec c.unit x.sp = some y.ty)
    (scan : BodyLimits.Scanned j c fuel (.value x)) :
    c.wantAtRec c.unit x.sp = none := by
  cases want : c.wantAtRec c.unit x.sp with
  | none => rfl
  | some dst =>
    obtain ⟨_,_,checked⟩ := path.checkedModel
    obtain ⟨history⟩ := checkedHistory checked
    obtain ⟨_,_,_,_,_,root,lift⟩ := path.anchored.field
    obtain ⟨state,_,q,_,saved⟩ := root.committed history selected (lift (.here child))
    obtain ⟨_,unit,owner,_⟩ := exprPreserves child
    have key : c.key = q.key := Option.some.inj ((owner.trans path.owner).symm.trans saved.owner)
    have read : c.checkTy x.sp = .ok (.def_ id) := by
      rw [Cx.checkTy,base,ty]; rfl
    obtain ⟨j',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom scan).1)
    obtain ⟨sc,same,ok,_⟩ := BodyRecords.openScan scan
    have site := (BodyLimits.Failure.valueSite ok).1
    rw [same] at site
    have pair := saved.conversion history selected state (unit.trans (path.facts selected).caller)
      key site read want
    exact (BodyRecords.nominalSource pair.source).elim


variable {Φ : FnTyEnv} {Γ : TyEnv} {result : V} {out : St} {τ : Ty}

/-- Both finishing rules have a committed address, including an inner
visit that skips the outer expected-value check. -/
theorem BodyUse.committedAddress {g model}
    (here : BodyUse rs d b x w v z result out n Φ Γ c τ)
    (h : History g model st) :
    ∃ i q post, At h i q ∧ SavedAddress q x post st ∧ post.cur = c.unit ∧ c.key = q.key := by
  have path := here.path
  obtain ⟨full,⟨y,post,run⟩,_,_,_,_,root,lift⟩ := path.anchored
  have value : BodyLayout.ValueRun d b x w post := by
    cases full
    · exact ⟨_,.inr run⟩
    · exact ⟨_,.inl run⟩
  have nested : During b x
      (if full then Check.exprAt (d+2) x w else Check.exprInnerAt (d+2-1) x w) x post := by
    cases full
    · exact InnerNested.here run
    · exact Nested.here run
  obtain ⟨state,_,q,caller,saved⟩ := root.committed h here.selected (lift nested)
  obtain ⟨effect,same⟩ := value.afterBody here.finish.body
  obtain ⟨⟨_,unit⟩,owner⟩ := path.bodyRecording here.selected here.finish.body
  have key : c.key = q.key := Option.some.inj
    (((Prod.mk.inj same).1.trans owner).symm.trans saved.owner)
  exact ⟨_,_,_,caller,saved,effect.cur.trans unit,key⟩

theorem BodyUse.conversion
    (here : BodyUse rs d b x w v z result out n Φ Γ c τ)
    (read : c.checkTy x.sp = .ok src) (want : c.wantAtRec c.unit x.sp = some dst) :
    BodyRecords.ConversionPair src dst := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := checkedHistory checked
  obtain ⟨_,_,_,_,saved,unit,key⟩ := here.committedAddress h
  exact saved.conversion h here.selected here.finalState unit key here.site read want

namespace ConstantCache

/-- The checker either returns the cached type unchanged, or commits
the type computed in the constant's own declaration scope. -/
theorem lookup {key t}
    (run : (Check.constTyAt d key s).run a = .ok (t,z)) :
    z.constTys.get? key = some t ∧
      (∀ prior, a.constTys.get? key = some prior → t = prior ∧ z = a) := by
  cases d with
  | zero => rw [Check.constTyAt] at run; contradiction
  | succ d =>
    rw [Check.constTyAt.eq_def] at run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · rename_i raw hit
      cases run
      exact ⟨hit,fun _ prior => ⟨Option.some.inj (hit.symm.trans prior),rfl⟩⟩
    rename_i miss
    refine ⟨?_,fun prior hit => (miss prior hit).elim⟩
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
      obtain ⟨_,_,_,rest⟩ := bindRun run
      cases rest
      simp only [Std.HashMap.get?_insert,beq_self_eq_true,↓reduceIte]
    contradiction

/-- A successful row of the declaration type pass populates the
slot even when another declaration demanded its type first. -/
theorem populated {key}
    (run : (BodyLayout.ConstantRows.checkType a key).run a = .ok ((),z)) :
    ∃ t, z.constTys.get? key = some t := by
  unfold BodyLayout.ConstantRows.checkType at run
  obtain ⟨t,u,checked,last⟩ := bindRun run
  cases last
  obtain ⟨_,inside,rfl⟩ := Pass.inUnitEffect checked
  exact ⟨t,(lookup inside).1⟩

/-- Compare the two visits at a common later state. An earlier
assignment can itself read a constant whose value is checked later. -/
theorem agree {key t} {before : St}
    (run : (Check.constTyAt d key s).run a = .ok (t,z))
    (assigned : ∃ ty, before.constTys.get? key = some ty)
    (fromValue : ∀ ty, before.constTys.get? key = some ty → st.constTys.get? key = some ty)
    (fromUse : ∀ ty, z.constTys.get? key = some ty → st.constTys.get? key = some ty) :
    before.constTys.get! key = t := by
  obtain ⟨ty,hit⟩ := assigned
  rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,
    ← Std.HashMap.get?_eq_getElem?,hit]
  exact Option.some.inj ((fromValue ty hit).symm.trans (fromUse t (lookup run).1))

/-- All types are checked before the first value. Follow the cached
type through the remaining type rows and the preceding assignments. -/
theorem atAssignment {st declared item value}
    (visit : BodyLayout.ConstantRows.Visit st declared key item value) :
    ∃ t, visit.before.constTys.get? key = some t := by
  have mem : key ∈ visit.start.constOrder := by rw [visit.order]; simp
  obtain ⟨_,_,_,_,_,_,one,rest⟩ := visit.types.cut mem
  obtain ⟨t,hit⟩ := populated one
  have typed : Has key t visit.middle := rows rest typeRow hit
  exact ⟨t,rows visit.prefixChecks valueRow typed⟩

/-- The assignment itself and all remaining value checks keep that
same entry, including any later reads of this constant. -/
theorem afterValues {st declared item value}
    (visit : BodyLayout.ConstantRows.Visit st declared key item value)
    (hit : Has key ty visit.before) : Has key ty declared := by
  have checked : Has key ty visit.after := by
    apply Safe.expr value (some (visit.before.constTys.get! key))
      (s := BodyLayout.ConstantRows.entering visit.before item) (v := visit.result)
    · exact hit
    · exact visit.run
  exact rows visit.suffixChecks valueRow checked

/-- It suffices to transport the cached type from the end of the
constant passes to the checked path. The assignment is always typed
against that same entry. -/
theorem atUse {declared item value t}
    (visit : BodyLayout.ConstantRows.Visit st declared key item value)
    (run : (Check.constTyAt d key s).run a = .ok (t,z))
    (later : ∀ ty, Has key ty declared → Has key ty z) :
    visit.before.constTys.get! key = t :=
  agree (st := z) run (atAssignment visit)
    (fun ty hit => later ty (afterValues visit hit)) (fun _ hit => hit)

/-- An assignment can resolve a different constant before that
constant's own value check. Preserve its cached type across the
intrinsic recording and expected-type adjustment. -/
theorem throughResult {key ty raw result mid}
    (trace : Trace d b x w raw mid result z) (hit : Has key ty mid) :
    Has key ty z := by
  obtain ⟨_,inner,last,_⟩ := trace.continuation
  refine Safe.expectedV _ _ _ ?_ last
  rw [Check.exprInnerAt.eq_def] at inner
  dsimp -zeta only at inner
  obtain ⟨_,_,body,rest⟩ := bindRun inner
  rw [trace.body] at body
  cases body
  exact (show Lexical.Keeps (Has key ty) _ from by constant_cache_effect) hit rest

/-- Compare a path lookup and the referenced declaration at the end
of the value pass. Either declaration may occur first. -/
theorem atAlias {st declared outer row key item value raw i pos}
    (visit : BodyLayout.ConstantRows.Visit st declared outer row x)
    (target : BodyLayout.ConstantRows.Visit st declared key item value)
    (trace : Trace d (BodyLayout.ConstantRows.entering visit.before row) x
      (some (visit.before.constTys.get! outer)) raw z visit.result visit.after)
    (run : (Check.constTyAt i key pos).run a = .ok (raw.ty,z)) :
    target.before.constTys.get! key = raw.ty := by
  apply agree (st := declared) run (atAssignment target)
  · exact fun _ hit => afterValues target hit
  · intro ty hit
    have saved := throughResult trace hit
    exact rows visit.suffixChecks valueRow saved

end ConstantCache

namespace ConstantPath
open BodyLayout.ConstantRows
open BodyLayout.PathVisit (owner)
open BodyHistory.Pass (Progress ResFrame)

variable {g : Graph} {model key : String} {h : History g model st} {phase : Phases h}
  {item : Check.ConstDef} {q : BodyLimits.ScanCx} {i job} {pos : Span} {r : Check.Res}

/-- Keep the exact resolution written inside the assignment, including
when a specialized caller reads its ordinary recording. The paid site
is the name span, independently of the surrounding expression slot. -/
theorem recorded (visit : Visit st phase.declared key item x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some x)
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (cost : ByRole.Cost pos (BodyLimits.Occurrence.exprSites x) 1 .resolution)
    (pre : Progress true (entering visit.before item) a)
    (write : (Check.noteRes pos r).run a = .ok ((),b))
    (post : Progress true b visit.after) (mode : owner visit.after = owner a)
    (clean : BodyLimits.Failure.resolutionClash q pos = false) :
    q.resAtRec q.unit pos = some r := by
  obtain ⟨entry,mem,hit⟩ := Option.bind_eq_some_iff.mp caller.position
  have free := visit.resolutionAbsent selected assigned cost (List.mem_of_getElem? mem) hit
  have quiet := visit.ordinary (BodyLimits.roots_spanInjective selected) key
  have off : (a.inMono || a.synthetic) = false := by
    rw [← (Prod.mk.inj mode).2,quiet.instance_,quiet.synthetic]
    rfl
  have active := ((Pass.Safe.noteRes _ _).progress (b := true) write).record.symm.trans
    (post.record.symm.trans visit.active)
  have wrote := (ResFrame.ordinary write active off).later (post.during.trans visit.later).resolutions
  refine BodyLayout.PathVisit.selected (c := q) (a := a) ?_ ?_ clean
  · rw [off,state,unit,← show a.cur = item.valueUnit from pre.cur]
    exact wrote
  · intro _
    rw [state,name,unit]
    exact free

/-- A direct alias pays for its name in the assignment unit. The
resolution key and the cache lookup refer to the very same write,
even when the source and target declarations have different units. -/
theorem alias {p : _root_.Surface.Path} {raw : V} {depth j target loc}
    (visit : Visit st phase.declared key item (.mk (.path p) s))
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some (.mk (.path p) s))
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (trace : Trace d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
    (note : (Check.noteRes p.span (.const target)).run (entering visit.before item) = .ok ((),a))
    (lookup : (Check.constTyAt depth target loc).run a = .ok (raw.ty,z))
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.path p) s)) = .ok ()) :
    q.resAtRec q.unit p.span = some (.const target) ∧
      ∀ {row value} (other : Visit st phase.declared target row value),
        other.before.constTys.get! target = raw.ty := by
  refine ⟨?_,fun other => ConstantCache.atAlias visit other trace lookup⟩
  obtain ⟨_,_,_,full⟩ := trace.continuation
  have run : BodyLayout.ValueRun d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) visit.after := ⟨_,.inl full⟩
  obtain ⟨post,mode⟩ := run.afterBody trace.body
  have later := ((Pass.step depth).constTyAt _ _).progress (b := true) lookup
  have same := (BodyLayout.PathVisit.constOwner lookup).trans (BodyLayout.PathVisit.resOwner note)
  exact recorded visit selected assigned caller state name unit
    (BodyLayout.PathVisit.Form.plain.resolutionCost checkDepth)
    (.refl _) note (later.trans post) (mode.trans same)
    (Bool.eq_false_iff.mpr fun clash =>
      (BodyLayout.PathVisit.Issue.conflict clash).rejects .plain scan)

/-- The atom branch writes its name at the assignment unit. There is
no intervening cache lookup before the expression continuation. -/
theorem atomRead {p : _root_.Surface.Path} {raw : V} {tid idx j}
    (visit : Visit st phase.declared key item (.mk (.path p) s))
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some (.mk (.path p) s))
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (trace : Trace d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
    (note : (Check.noteRes p.span (.atom tid idx)).run (entering visit.before item) = .ok ((),z))
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.path p) s)) = .ok ()) :
    q.resAtRec q.unit p.span = some (.atom tid idx) := by
  obtain ⟨_,_,_,full⟩ := trace.continuation
  have run : BodyLayout.ValueRun d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) visit.after := ⟨_,.inl full⟩
  obtain ⟨post,mode⟩ := run.afterBody trace.body
  exact recorded visit selected assigned caller state name unit
    (BodyLayout.PathVisit.Form.plain.resolutionCost checkDepth)
    (.refl _) note post (mode.trans (BodyLayout.PathVisit.resOwner note))
    (Bool.eq_false_iff.mpr fun clash =>
      (BodyLayout.PathVisit.Issue.conflict clash).rejects .plain scan)

/-- At a committed assignment the checker starts with bounded
registries, and the entire continuation preserves allocated rows.
The constructor index can therefore use the same bound as a body path. -/
theorem ctorRead {p : _root_.Surface.Path} {raw : V} {idx j cs depth} {u : St}
    (visit : Visit st phase.declared key item (.mk (.path p) s))
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some (.mk (.path p) s))
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (trace : Trace d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
    (pick : (Check.resolveCtorAt depth p (some (visit.before.constTys.get! key))).run
      (entering visit.before item) = .ok (some (raw.ty,idx),a))
    (decl : (Check.variantCtors raw.ty).run a = .ok (cs,u))
    (note : (Check.noteRes p.span (.ctor raw.ty idx)).run u = .ok ((),z))
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.path p) s)) = .ok ()) :
    q.resAtRec q.unit p.span = some (.ctor raw.ty idx) ∧
      idx < (cs.getD []).length ∧ DeclaredCtors st raw.ty (cs.getD []) := by
  obtain ⟨_,_,_,full⟩ := trace.continuation
  have run : BodyLayout.ValueRun d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) visit.after := ⟨_,.inl full⟩
  obtain ⟨post,mode⟩ := run.afterBody trace.body
  have pre := (((Pass.step depth).resolveCtorAt _ _).progress (b := true) pick).trans
    ((Pass.Safe.variantCtors _).progress decl)
  refine ⟨recorded visit selected assigned caller state name unit
    (BodyLayout.PathVisit.Form.plain.resolutionCost checkDepth)
    pre note post (mode.trans (BodyLayout.PathVisit.resOwner note))
    (Bool.eq_false_iff.mpr fun clash =>
      (BodyLayout.PathVisit.Issue.conflict clash).rejects .plain scan),?_⟩
  have later := (post.tables rfl).trans visit.later.toTables
  have checked := ((Pass.step d).exprBodyAt _ _).tables trace.body
  have all := checked.trans later
  have global : GlobalCtors (entering visit.before item) st := by
    refine ⟨all.globals.symm,?_⟩
    intro id listed
    have bound : id < (entering visit.before item).types.size := by
      rcases listed with ⟨key,hit⟩ | ⟨key,cs,i,hit,mem⟩
      · rw [all.names] at hit
        exact visit.indices.1.names key _ hit
      · rw [all.globals] at hit
        exact visit.indices.1.ctors key _ hit _ mem
    exact ⟨bound,all.rows id bound⟩
  have bound := (ctorSource pick).bound (BodyStmt.Guard.registered h selected) decl note
    (global.later checked)
  exact ⟨bound,(retainsTypeOfTables later _).constructors (Pass.noOpaque h)
    (variantAfter decl note) bound⟩

/-- An explicit type application can allocate a new variant row.
Use the member index in that row, then preserve it through the
rest of the assignment and the committed continuation. -/
theorem genericRead {p : _root_.Surface.Path} {raw : V} {args m j}
    (visit : Visit st phase.declared key item (.mk (.genericPath p args (some m)) s))
    (selected : BodyLimits.roots st = .ok rs)
    (assigned : item.value = some (.mk (.genericPath p args (some m)) s))
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (trace : Trace (d+1) (entering visit.before item) (.mk (.genericPath p args (some m)) s)
      (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
    (scan : BodyLimits.Failure.visit (j+1) q n
      (.value (.mk (.genericPath p args (some m)) s)) = .ok ()) :
    ∃ (cs : List Check.Ctor) (idx : Nat), q.resAtRec q.unit p.span = some (.ctor raw.ty idx) ∧
      idx < cs.length ∧ cs[idx]!.fields.isEmpty = true ∧ DeclaredCtors st raw.ty cs := by
  obtain ⟨_,_,_,cs,idx,qual,inst,_,decl,index,empty,note⟩ := genericRun trace.body
  obtain ⟨_,_,_,full⟩ := trace.continuation
  have run : BodyLayout.ValueRun (d+1) (entering visit.before item)
      (.mk (.genericPath p args (some m)) s)
      (some (visit.before.constTys.get! key)) visit.after := ⟨_,.inl full⟩
  obtain ⟨post,mode⟩ := run.afterBody trace.body
  have pre := ((Pass.Safe.qualify _).progress (b := true) qual).trans
    (((Pass.step d).instGenericAt _ _ _).progress inst)
  have bound : idx < cs.length := (List.findIdx?_eq_some_iff_getElem.mp index).choose
  refine ⟨cs,idx,recorded visit selected assigned caller state name unit
    (BodyLayout.PathVisit.Form.generic.resolutionCost checkDepth)
    (pre.trans ((Pass.Safe.variantCtors _).progress decl)) note post
    (mode.trans (BodyLayout.PathVisit.resOwner note))
    (Bool.eq_false_iff.mpr fun clash =>
      (BodyLayout.PathVisit.Issue.conflict clash).rejects .generic scan),bound,empty,?_⟩
  have later := (post.tables rfl).trans visit.later.toTables
  exact (retainsTypeOfTables later _).constructors (Pass.noOpaque h)
    (variantAfter decl note) bound

end ConstantPath

/-- Conversion writes are compatible at every expression slot of
the assignment, even for a caller with a specialized key. -/
def ConstantPairs (q : BodyLimits.ScanCx) (e : SExpr) : Prop :=
  ∀ {y : SExpr} {src dst}, (∀ i, Cost y.sp (BodyLimits.Occurrence.visit i (.expr e)) 1) →
    BodyLimits.site q y.sp = .ok () → q.tyAtRec q.unit y.sp = some src →
    q.wantAtRec q.unit y.sp = some dst → BodyRecords.ConversionPair src dst

theorem ConstantPairs.single {q : BodyLimits.ScanCx} {kind}
    (pairs : ConstantPairs q (.mk kind s)) (form : BodyLayout.Operand.Single kind x) :
    ConstantPairs q x := by
  intro y src dst cost
  exact pairs (y := y) (form.enclose (y := y) cost).1

theorem ConstantPairs.split {q : BodyLimits.ScanCx} {l r}
    (pairs : ConstantPairs q x) (pair : BodyLayout.Operand.Pair l r x) :
    ConstantPairs q l ∧ ConstantPairs q r := by
  constructor
  · intro y src dst cost
    exact pairs (y := y) (pair.enclose (x := y) fun n => Cost.seq (cost n) growsVisit).1
  · intro y src dst cost
    exact pairs (y := y) (pair.enclose (x := y) fun n => Cost.seq growsVisit (cost n)).1

open BodyLayout.Operand (Elements Order)

/-- The checker prefix and suffix leave this component's slots
alone. This includes an unwritten accumulator inside the component,
whose vacancy matters when translation replays a flattened tree. -/
theorem ConstantRegion.element {q : BodyLimits.ScanCx} {kind xs pre post u}
    (reg : ConstantRegion q b z (.mk kind s) false)
    (form : Elements kind xs) (order : xs.Perm (pre ++ x :: post))
    (first : Order b pre a) (last : Order u post z) :
    ConstantRegion q a u x true := by
  refine ⟨form.child reg.slots order first last,?_⟩
  intro y cost _ keep
  obtain ⟨whole,proper,cut⟩ := form.isolate (s := s) (y := y) order cost
  apply reg.vacant (y := y) whole (fun _ => proper)
  intro m n start room
  obtain ⟨⟨_,here⟩,away⟩ := cut n room
  obtain ⟨left,right⟩ := away (k := focus m y.sp) rfl
  exact last.safe right (keep (first.safe left start) here)

/-- A conversion recorded inside one component is covered by the
same assignment scan, regardless of the checker traversal order. -/
theorem ConstantPairs.element {q : BodyLimits.ScanCx} {kind xs}
    (pairs : ConstantPairs q (.mk kind s)) (form : Elements kind xs) (mem : x ∈ xs) :
    ConstantPairs q x := by
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp mem
  intro y src dst cost
  exact pairs (y := y) (form.isolate (s := s) (y := y)
    (ls := ls) (rs := rs) (.refl _) cost).1

/-- The actual checks in an inference loop, with the chosen seed
omitted at its reuse index. Each checked value has the layout of the
common element type even when the checker joins sibling types. -/
structure SeedChecks (d : Nat) (ty : Check.Ty) (b : St) (xs : List SExpr) (z : St) : Prop where
  order : Order b xs z
  select : ∀ e ∈ xs, ∃ pre post a u w v, xs = pre ++ e :: post ∧
    Order b pre a ∧ (Check.exprAt d e w).run a = .ok (v,u) ∧
    Index.Good (Index.extent a) w ∧ LayoutEq v.ty ty ∧ Order u post z

theorem SeedChecks.cons {ty xs} (run : (Check.exprAt d x w).run b = .ok (v,a))
    (hint : Index.Good (Index.extent b) w) (layout : LayoutEq v.ty ty)
    (tail : SeedChecks d ty a xs z) : SeedChecks d ty b (x :: xs) z := by
  refine ⟨.cons run hint tail.order,?_⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨[],xs,_,_,_,_,rfl,.nil,run,hint,layout,tail.order⟩
  obtain ⟨pre,post,_,_,_,_,rfl,first,checked,good,shape,last⟩ := tail.select e later
  exact ⟨x :: pre,post,_,_,_,_,rfl,.cons run hint first,checked,good,shape,last⟩

def pendingIndices (pre : Option (Nat × V)) (is : List Nat) : List Nat :=
  match pre with
  | none => is
  | some (i,_) => is.filter (· != i)

/-- A reused seed contributes its cached type to the next hint but
no second expression check to the slot preservation argument. -/
theorem Steps.seedChecks {xs pre ty is} (steps : Steps d xs pre ty b is w z)
    (valid : Index.State (Index.extent b) b) (hint : Index.Good (Index.extent b) w)
    (seed : Index.Good (Index.extent b) pre) :
    SeedChecks d ty b ((pendingIndices pre is).map fun i => xs[i]!) z := by
  induction steps with
  | nil =>
    have eq : pendingIndices pre [] = [] := by cases pre <;> rfl
    rw [eq]
    exact ⟨.nil,by simp⟩
  | @check b i is w y a z fresh run shape _ ih =>
    have eq : pendingIndices pre (i :: is) = i :: pendingIndices pre is := by
      cases pre with
      | none => rfl
      | some row =>
        obtain ⟨j,p⟩ := row
        have ne := Ne.symm (fresh j p rfl)
        simp [pendingIndices,ne]
    rw [eq,List.map_cons]
    obtain ⟨le,next,val⟩ := (Index.step d).exprAt _ _ hint (Index.Extent.refl _) valid run
    exact .cons run hint shape (ih next
      (Index.Good.some (Index.Good.getD (Index.Bound.more le hint) (Index.Good.val val)))
      (Index.Bound.more le seed))
  | reuse hit _ ih =>
    subst pre
    simp only [pendingIndices,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    have val := Index.Good.second (Index.Good.unsome seed)
    exact ih valid (Index.Good.some (Index.Good.getD hint (Index.Good.val val))) seed

/-- Context probes leave the input state unchanged by seedIndexRun.
Move the actual seed check to the front, omitting exactly its index
from the loop. The permutation retains every source occurrence. -/
theorem Schedule.seedChecks {xs ty} (plan : Schedule d xs b ty z w)
    (valid : Index.State (Index.extent b) b) (hint : Index.Good (Index.extent b) w) :
    ∃ ys, xs.Perm ys ∧ SeedChecks d ty b ys z := by
  have indices : ((List.range xs.length).map fun i => xs[i]!) = xs := by
    apply List.ext_getElem (by simp)
    intro i _ lt
    simp [List.getElem?_eq_getElem lt]
  cases plan with
  | direct _ steps =>
    refine ⟨_,?_,steps.seedChecks valid hint Index.Good.none⟩
    rw [pendingIndices,indices]
  | seed pick run shape steps =>
    obtain ⟨_,next,val⟩ := (Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) valid run
    have tail := steps.seedChecks next (Index.Good.some (Index.Good.siblingTy (Index.Good.val val)))
      (Index.Good.some (Index.Good.makePair trivial val))
    refine ⟨_,?_,.cons run Index.Good.none shape tail⟩
    have perm := (List.perm_cons_erase ((seedIndexRun pick).2 _ rfl)).map fun i => xs[i]!
    rw [List.nodup_range.erase_eq_filter,indices,List.map_cons] at perm
    exact perm

/-- Select the checker interval for a source element even if it
provided the seed. Both its retained and vacant slots are protected
by the actual prefix and suffix in checker order. -/
theorem ConstantRegion.collectionItem {q : BodyLimits.ScanCx} {kind xs ty}
    (reg : ConstantRegion q b z (.mk kind s) false)
    (form : Elements kind xs) (plan : Schedule d xs b ty z w)
    (hint : Index.Good (Index.extent b) w) (mem : x ∈ xs) :
    ∃ a u t v, (Check.exprAt d x t).run a = .ok (v,u) ∧
      Index.Good (Index.extent a) t ∧ ConstantRegion q a u x true ∧ LayoutEq v.ty ty := by
  obtain ⟨_,perm,visits⟩ := plan.seedChecks reg.slots.valid hint
  obtain ⟨_,_,_,_,_,_,rfl,first,run,good,shape,last⟩ :=
    visits.select x (perm.mem_iff.mp mem)
  exact ⟨_,_,_,_,run,good,reg.element form perm first last,shape⟩

open BodyLayout.Operand (entries)

/-- Flatten in checker order. The key can allocate type rows before
the value is checked, and the value before the next key is checked. -/
theorem Rows.ordered {ps kt vt kw vw} (rows : Rows d kt vt b ps kw vw z)
    (valid : Index.State (Index.extent b) b)
    (key : Index.Good (Index.extent b) kw) (val : Index.Good (Index.extent b) vw) :
    Order b (entries ps) z := by
  induction rows with
  | nil => exact .nil
  | cons k v _ _ _ ih =>
    obtain ⟨le,mid,kv⟩ := (Index.step d).exprAt _ _ key (Index.Extent.refl _) valid k
    have value := Index.Bound.more le val
    obtain ⟨more,state,vv⟩ := (Index.step d).exprAt _ _ value (Index.Extent.refl _) mid v
    exact .cons k key (.cons v value (ih state
      (Index.Bound.more more (inferredIndex (Index.Bound.more le key) kv))
      (inferredIndex (Index.Bound.more more value) vv)))

/-- Keep each row together, so the value starts in the actual state
left by its key. The two columns need different layout witnesses. -/
theorem Rows.surrounding {ps kt vt kw vw k} (rows : Rows d kt vt b ps kw vw z)
    (valid : Index.State (Index.extent b) b)
    (key : Index.Good (Index.extent b) kw) (val : Index.Good (Index.extent b) vw)
    (mem : (k,x) ∈ ps) :
    ∃ pre post a u m t w kv xv, entries ps = pre ++ k :: x :: post ∧
      Order b pre a ∧ (Check.exprAt d k t).run a = .ok (kv,u) ∧
      Index.Good (Index.extent a) t ∧ LayoutEq kv.ty kt ∧
      (Check.exprAt d x w).run u = .ok (xv,m) ∧
      Index.Good (Index.extent u) w ∧ LayoutEq xv.ty vt ∧ Order m post z := by
  induction rows with
  | nil => contradiction
  | @cons b a u z f y xs kw vw kv xv first second left right rest ih =>
    obtain ⟨le,mid,ktype⟩ := (Index.step d).exprAt _ _ key (Index.Extent.refl _) valid first
    have value := Index.Bound.more le val
    obtain ⟨more,state,vtype⟩ := (Index.step d).exprAt _ _ value (Index.Extent.refl _) mid second
    have nextK := Index.Bound.more more (inferredIndex (Index.Bound.more le key) ktype)
    have nextV := inferredIndex (Index.Bound.more more value) vtype
    rcases List.mem_cons.mp mem with head | later
    · cases head
      exact ⟨[],entries xs,_,_,_,_,_,_,_,rfl,.nil,first,key,left,second,value,right,
        rest.ordered state nextK nextV⟩
    obtain ⟨pre,post,_,_,_,_,_,_,_,eq,before,run,hint,ty,check,want,layout,last⟩ :=
      ih state nextK nextV later
    refine ⟨f :: y :: pre,post,_,_,_,_,_,_,_,?_,.cons first key (.cons second value before),
      run,hint,ty,check,want,layout,last⟩
    change f :: y :: entries xs = _
    rw [eq]
    rfl

/-- One checked map column with its own inferred layout, saved slots
and compatible conversions. -/
def MapCell (q : BodyLimits.ScanCx) (d : Nat) (x : SExpr) (ty : Check.Ty) : Prop :=
  ∃ a u t v, (Check.exprAt d x t).run a = .ok (v,u) ∧ Index.Good (Index.extent a) t ∧
    ConstantRegion q a u x true ∧ ConstantPairs q x ∧ LayoutEq v.ty ty

/-- The key must survive its own value as well as the remaining rows.
For the value, the key belongs to the prefix instead. -/
theorem ConstantRegion.mapRow {q : BodyLimits.ScanCx} {ps kt vt k}
    (reg : ConstantRegion q b z (.mk (.map ps) s) false)
    (pairs : ConstantPairs q (.mk (.map ps) s))
    (rows : Rows d kt vt b ps (mapWants w).1 (mapWants w).2 z)
    (hint : Index.Good (Index.extent b) w) (mem : (k,x) ∈ ps) :
    MapCell q d k kt ∧ MapCell q d x vt := by
  have hints := mapIndices hint
  obtain ⟨pre,post,_,_,_,_,_,_,_,eq,before,key,kh,kl,value,vh,vl,after⟩ :=
    rows.surrounding reg.slots.valid (Index.Good.first hints) (Index.Good.second hints) mem
  have keyMem : k ∈ entries ps := by rw [eq]; simp
  have valMem : x ∈ entries ps := by rw [eq]; simp
  refine ⟨⟨_,_,_,_,key,kh,reg.element .map (by rw [eq]) before (.cons value vh after),
    pairs.element .map keyMem,kl⟩,⟨_,_,_,_,value,vh,?_,pairs.element .map valMem,vl⟩⟩
  have append {b a u : St} {xs ys} (pre : Order b xs a) (tail : Order a ys u) :
      Order b (xs ++ ys) u := by
    induction pre with
    | nil => exact tail
    | cons run good _ ih => exact .cons run good (ih tail)
  exact reg.element .map (by rw [eq,List.append_assoc]; exact .refl _)
    (append before (.cons key kh .nil)) after

/-- Keep the checker states of the tuple run. A hint from the
original list is still allocated after each previous component. -/
theorem Items.order {xs ws vs} (items : Items d b xs ws z vs)
    (valid : Index.State (Index.extent b) b) (hints : Index.Good (Index.extent b) ws) :
    Order b xs z := by
  induction items with
  | nil => exact .nil
  | cons run _ ih =>
    obtain ⟨head,tail⟩ := Index.Good.uncons hints
    obtain ⟨le,next,_⟩ := (Index.step d).exprAt _ _ head (Index.Extent.refl _) valid run
    exact .cons run head (ih next (Index.Bound.more le tail))

/-- Locate the checks on both sides of this particular tuple
component, using its run to fix the state where the suffix starts.
The prefix length also gives its scanner index. -/
theorem Element.surrounding {xs ws vs m u}
    (pos : Element d b xs ws n a x w m) (items : Items d b xs ws z vs)
    (valid : Index.State (Index.extent b) b) (hints : Index.Good (Index.extent b) ws)
    (run : (Check.exprAt d x w).run a = .ok (v,u)) :
    ∃ pre post, xs = pre ++ x :: post ∧ m = n-1-pre.length ∧
      Order b pre a ∧ Order u post z := by
  induction pos generalizing vs with
  | here =>
    cases items with
    | cons first rest =>
      rw [run] at first
      cases first
      obtain ⟨head,tail⟩ := Index.Good.uncons hints
      obtain ⟨le,next,_⟩ := (Index.step d).exprAt _ _ head (Index.Extent.refl _) valid run
      exact ⟨[],_,rfl,by simp,.nil,rest.order next (Index.Bound.more le tail)⟩
  | later prev _ ih =>
    cases items with
    | cons first rest =>
      rw [prev] at first
      cases first
      obtain ⟨head,tail⟩ := Index.Good.uncons hints
      obtain ⟨le,next,_⟩ := (Index.step d).exprAt _ _ head (Index.Extent.refl _) valid prev
      obtain ⟨pre,post,rfl,eq,before,after⟩ :=
        ih rest next (Index.Bound.more le tail) run
      exact ⟨_ :: pre,post,rfl,by simp only [List.length_cons]; omega,
        .cons prev head before,after⟩

/-- A tuple pays one list step per checked component, plus the
terminal step. Keep the checker result type of each component
alongside the translation rather than inferring it from the product. -/
theorem Items.translateComponents {xs ws vs ts i}
    (items : Items d b xs ws z vs) (enough : xs.length < n)
    (le : i ≤ Front.layDepth) (layout : Front.layAll st i (vs.map (·.ty)) = some ts)
    (child : ∀ {u x w k y v σ}, Element d b xs ws n u x w k →
      (Check.exprAt d x w).run u = .ok (v,y) →
      Front.lay st Front.layDepth v.ty = some σ →
      ∃ t, tr k Φ Γ c x = .ok ⟨σ,t⟩) :
    ∃ terms, trList n Φ Γ c xs = .ok terms ∧ terms.map (·.ty) = ts := by
  induction items generalizing n i ts with
  | nil =>
    cases n with
    | zero => contradiction
    | succ =>
      cases i with
      | zero => contradiction
      | succ => cases layout; exact ⟨[],by rw [trList]; rfl,rfl⟩
  | cons run rest ih =>
    cases n with
    | zero => contradiction
    | succ =>
      cases i with
      | zero => contradiction
      | succ =>
        simp only [List.map_cons] at layout
        obtain ⟨σ,_,head,tail,rfl⟩ := layoutCons layout
        obtain ⟨t,term⟩ := child .here run (layoutMore (Nat.le_of_succ_le le) head)
        obtain ⟨terms,more,types⟩ := ih (Nat.lt_of_succ_lt_succ enough) (Nat.le_of_succ_le le)
          tail (fun pos => child (.later run pos))
        refine ⟨⟨σ,t⟩ :: terms,?_,by simp only [List.map_cons,types]⟩
        rw [trList,term,more]
        rfl

/-- Replay a fully checked component at any inherited conversion
marker and temporary depth. Its parent supplies the child's own value scan. -/
def ComponentReplay (q : BodyLimits.ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (x : SExpr) : Prop :=
  ∀ {d b w v z τ j n mark depth}, (Check.exprAt d x w).run b = .ok (v,z) →
    Index.Good (Index.extent b) w → ConstantRegion q b z x true → ConstantPairs q x →
    Front.lay q.st Front.layDepth v.ty = some τ →
    BodyLimits.Failure.visit j q n (.value x) = .ok () →
    Ready n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} x τ

open BodyLayout (CollectionLiteral valueBudget)

/-- Use the same index for the scanned value and the checker interval.
Earlier components spend list fuel and may allocate new type rows. -/
theorem ConstantRegion.tupleList {q : BodyLimits.ScanCx} {j xs ws vs ts mark depth}
    (reg : ConstantRegion q b z (.mk (.tuple xs) s) false)
    (pairs : ConstantPairs q (.mk (.tuple xs) s))
    (items : Items d b xs ws z vs) (hints : Index.Good (Index.extent b) ws)
    (layout : Front.layAll q.st (Front.layDepth-1) (vs.map (·.ty)) = some ts)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.tuple xs) s)) = .ok ())
    (children : ∀ e ∈ xs, ComponentReplay q Φ Γ e) :
    ∃ terms, trList (valueBudget q n s) Φ Γ
      {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} xs = .ok terms ∧
      terms.map (·.ty) = ts := by
  have enough : xs.length < valueBudget q n s := Nat.lt_of_not_ge fun short =>
    (CollectionLiteral.Issue.spent (a := .values .tuple xs) short).rejects (d := j) scan
  apply items.translateComponents enough (Nat.sub_le _ _) layout
  intro u e w k y v σ pos run lay
  obtain ⟨pre,post,eq,idx,first,last⟩ := pos.surrounding items reg.slots.valid hints run
  have mem : e ∈ xs := by rw [eq]; simp
  have row : (e,pre.length) ∈ xs.zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [eq]
    simp
  have seen : BodyLimits.Failure.visit j q k (.value e) = .ok () := by
    rw [idx]
    exact (CollectionLiteral.Entry.item (shape := .tuple) row).passes (d := j) scan
  exact (children e mem (mark := mark) (depth := depth) run (pos.indices reg.slots.valid hints).2
    (reg.element .tuple (by rw [eq]) first last) (pairs.element .tuple mem) lay seen).1

theorem ConstantPairs.plain {q : BodyLimits.ScanCx}
    (pairs : ConstantPairs q x) (shape : NoMeetLayout τ)
    (layout : RecordedLayout q x.sp τ) (site : BodyLimits.site q x.sp = .ok ()) :
    q.wantAtRec q.unit x.sp = none := by
  unfold RecordedLayout at layout
  cases read : q.tyAtRec q.unit x.sp with
  | none => simp [read] at layout
  | some src =>
    rw [read] at layout
    change Front.lay q.st Front.layDepth src = some τ at layout
    cases want : q.wantAtRec q.unit x.sp with
    | none => rfl
    | some dst =>
      rcases pairs (y := x) (fun n => costRoot n x) site read want with ⟨rfl,_⟩ | ⟨need,ok⟩
      · cases shape <;> cases layout
      exact (shape.reject ((compatibleLayout ok).symm.trans layout) need).elim

/-- A constant assignment has an ordinary source even when reached
through a specialized caller. Keeping the source type lets a replay
distinguish Boolean and numeric literals from singleton records. -/
def ConstantSource (c : Cx) (sp : Span) (result : Check.Ty) : Prop :=
  ∃ src, c.tyAtRec c.unit sp = some src ∧ Check.compatible src result = true ∧
    ∀ dst, BodyLimits.site c sp = .ok () → c.wantAtRec c.unit sp = some dst →
      BodyRecords.ConversionPair src dst

/-- Neither the expected type nor the stored source may change a
nominal identity. Consequently the expression slot is unconverted,
even if a specialized caller falls back to the ordinary type. -/
theorem ConstantSource.nominal {id t} (source : ConstantSource c s y.ty)
    (trace : Trace d b x (some t) v a y z) (kind : v.ty = .def_ id)
    (site : BodyLimits.site c s = .ok ()) :
    c.tyAtRec c.unit s = some (.def_ id) ∧ c.wantAtRec c.unit s = none := by
  have accepted := trace.accepts t rfl
  rw [kind,Check.compatible.eq_def] at accepted
  have same : Check.Ty.def_ id = t := by
    split at accepted
    · exact eq_of_beq (by assumption)
    · cases t <;> contradiction
  subst t
  obtain ⟨src,stored,ok,pairs⟩ := source
  have result : y.ty = .def_ id := by
    simp [trace.resultEq,Check.coerce,kind,Check.needsCoerce]
  rw [result,Check.compatible.eq_def] at ok
  have exactType : src = .def_ id := by
    split at ok
    · exact eq_of_beq (by assumption)
    · cases src <;> contradiction
  subst src
  refine ⟨stored,?_⟩
  cases want : c.wantAtRec c.unit s with
  | none => rfl
  | some dst => exact (BodyRecords.nominalSource (pairs dst site want).source).elim

/-- A recursive alias changes the scan unit and constant stack. The
recording depends only on the committed visit, state and caller key. -/
theorem ConstantPath.recording {q : BodyLimits.ScanCx} {key item value}
    {g model} {h : History g model st} {phase : Phases h} {i job}
    (visit : BodyLayout.ConstantRows.Visit st phase.declared key item value)
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some value)
    (caller : At h i job) (state : q.st = st) (callerKey : q.key = job.key)
    (coercions : CoercionsTyped st) :
      ConstantRegion (BodyLayout.PathVisit.home q key item)
        (BodyLayout.ConstantRows.entering visit.before item) visit.after value true ∧
      ConstantPairs (BodyLayout.PathVisit.home q key item) value ∧
      ConstantSource (BodyLayout.PathVisit.home q key item) value.sp visit.result.ty ∧
      (Front.lay st Front.layDepth (visit.before.constTys.get! key) = some τ →
        RecordedLayout (BodyLayout.PathVisit.home q key item) value.sp τ) := by
  let home := BodyLayout.PathVisit.home q key item
  obtain ⟨t,read,ok⟩ := visit.finalTyped (c := home) selected assigned state rfl
  have pairs : ConstantPairs home value := by
    intro y src dst cost site readAt want
    have valid : BodyRecords.ConversionSources home.st := by
      change BodyRecords.ConversionSources q.st
      rw [state]
      exact BodyRecords.checkedSources h
    have source : home.toCx.checkTy y.sp = .ok src := by
      rw [Cx.checkTy,readAt]; rfl
    apply (valid.pairOrCrossed site source want).resolve_right
    rintro ⟨shadow,_⟩
    obtain ⟨job,pos,hit⟩ := Option.bind_eq_some_iff.mp caller.position
    apply shadow
    change q.st.monoTy.get? (q.key,item.valueUnit,y.sp.lo,y.sp.hi) = none
    rw [state,callerKey]
    exact visit.valueLookup selected assigned cost (List.mem_of_getElem? pos) hit
  have typed : CoercionsTyped home.st := by
    change CoercionsTyped q.st
    rw [state]
    exact coercions
  refine ⟨ConstantRegion.assignment visit selected assigned state rfl typed,
    pairs,⟨t,read,ok,fun _ site => pairs (y := value) (fun n => costRoot n value) site read⟩,?_⟩
  intro layout
  obtain ⟨_,_,_,_,trace⟩ := traceExpr visit.run
  change (BodyLimits.typed home value.sp >>= Front.lay q.st Front.layDepth) = some τ
  rw [read,state]
  exact (compatibleLayout ok).trans (trace.expectedLayout.trans layout)

/-- Obtain the original caller once, before following any aliases.
Its key selects the effective recording at every destination. -/
theorem BodyUse.constantVisit {q : BodyLimits.ScanCx} {key item value}
    (here : BodyUse rs d b x w v z result out n Φ Γ c τ)
    (same : q.toCx = c) (found : c.st.consts.get? key = some item)
    (assigned : item.value = some value) :
    ∃ g model, ∃ (h : History g model st) (phase : Phases h)
        (_ : BodyLayout.ConstantRows.Visit st phase.declared key item value),
      ∃ i job, At h i job ∧ q.st = st ∧ q.key = job.key ∧ CoercionsTyped st := by
  obtain ⟨_,_,checked⟩ := here.path.checkedModel
  obtain ⟨h⟩ := checkedHistory checked
  obtain ⟨_,_,_,caller,_,_,owner⟩ := here.committedAddress h
  obtain ⟨phase⟩ := phases h
  rw [here.finalState] at found
  obtain ⟨visit⟩ := BodyLayout.ConstantRows.committed phase found assigned
  have state := (congrArg Cx.st same).trans here.finalState
  have callerKey := (congrArg Cx.key same).trans owner
  exact ⟨_,_,h,phase,visit,_,_,caller,state,callerKey,Coercion.checked checked⟩

/-- A constant read uses the committed assignment, even on a cache
hit. Its recording was made in the value unit and is visible under
this particular caller key, including for a specialized caller. -/
theorem BodyUse.constantRecording {q : BodyLimits.ScanCx} {key item value}
    (here : BodyUse rs d b x w v z result out n Φ Γ c τ)
    (same : q.toCx = c) (found : c.st.consts.get? key = some item)
    (assigned : item.value = some value) :
    ∃ g model, ∃ (h : History g model st) (phase : Phases h)
        (visit : BodyLayout.ConstantRows.Visit st phase.declared key item value),
      ConstantRegion (BodyLayout.PathVisit.home q key item)
        (BodyLayout.ConstantRows.entering visit.before item) visit.after value true ∧
      ConstantPairs (BodyLayout.PathVisit.home q key item) value ∧
      ConstantSource (BodyLayout.PathVisit.home q key item) value.sp visit.result.ty ∧
      (Front.lay st Front.layDepth (visit.before.constTys.get! key) = some τ →
        RecordedLayout (BodyLayout.PathVisit.home q key item) value.sp τ) := by
  obtain ⟨_,_,h,phase,visit,_,_,caller,state,callerKey,typed⟩ :=
    here.constantVisit same found assigned
  exact ⟨_,_,h,phase,visit,ConstantPath.recording visit here.selected assigned caller
    state callerKey typed⟩

/-- A non-immediate assignment reaches the ordinary value scan.
The destination itself may still require a nested Nat conversion.
Use the assignment's recorded source, even when it differs from the
type at the caller's path span. -/
theorem constantOfReady {q : BodyLimits.ScanCx} {key item mark t j fuel}
    (same : q.toCx = c)
    (saved : BodyLayout.ValueRecording (BodyLayout.PathVisit.home q key item) x)
    (layout : Front.lay c.st Front.layDepth t = some τ)
    (scan : BodyLimits.Failure.destination j (BodyLayout.PathVisit.home q key item)
      fuel t x = .ok ())
    (regular : BodyLimits.Failure.immediate (BodyLayout.PathVisit.home q key item) x = false)
    (child : ∀ k, fuel = k+2 →
      BodyLimits.Failure.visit j (BodyLayout.PathVisit.home q key item) k (.value x) = .ok () →
      Ready k Φ Γ (BodyStmt.Picks.constantCx {c with met := mark} key item.valueUnit) x τ) :
    ∃ tm, trDest fuel Φ Γ (BodyStmt.Picks.constantCx {c with met := mark} key item.valueUnit)
      t τ x = .ok tm := by
  obtain ⟨k,rfl,passed⟩ := BodyRecords.destinationValue scan regular
  have ready := child k rfl passed
  subst c
  let own := BodyStmt.Picks.constantCx {q.toCx with met := mark} key item.valueUnit
  let home := BodyLayout.PathVisit.home q key item
  have lay : own.lay t = .ok τ := by
    rw [Cx.lay,show Front.lay own.st Front.layDepth t = some τ from layout]; rfl
  by_cases direct : own.wantAtRec own.unit x.sp ≠ none ∨ natNested t = false
  · exact BodyRecords.fieldDestination lay direct ready
  have plain : own.wantAtRec own.unit x.sp = none :=
    Classical.byContradiction fun no => direct (.inl no)
  have nested : natNested t = true := by
    cases eq : natNested t with
    | true => rfl
    | false => exact (direct (.inr eq)).elim
  obtain ⟨src,stored⟩ := saved.rootSlot.checkedValue.recorded
  have ok : BodyLimits.conversion home x.sp 64 src t = .ok () := by
    rw [BodyLimits.Failure.destinationRun] at scan
    change home.wantAtRec home.unit x.sp = none at plain
    change BodyLimits.typed home x.sp = some src at stored
    change (do
      if natNested t && (home.wantAtRec home.unit x.sp).isNone then
        if let some a := BodyLimits.typed home x.sp then BodyLimits.conversion home x.sp 64 a t
      BodyLimits.Failure.expected j home (k+2-1) x) = .ok () at scan
    simp only [nested,plain,Option.isNone_none,Bool.and_true,↓reduceIte,stored] at scan
    exact (BodyLimits.splitRun scan).choose_spec.1
  have parts : BodyRecords.PartsAt own 64 src t τ :=
    BodyRecords.PartsAt.ofScan (c := own) ok layout
  exact BodyRecords.nestedDestination (c := own) nested plain stored ready parts

/-- No effective conversion can target a Boolean literal, including
a read through a specialized caller. The assignment check determines
the nominal type before the layout is used. -/
theorem constantBool {q : BodyLimits.ScanCx} {depth : Nat} {key item mark j flag}
    (same : q.toCx = c)
    (checked : (Check.exprAt d (.mk (.bool flag) s) w).run a = .ok (v,z))
    (source : ConstantSource (BodyLayout.PathVisit.home q key item) s v.ty)
    (layout : RecordedLayout (BodyLayout.PathVisit.home q key item) s τ)
    (scan : BodyLimits.Failure.visit j (BodyLayout.PathVisit.home q key item)
      n (.value (.mk (.bool flag) s)) = .ok ()) :
    Ready n Φ Γ (BodyStmt.Picks.constantCx {c with met := mark, tempDepth := depth} key item.valueUnit)
      (.mk (.bool flag) s) τ := by
  subst c
  let home := BodyLayout.PathVisit.home q key item
  obtain ⟨i,raw,_,_,trace⟩ := traceExpr checked
  have r : raw = {ty := .bool} := by
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k] at body
      cases body; rfl
  subst raw
  have bool : v.ty = .bool := by
    rw [trace.resultEq]
    cases w with
    | none => rfl
    | some t => cases t <;> rfl
  rw [bool] at source
  obtain ⟨src,read,ok,pair⟩ := source
  have eq : src = .bool := by cases src <;> first | rfl | contradiction
  subst src
  unfold RecordedLayout at layout
  rw [read] at layout
  have target := Option.some.inj (show some Ty.bool = some τ from layout)
  subst τ
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
    have plain : home.wantAtRec home.unit s = none := by
      cases want : home.wantAtRec home.unit s with
      | none => rfl
      | some t =>
        have bad := (pair t site want).source
        rcases bad with bad | ⟨dst,bad⟩
        · contradiction
        cases dst <;> contradiction
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
      (Nat.lt_of_le_of_lt (Nat.zero_le _) room))
    exact readyOfValue (by simp [_root_.Surface.Expr.k]) ⟨_,boolValue flag plain⟩

/-- Ordinary unsuffixed digits, including a syntactic minus, can
meet Nat. A marker inherited from the caller can suppress that meet. -/
private theorem replayDigits {kind} (lit : ScanLiteral kind)
    (read : c.tyAtRec c.unit s = some src) (noBits : bvAt c s = none)
    (room : BodyLimits.Failure.charge c s < n)
    (nat : ∀ dst, c.wantAtRec c.unit s = some dst → dst = .nat) :
    Ready n Φ Γ c (.mk kind s) .int := by
  apply readyOfValue (by cases lit <;> simp [_root_.Surface.Expr.k])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
    (Nat.lt_of_le_of_lt (Nat.zero_le _) room))
  cases want : c.wantAtRec c.unit s with
  | none =>
    cases lit <;> rw [tr.eq_def] <;> simp only [want,noBits] <;> exact ⟨_,rfl⟩
  | some dst =>
    have eq := nat _ want
    subst dst
    have pos : 0 < k := by simp [BodyLimits.Failure.charge,want] at room; omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    cases mark : c.met != some (c.unit,s.lo,s.hi) with
    | false =>
      cases lit <;> rw [tr.eq_def] <;>
        simp only [want,mark,Bool.false_eq_true,↓reduceIte,noBits] <;> exact ⟨_,rfl⟩
    | true =>
      let m := {c with met := some (c.unit,s.lo,s.hi)}
      have raw : ∃ a, tr (l+1) Φ Γ m (.mk kind s) = .ok ⟨.int,a⟩ := by
        have mWant : m.wantAtRec m.unit s = some .nat := want
        have mMark : (m.met != some (m.unit,s.lo,s.hi)) = false := by simp [m]
        have mBits : bvAt m s = none := noBits
        cases lit <;> rw [tr.eq_def] <;>
          simp only [mWant,mMark,Bool.false_eq_true,↓reduceIte,mBits] <;> exact ⟨_,rfl⟩
      obtain ⟨a,raw⟩ := raw
      obtain ⟨b,converted⟩ := toNatTerm (c.temp "n") a
      rw [tr.eq_def]
      simp only [want,mark,read,↓reduceIte]
      dsimp only [m] at raw
      exact ⟨b,by simp [raw,converted,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]⟩

/-- At a scalar assignment slot, only an integer can have a
conversion, and its destination is Nat. -/
theorem scalarConversion {t} (ty : scalar src = some t)
    (pair : BodyRecords.ConversionPair src dst) : dst = .nat := by
  rcases pair with ⟨_,rfl⟩ | ⟨need,_⟩
  · rfl
  cases src <;> cases ty <;> rw [Check.needsCoerce.eq_def] at need <;>
    split at need <;> first | contradiction | (cases dst <;> first | rfl | contradiction)

/-- The scalar source prevents a singleton record from masquerading
as an integer. The expected-type shortcut already handled all digits
whose recorded type is a bit-vector. -/
theorem constantDigits {q : BodyLimits.ScanCx} {depth : Nat} {key item mark j m kind}
    (same : q.toCx = c) (lit : ScanLiteral kind)
    (checked : (Check.exprAt d (.mk kind s) w).run a = .ok (v,z))
    (source : ConstantSource (BodyLayout.PathVisit.home q key item) s v.ty)
    (layout : RecordedLayout (BodyLayout.PathVisit.home q key item) s τ)
    (regular : BodyLimits.Failure.immediate (BodyLayout.PathVisit.home q key item) (.mk kind s) = false)
    (scan : BodyLimits.Failure.visit j (BodyLayout.PathVisit.home q key item) n
      (.value (.mk kind s)) = .ok ()) (le : n ≤ m) :
    Ready m Φ Γ (BodyStmt.Picks.constantCx {c with met := mark, tempDepth := depth} key item.valueUnit)
      (.mk kind s) τ := by
  subst c
  let home := BodyLayout.PathVisit.home q key item
  obtain ⟨i,raw,_,_,trace⟩ := traceExpr checked
  obtain ⟨src,read,ok,pair⟩ := source
  have numeric : ∃ t, scalar src = some t := by
    rw [trace.scalarSource ok]
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i => exact numericScalar (by cases lit <;> trivial) body
  obtain ⟨t,ty⟩ := numeric
  have recorded := layout
  unfold RecordedLayout at layout
  rw [read] at layout
  change Front.lay q.st Front.layDepth src = some τ at layout
  have integer : Check.isInt src = true := by
    cases src <;> try rfl
    all_goals cases ty <;> try cases layout
    cases lit <;> simp [BodyLimits.Failure.immediate,BodyLimits.typed,read,
      _root_.Surface.Expr.sp,_root_.Surface.Expr.k] at regular
  have target : τ = .int := by
    cases src <;> first | contradiction | exact (Option.some.inj (show some Ty.int = some τ from layout)).symm
  subst τ
  have noBits : bvAt home s = none := by
    unfold RecordedLayout at recorded
    rw [bvAt,show (home.tyAtRec home.unit s >>= Front.lay home.st Front.layDepth) = some .int from recorded]
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
    refine replayDigits lit (src := src) read noBits (Nat.lt_of_lt_of_le room le) ?_
    intro dst want
    exact scalarConversion ty (pair dst site want)

/-- A bit-vector result cannot be a Nat conversion destination,
even if the caller supplied a conversion marker. -/
theorem ConstantSource.bitsPlain {c : Cx} {result sign width}
    (source : ConstantSource c s result) (layout : RecordedLayout c s (.bv sign width))
    (site : BodyLimits.site c s = .ok ()) : c.wantAtRec c.unit s = none := by
  obtain ⟨src,read,_,pair⟩ := source
  unfold RecordedLayout at layout
  rw [read] at layout
  change Front.lay c.st Front.layDepth src = some (.bv sign width) at layout
  cases want : c.wantAtRec c.unit s with
  | none => rfl
  | some dst =>
    rcases pair dst site want with ⟨rfl,_⟩ | ⟨need,ok⟩
    · cases layout
    exact (NoMeetLayout.bits.reject ((compatibleLayout ok).symm.trans layout) need).elim

/-- A suffix gets its width from the checked literal and its parsed
magnitude from the scanner in the assignment unit. -/
theorem constantSuffix {q : BodyLimits.ScanCx} {depth : Nat} {key item mark j m text}
    (same : q.toCx = c)
    (checked : (Check.exprAt d (.mk (.bitVec text) s) w).run a = .ok (v,z))
    (source : ConstantSource (BodyLayout.PathVisit.home q key item) s v.ty)
    (layout : RecordedLayout (BodyLayout.PathVisit.home q key item) s τ)
    (scan : BodyLimits.Failure.visit j (BodyLayout.PathVisit.home q key item) n
      (.value (.mk (.bitVec text) s)) = .ok ()) (le : n ≤ m) :
    Ready m Φ Γ (BodyStmt.Picks.constantCx {c with met := mark, tempDepth := depth} key item.valueUnit)
      (.mk (.bitVec text) s) τ := by
  subst c
  obtain ⟨i,raw,_,_,trace⟩ := traceExpr checked
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    have lay : Front.lay q.st Front.layDepth raw.ty = some τ := by
      obtain ⟨src,read,ok,_⟩ := source
      unfold RecordedLayout at layout
      rw [read] at layout
      exact trace.intrinsicLayout.trans ((compatibleLayout ok).symm.trans layout)
    obtain ⟨_,_,bits⟩ := bitRun body
    obtain ⟨_,_,rfl⟩ := bitsLayout lay bits
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le room le)))
      apply readyOfValue (by simp [_root_.Surface.Expr.k])
      exact suffixTerm body lay layout (source.bitsPlain layout site) (suffixDigits scan)

theorem constantMinusSuffix {q : BodyLimits.ScanCx} {depth : Nat} {key item mark j m text p result}
    (same : q.toCx = c)
    (saved : BodyLayout.ValueRecording (BodyLayout.PathVisit.home q key item)
      (.mk (.unary .neg (.mk (.bitVec text) p)) s))
    (source : ConstantSource (BodyLayout.PathVisit.home q key item) s result)
    (layout : RecordedLayout (BodyLayout.PathVisit.home q key item) s τ)
    (scan : BodyLimits.Failure.visit j (BodyLayout.PathVisit.home q key item) n
      (.value (.mk (.unary .neg (.mk (.bitVec text) p)) s)) = .ok ()) (le : n ≤ m) :
    Ready m Φ Γ (BodyStmt.Picks.constantCx {c with met := mark, tempDepth := depth} key item.valueUnit)
      (.mk (.unary .neg (.mk (.bitVec text) p)) s) τ := by
  subst c
  obtain ⟨⟨_,_,rfl⟩,child⟩ := constantMinusRead saved layout
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le room le)))
    exact minusSuffixValue (source.bitsPlain layout site) layout child (minusSuffixDigits scan)

theorem ConstantPairs.source {q : BodyLimits.ScanCx} (pairs : ConstantPairs q x)
    (reg : ConstantRegion q b z x true) (run : (Check.exprAt d x w).run b = .ok (v,z)) :
    ConstantSource q x.sp v.ty := by
  obtain ⟨src,read,ok⟩ := reg.read run
  exact ⟨src,read,ok,fun _ site => pairs (y := x) (fun i => costRoot i x) site read⟩

/-- A collection element is scanned at its expected type. The
literal shortcut may succeed without enough fuel for a value scan. -/
private theorem expectedFrom {q : BodyLimits.ScanCx} {j mark depth}
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (reg : ConstantRegion q b z x true)
    (layout : Front.lay q.st Front.layDepth v.ty = some τ)
    (scan : BodyLimits.Failure.expected j q n x = .ok ())
    (child : ∀ {m}, n = m+1 → BodyLimits.Failure.visit j q m (.value x) = .ok () →
      Ready m Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} x τ) :
    ∃ t, trAt n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} τ x = .ok t := by
  cases imm : BodyLimits.Failure.immediate q x with
  | false =>
    obtain ⟨_,_,rfl,rfl,seen⟩ := BodyRecords.expectedValueStart scan imm
    exact (child rfl seen).2
  | true =>
    cases n with
    | zero =>
      obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (d := j) (c := q) (e := x)
      rw [bad] at scan
      contradiction
    | succ n =>
      obtain ⟨lit,fits⟩ := immediateBits scan imm (reg.resultLayout run layout)
      exact lit.argument fits

theorem ComponentReplay.expected {q : BodyLimits.ScanCx} {j mark depth}
    (child : ComponentReplay q Φ Γ x) (run : (Check.exprAt d x w).run b = .ok (v,z))
    (good : Index.Good (Index.extent b) w) (reg : ConstantRegion q b z x true)
    (pairs : ConstantPairs q x) (layout : Front.lay q.st Front.layDepth v.ty = some τ)
    (scan : BodyLimits.Failure.expected j q n x = .ok ()) :
    ∃ t, trAt n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} τ x = .ok t := by
  apply expectedFrom run reg layout scan
  intro m _ seen
  exact child run good reg pairs layout seen

/-- The duplicate-key guard translates the value with a fresh
temporary. Its scan, checker state and column layout do not change. -/
theorem MapCell.expected {q : BodyLimits.ScanCx} {ty j mark depth}
    (cell : MapCell q d x ty) (child : ComponentReplay q Φ Γ x)
    (layout : Front.lay q.st Front.layDepth ty = some τ)
    (scan : BodyLimits.Failure.expected j q n x = .ok ()) :
    ∃ t, trAt n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      τ x = .ok t := by
  obtain ⟨_,_,_,_,run,good,reg,pairs,eq⟩ := cell
  exact child.expected run good reg pairs ((eq _ _).trans layout) scan

/-- Restore source order for translation. Only the source index
determines fuel, even if a later component supplied the seed. A set
of bit vectors can also replay the list with one extra step. -/
theorem ConstantRegion.collectionList {q : BodyLimits.ScanCx} {kind xs ty j mark m depth}
    (reg : ConstantRegion q b z (.mk kind s) false)
    (pairs : ConstantPairs q (.mk kind s))
    (shape : kind = .seq xs ∨ kind = .set xs)
    (plan : Schedule d xs b ty z w) (hint : Index.Good (Index.extent b) w)
    (layout : Front.lay q.st Front.layDepth ty = some τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk kind s)) = .ok ())
    (children : ∀ e ∈ xs, ComponentReplay q Φ Γ e) (room : valueBudget q n s ≤ m) :
    ∃ ts, trListAt m Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} τ xs = .ok ts := by
  have enough : xs.length < valueBudget q n s := by
    apply Nat.lt_of_not_ge
    intro short
    rcases shape with rfl | rfl
    · exact (CollectionLiteral.Issue.spent (a := .values .seq xs) short).rejects (d := j) scan
    · exact (CollectionLiteral.Issue.spent (a := .values .set xs) short).rejects (d := j) scan
  apply listAtOfIndices (Nat.lt_of_lt_of_le enough room)
  intro i index
  have lt := List.mem_range.mp index
  have mem : xs[i]! ∈ xs := by rw [getElem!_pos xs i lt]; exact List.getElem_mem lt
  have row : (xs[i]!,i) ∈ xs.zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem lt,getElem!_pos xs i lt]
  have form : Elements kind xs := by rcases shape with rfl | rfl <;> constructor
  have seen : BodyLimits.Failure.expected j q (valueBudget q n s - 1 - i) xs[i]! = .ok () := by
    rcases shape with rfl | rfl
    · exact (CollectionLiteral.Entry.item (shape := .seq) row).passes (d := j) scan
    · exact (CollectionLiteral.Entry.item (shape := .set) row).passes (d := j) scan
  obtain ⟨_,_,_,_,run,good,child,eq⟩ := reg.collectionItem form plan hint mem
  obtain ⟨t,term⟩ := ComponentReplay.expected (mark := mark) (depth := depth) (children _ mem) run good child
    (pairs.element form mem) ((eq _ _).trans layout) seen
  exact ⟨t,Fuel.atType (by omega) term⟩

/-- A value scan pays for a possible conversion. A caller that
already installed the marker has one additional step available.
Use the actual recorded source for the fresh conversion. -/
theorem ConstantSource.value {q : BodyLimits.ScanCx} {kind j mark result depth}
    (source : ConstantSource q s result) (read : RecordedLayout q s τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk kind s)) = .ok ())
    (raw : ∀ k next, valueBudget q n s ≤ k →
      (q.wantAtRec q.unit s = none ∨ next = some (q.unit,s.lo,s.hi)) →
      ∃ t, tr (k+1) Φ Γ {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
        (.mk kind s) = .ok ⟨τ,t⟩) :
    ∃ t, tr n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      (.mk kind s) = .ok ⟨τ,t⟩ := by
  obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
  change BodyLimits.Failure.charge q s < n at room
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases want : q.wantAtRec q.unit s with
  | none => exact raw k mark (by unfold valueBudget; omega) (.inl want)
  | some dst =>
    by_cases same : mark = some (q.unit,s.lo,s.hi)
    · exact raw k mark (by unfold valueBudget; omega) (.inr same)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show k ≠ 0 by simp [BodyLimits.Failure.charge,want] at room; omega)
    have inner := raw m _ (by simp [valueBudget,BodyLimits.Failure.charge,want]) (.inr rfl)
    obtain ⟨src,stored,ok,pair⟩ := source
    unfold RecordedLayout at read
    rw [stored] at read
    have dest := (compatibleLayout (pair dst site want).compatible).symm.trans read
    let cx := {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
    have parts : BodyRecords.PartsAt cx 64 src dst τ :=
      BodyRecords.PartsAt.ofSite (sc := q.toCx) (c := cx) (s := s) site stored want dest
    exact parts.convert stored want dest (by simpa [cx] using same) inner

/-- A context-dependent empty literal may precede its seed. The
scanner enforces both the spare list step and the recorded layout,
including the map interpretation of empty braces. -/
theorem ComponentReplay.emptyCollection {q : BodyLimits.ScanCx} {kind}
    (shape : kind = .seq [] ∨ kind = .set []) : ComponentReplay q Φ Γ (.mk kind s) := by
  intro d b w v z τ j n mark depth run _ reg pairs layout scan
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    have read := reg.resultLayout run layout
    obtain ⟨ty,stored,_⟩ := reg.read run
    have typed : BodyLimits.typed q s = some ty := stored
    have lay : Front.lay q.st Front.layDepth ty = some τ := by
      unfold RecordedLayout at read
      rw [stored] at read
      exact read
    have header (a : CollectionLiteral) (seq : Bool) (form : a.kind = kind)
        (empty : a.requiresType = some seq) :
        0 < valueBudget q n s ∧
        (match seq, some τ with
         | true, some (.seq _) | false, some (.set _) | false, some (.map ..) => true
         | _, _ => false) = true := by
      rw [← form] at scan
      have room : a.count < valueBudget q n s := Nat.lt_of_not_ge fun h =>
        (CollectionLiteral.Issue.spent (a := a) h).rejects (d := j) scan
      have fits : CollectionLiteral.fits seq q ty = true := by
        cases test : CollectionLiteral.fits seq q ty with
        | true => rfl
        | false => exact ((CollectionLiteral.Issue.wrongType (a := a)
            empty typed test).rejects (d := j) scan).elim
      unfold CollectionLiteral.fits at fits
      rw [lay] at fits
      exact ⟨by omega,by cases seq <;> cases τ <;> exact fits⟩
    have value : ∃ t, tr n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
        (.mk kind s) = .ok ⟨τ,t⟩ := by
      apply ConstantSource.value (pairs.source reg run) read scan
      intro k next enough skip
      change valueBudget q n s ≤ k at enough
      let cx := {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
      have hit : cx.tyAt s = .ok τ := collectionRead (cx := cx) read
      change ∃ t, tr (k+1) Φ Γ cx _ = .ok ⟨τ,t⟩
      have forms : 0 < valueBudget q n s ∧
          ((kind = .seq [] ∧ ∃ t, τ = .seq t) ∨
           (kind = .set [] ∧ ((∃ t, τ = .set t) ∨ ∃ k v, τ = .map k v))) := by
        rcases shape with rfl | rfl
        · obtain ⟨room,ok⟩ := header (.values .seq []) true rfl rfl
          refine ⟨room,.inl ⟨rfl,?_⟩⟩
          cases τ <;> first | contradiction | exact ⟨_,rfl⟩
        · obtain ⟨room,ok⟩ := header (.values .set []) false rfl rfl
          refine ⟨room,.inr ⟨rfl,?_⟩⟩
          cases τ <;> first | contradiction | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,_,rfl⟩
      obtain ⟨room,forms⟩ := forms
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [tr.eq_def]
      simp only [_root_.Surface.Expr.sp]
      cases want : cx.wantAtRec cx.unit s with
      | none =>
        rcases forms with ⟨rfl,_,rfl⟩ | ⟨rfl,⟨_,rfl⟩ | ⟨_,_,rfl⟩⟩ <;>
          simp only [hit,Bind.bind,Except.bind,Pure.pure,Except.pure,trListAt] <;> exact ⟨_,rfl⟩
      | some dst =>
        have off : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by
          change cx.wantAtRec cx.unit s = none ∨ next = some (cx.unit,s.lo,s.hi) at skip
          rw [show cx.met = _ from skip.resolve_left (by simp [want])]
          simp
        rcases forms with ⟨rfl,_,rfl⟩ | ⟨rfl,⟨_,rfl⟩ | ⟨_,_,rfl⟩⟩ <;>
          simp only [off,Bool.false_eq_true,↓reduceIte,hit,Bind.bind,Except.bind,Pure.pure,
            Except.pure,trListAt] <;> exact ⟨_,rfl⟩
    rcases shape with rfl | rfl
    · exact readyOfValue (by simp [_root_.Surface.Expr.k]) value
    exact setReady value (fun _ _ _ ne => (ne rfl).elim)

/-- Nonempty sequences and sets both use the inferred element layout.
Only a set of bit vectors also needs the direct list path in trAt. -/
theorem ComponentReplay.collection {q : BodyLimits.ScanCx} {kind x xs}
    (shape : kind = .seq (x :: xs) ∨ kind = .set (x :: xs))
    (children : ∀ e ∈ x :: xs, ComponentReplay q Φ Γ e) :
    ComponentReplay q Φ Γ (.mk kind s) := by
  intro d b w v z τ j n mark depth run good reg pairs layout scan
  obtain ⟨i,raw,mid,_,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      have intrinsic := trace.intrinsicLayout.trans layout
      have plan : ∃ k ty hint σ, Schedule k (x :: xs) b ty mid hint ∧
          Index.Good (Index.extent b) hint ∧ Front.lay q.st Front.layDepth ty = some σ ∧
          ((kind = .seq (x :: xs) ∧ τ = .seq σ) ∨ (kind = .set (x :: xs) ∧ τ = .set σ)) := by
        rcases shape with rfl | rfl
        · obtain ⟨_,_,_,ty,steps⟩ := seqRun body
          rw [ty] at intrinsic
          obtain ⟨_,rfl,elem⟩ := seqLayout intrinsic
          exact ⟨_,_,_,_,steps,seqIndices good,elem,.inl ⟨rfl,rfl⟩⟩
        · obtain ⟨_,_,_,ty,steps⟩ := setRun body
          rw [ty] at intrinsic
          obtain ⟨_,rfl,elem⟩ := setLayout intrinsic
          exact ⟨_,_,_,_,steps,setIndices good,elem,.inr ⟨rfl,rfl⟩⟩
      obtain ⟨_,_,_,σ,steps,hint,elem,forms⟩ := plan
      have lists := fun next m => (reg.body trace).collectionList (mark := next) (depth := depth) (m := m)
        pairs shape steps hint elem scan children
      have read := reg.resultLayout run layout
      have value : ∃ t, tr n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
          (.mk kind s) = .ok ⟨τ,t⟩ := by
        apply ConstantSource.value (pairs.source reg run) read scan
        intro k next enough skip
        let cx := {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
        have hit : cx.tyAt s = .ok τ := collectionRead (cx := cx) read
        obtain ⟨_,translated⟩ := lists next k enough
        change trListAt k Φ Γ cx σ _ = _ at translated
        change ∃ t, tr (k+1) Φ Γ cx _ = .ok ⟨τ,t⟩
        rw [tr.eq_def]
        simp only [_root_.Surface.Expr.sp]
        cases want : cx.wantAtRec cx.unit s with
        | none =>
          rcases forms with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
            simp only [hit,Bind.bind,Except.bind,Pure.pure,Except.pure,translated] <;> exact ⟨_,rfl⟩
        | some dst =>
          have off : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by
            change cx.wantAtRec cx.unit s = none ∨ next = some (cx.unit,s.lo,s.hi) at skip
            rw [show cx.met = _ from skip.resolve_left (by simp [want])]
            simp
          rcases forms with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
            simp only [off,Bool.false_eq_true,↓reduceIte,hit,Bind.bind,Except.bind,Pure.pure,
              Except.pure,translated] <;> exact ⟨_,rfl⟩
      rcases forms with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact readyOfValue (by simp [_root_.Surface.Expr.k]) value
      apply setReady value
      intro sign width eq _
      cases eq
      exact lists mark n (by unfold valueBudget; omega)

/-- Scan each column at the row's source index. The translator
chooses whether to guard a value from the actual partial map. -/
theorem ConstantRegion.mapEntries {q : BodyLimits.ScanCx} {ps kt vt κ υ j mark depth m}
    (reg : ConstantRegion q b z (.mk (.map ps) s) false)
    (pairs : ConstantPairs q (.mk (.map ps) s))
    (rows : Rows d kt vt b ps (mapWants w).1 (mapWants w).2 z)
    (hint : Index.Good (Index.extent b) w)
    (keys : Front.lay q.st Front.layDepth kt = some κ)
    (vals : Front.lay q.st Front.layDepth vt = some υ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.map ps) s)) = .ok ())
    (children : ∀ e ∈ entries ps, ∀ Δ, ComponentReplay q Φ Δ e)
    (room : valueBudget q n s ≤ m) :
    ∃ t, trEntries m Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      κ υ ps (Tm.mapEmpty κ υ) = .ok t := by
  have enough : ps.length < valueBudget q n s := Nat.lt_of_not_ge fun short =>
    (CollectionLiteral.Issue.spent (a := .pairs ps) short).rejects (d := j) scan
  apply BodyQuant.entries (Nat.lt_of_lt_of_le enough room)
  intro pre k y rest acc split _
  have mem : (k,y) ∈ ps := by rw [split]; simp
  have row : ((k,y),pre.length) ∈ ps.zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [split]
    simp
  have left : k ∈ entries ps := List.mem_flatMap.mpr ⟨_,mem,by simp⟩
  have right : y ∈ entries ps := List.mem_flatMap.mpr ⟨_,mem,by simp⟩
  obtain ⟨key,value⟩ := reg.mapRow pairs rows hint mem
  obtain ⟨term,hit⟩ := key.expected (mark := mark) (depth := depth) (children _ left Γ)
    keys ((CollectionLiteral.Entry.key row).passes (d := j) scan)
  have le : valueBudget q n s - 1 - pre.length ≤ m - 1 - pre.length := by omega
  refine ⟨term,Fuel.atType le hit,?_⟩
  have rhs (Δ : TyEnv) (level : Nat) := value.expected (mark := mark) (depth := level)
    (children _ right Δ) vals ((CollectionLiteral.Entry.value row).passes (d := j) scan)
  unfold BodyQuant.EntryValue
  split
  · obtain ⟨_,out⟩ := rhs Γ depth
    exact ⟨_,Fuel.atType le out⟩
  · let cx := {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
    obtain ⟨_,out⟩ := rhs (Γ.extend (cx.temp "entry") (.pair (.map κ υ) κ)) (depth+1)
    exact ⟨_,Fuel.atType le out⟩

/-- Replay of explicit map syntax proves translation success only.
It does not assert that evaluation succeeds on duplicate keys. -/
theorem ComponentReplay.map {q : BodyLimits.ScanCx} {ps}
    (children : ∀ e ∈ entries ps, ∀ Δ, ComponentReplay q Φ Δ e) :
    ComponentReplay q Φ Γ (.mk (.map ps) s) := by
  intro d b w v z τ j n mark depth run good reg pairs layout scan
  obtain ⟨i,raw,mid,_,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      have intrinsic := trace.intrinsicLayout.trans layout
      obtain ⟨_,_,ty,rows⟩ := mapRun body
      rw [ty] at intrinsic
      obtain ⟨κ,υ,rfl,keys,vals⟩ := mapLayout intrinsic
      have read := reg.resultLayout run layout
      apply readyOfValue (by simp [_root_.Surface.Expr.k])
      apply ConstantSource.value (pairs.source reg run) read scan
      intro k next enough skip
      let cx := {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
      have hit : cx.tyAt s = .ok (.map κ υ) := collectionRead (cx := cx) read
      obtain ⟨_,translated⟩ := (reg.body trace).mapEntries (Γ := Γ) (mark := next)
        (depth := depth) pairs rows good keys vals scan children enough
      change trEntries k Φ Γ cx κ υ ps _ = _ at translated
      change ∃ t, tr (k+1) Φ Γ cx _ = .ok ⟨.map κ υ,t⟩
      rw [tr.eq_def]
      simp only [_root_.Surface.Expr.sp]
      cases want : cx.wantAtRec cx.unit s with
      | none =>
        simp only [hit,Bind.bind,Except.bind,translated]
        exact ⟨_,rfl⟩
      | some dst =>
        have off : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by
          change cx.wantAtRec cx.unit s = none ∨ next = some (cx.unit,s.lo,s.hi) at skip
          rw [show cx.met = _ from skip.resolve_left (by simp [want])]
          simp
        simp only [off,Bool.false_eq_true,↓reduceIte,hit,Bind.bind,Except.bind,translated]
        exact ⟨_,rfl⟩

/-- Checker order fixes both hints. For indexing the domain comes from
the checked container and the intrinsic result, before any conversion. -/
inductive OrderedHints (l r : SExpr) (out base : Check.Ty) :
    SExpr → Option Check.Ty → Option Check.Ty → Prop where
  | range {s closed} : OrderedHints l r out base (.mk (.range l r closed) s) (some .int) (some .int)
  | index {s key} (dom : Domain out base key) :
      OrderedHints l r out base (.mk (.index l r) s) none (some key)

/-- Keep the result computation separate from the two operand runs.
The pair may have changed the operand values at the join. Its output
state is exactly the input to the binary operation. -/
inductive BinaryResult (d : Nat) (b : St) (w : Option Check.Ty) (v : V) (z : St)
    (l r : SExpr) (i : Nat) (mid : St) : SExpr → Prop where
  | checked {op s raw a p y} (levels : d = i+6) (kind : UsesPair op l w)
      (trace : Trace (i+4) b (.mk (.binary op l r) s) w raw a v z)
      (pair : (Check.pairAt (i+1) l r).run b = .ok ((p,y),mid))
      (post : (Check.binaryValuesAt (i+1) op p y s).run mid = .ok (raw,a)) :
      BinaryResult d b w v z l r i mid (.mk (.binary op l r) s)

/-- The final owner comes from the whole expression. Transport a
cache entry from the pair exit through both subsequent computations. -/
theorem BinaryResult.interval {l r i mid}
    (result : BinaryResult d b w v z l r i mid x) :
    BodyLayout.Operand.Pair l r x ∧ Pass.Progress true mid z ∧
    BodyLayout.PathVisit.owner z = BodyLayout.PathVisit.owner b ∧
    (∀ {name ty}, ConstantCache.Has name ty mid → ConstantCache.Has name ty z) := by
  cases result with
  | @checked op pos raw a p arg _ _ trace _ post =>
    have full := trace.continuation.choose_spec.2.2
    have run : BodyLayout.ValueRun (i+4) b (.mk (.binary op l r) pos) w z := ⟨v,.inl full⟩
    have later := (run.afterBody trace.body).1
    have combine := ((Pass.step (i+1)).binaryValuesAt _ _ _ _).progress (b := true) post
    refine ⟨.binary,combine.trans later,BodyLayout.PathVisit.exprOwner full,?_⟩
    intro name ty hit
    exact ConstantCache.throughResult trace
      ((ConstantCache.step name ty (i+1)).binaryValuesAt _ _ _ _ hit post)

theorem OrderedHints.pair {l r out base parent wl wr}
    (form : OrderedHints l r out base parent wl wr) : BodyLayout.Operand.Pair l r parent := by
  cases form with
  | range => exact .range
  | index => exact .index

/-- Keep the source pair fixed while indexing the two visits by
checker order. The first result determines the possible second hint. -/
inductive PairPlan (d : Nat) (b : St) (parent : SExpr) (w : Option Check.Ty) (v : V) (z : St)
    (l r : SExpr) (i : Nat) (mid : St) (first : V) :
    SExpr → SExpr → Option Check.Ty → Option Check.Ty → Prop where
  | ordered {raw wl wr} (levels : d = i+3) (trace : Trace (i+1) b parent w raw mid v z)
      (form : OrderedHints l r raw.ty first.ty parent wl wr) :
      PairPlan d b parent w v z l r i mid first l r wl wr
  | forward (result : BinaryResult d b w v z l r i mid parent) (order : LeftFirst b l r) :
      PairPlan d b parent w v z l r i mid first l r none (some (Check.siblingTy first.ty))
  | reverse {hint} (result : BinaryResult d b w v z l r i mid parent)
      (order : RightFirst b l r first hint) :
      PairPlan d b parent w v z l r i mid first r l none hint

theorem PairPlan.interval {l r parent i mid first one two h t}
    (plan : PairPlan d b parent w v z l r i mid first one two h t) :
    BodyLayout.Operand.Pair l r parent ∧ Pass.Progress true mid z ∧
    BodyLayout.PathVisit.owner z = BodyLayout.PathVisit.owner b ∧
    (∀ {name ty}, ConstantCache.Has name ty mid → ConstantCache.Has name ty z) := by
  cases plan with
  | ordered _ trace shape =>
    have full := trace.continuation.choose_spec.2.2
    have run : BodyLayout.ValueRun (i+1) b parent w z := ⟨v,.inl full⟩
    exact ⟨shape.pair,(run.afterBody trace.body).1,BodyLayout.PathVisit.exprOwner full,
      fun hit => ConstantCache.throughResult trace hit⟩
  | forward result _ | reverse result _ => exact result.interval

/-- The second operand starts at the first exit. A qualified call can
also restart after its own constructor lookup, keeping the original exit. -/
inductive PairEdge (d : Nat) (b : St) (parent : SExpr) (w : Option Check.Ty) (v : V) (z : St)
    (l r : SExpr) : Nat → St → SExpr → Option Check.Ty → V → St → Prop where
  | first {i mid lv one two h t a rv}
      (plan : PairPlan d b parent w v z l r i mid lv one two h t)
      (lhs : (Check.exprAt i one h).run b = .ok (lv,a))
      (rhs : (Check.exprAt i two t).run a = .ok (rv,mid)) :
      PairEdge d b parent w v z l r i b one h lv a
  | second {i mid lv one two h t a rv}
      (plan : PairPlan d b parent w v z l r i mid lv one two h t)
      (lhs : (Check.exprAt i one h).run b = .ok (lv,a))
      (rhs : (Check.exprAt i two t).run a = .ok (rv,mid)) :
      PairEdge d b parent w v z l r i a two t rv mid
  | beforeInner {i mid lv a rv}
      (result : BinaryResult d b w v z l r i mid parent) (order : LeftFirst b l r)
      (lhs : (Check.exprAt i l none).run b = .ok (lv,a))
      (inner : (Check.exprInnerAt (i-1) r (some (Check.siblingTy lv.ty))).run a = .ok (rv,mid)) :
      PairEdge d b parent w v z l r i b l none lv a
  | inner {i mid lv a rv hint}
      (result : BinaryResult d b w v z l r i mid parent) (order : LeftFirst b l r)
      (lhs : (Check.exprAt i l none).run b = .ok (lv,a))
      (inner : (Check.exprInnerAt (i-1) r (some (Check.siblingTy lv.ty))).run a = .ok (rv,mid))
      (checked : hint = some (Check.siblingTy lv.ty) ∨
        ((hint = none ∨ hint = some rv.ty) ∧ (Check.exprAt i r hint).run a = .ok (rv,mid))) :
      PairEdge d b parent w v z l r i a r hint rv mid

  | afterAlias {i mid lv a rv p sp args pos hit next}
      (result : BinaryResult d b w v z l r i mid parent) (order : LeftFirst b l r)
      (lhs : (Check.exprAt i l none).run b = .ok (lv,a))
      (inner : (Check.exprInnerAt (i-1) r (some (Check.siblingTy lv.ty))).run a = .ok (rv,mid))
      (call : r = .mk (.call (.mk (.path p) sp) args) pos)
      (pick : (Check.resolveCtorAt (i-4) p none).run a = .ok (hit,next))
      (checked : (Check.exprAt i r (some rv.ty)).run next = .ok (rv,mid)) :
      PairEdge d b parent w v z l r i next r (some rv.ty) rv mid

theorem PairEdge.source {l r parent i hint u}
    (edge : PairEdge d b parent w v z l r i a x hint y u) : x = l ∨ x = r := by
  cases edge with
  | first plan _ _ | second plan _ _ => cases plan <;> simp
  | beforeInner => exact .inl rfl
  | inner | afterAlias => exact .inr rfl

/-- Transport the lookup through later checker effects, but charge
the occurrence on the original source side in either visit order. -/
theorem PairEdge.interval {l r parent i hint u}
    (edge : PairEdge d b parent w v z l r i a x hint y u) :
    a.body = b.body ∧ Pass.Progress true b a ∧ Pass.Progress true u z ∧
    BodyLayout.PathVisit.owner z = BodyLayout.PathVisit.owner u ∧
    (∀ {name ty}, ConstantCache.Has name ty u → ConstantCache.Has name ty z) ∧
    ∀ {pos}, (∀ n, ByRole.Cost pos (BodyLimits.Occurrence.visit n (.expr x)) 1 .resolution) →
      ∀ n, ByRole.Cost pos (BodyLimits.Occurrence.visit n (.expr parent)) 1 .resolution := by
  have cost (pair : BodyLayout.Operand.Pair l r parent) {pos}
      (paid : ∀ n, ByRole.Cost pos (BodyLimits.Occurrence.visit n (.expr x)) 1 .resolution) :
      ∀ n, ByRole.Cost pos (BodyLimits.Occurrence.visit n (.expr parent)) 1 .resolution := by
    intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n =>
      rw [pair.walks]
      refine ByRole.Cost.seq (i := 0) (j := 1) ByRole.growsAdd ?_
      rcases edge.source with rfl | rfl
      · exact ByRole.Cost.seq (j := 0) (paid n) ByRole.growsVisit
      · exact ByRole.Cost.seq (i := 0) ByRole.growsVisit (paid n)
  cases edge with
  | first plan lhs rhs =>
    obtain ⟨shape,later,owner,keep⟩ := plan.interval
    have tail := ((Pass.step i).exprAt _ _).progress (b := true) rhs
    exact ⟨rfl,.refl _,tail.trans later,owner.trans (BodyLayout.PathVisit.exprOwner lhs).symm,
      fun hit => keep (ConstantCache.expression rhs hit),cost shape⟩
  | second plan lhs rhs =>
    obtain ⟨shape,later,owner,keep⟩ := plan.interval
    have same := (BodyLayout.PathVisit.exprOwner rhs).trans (BodyLayout.PathVisit.exprOwner lhs)
    exact ⟨(exprPreserves lhs).1,((Pass.step i).exprAt _ _).progress lhs,
      later,owner.trans same.symm,keep,cost shape⟩
  | beforeInner result _ lhs inner =>
    obtain ⟨shape,later,owner,keep⟩ := result.interval
    have tail := ((Pass.step (i-1)).exprInnerAt _ _).progress (b := true) inner
    refine ⟨rfl,.refl _,tail.trans later,owner.trans (BodyLayout.PathVisit.exprOwner lhs).symm,
      ?_,cost shape⟩
    intro name ty hit
    exact keep ((ConstantCache.step name ty (i-1)).exprInnerAt _ _ hit inner)
  | inner result _ lhs inner _ =>
    obtain ⟨shape,later,owner,keep⟩ := result.interval
    obtain ⟨_,_,_,rfl,_⟩ := traceExpr lhs
    have run : BodyLayout.ValueRun _ _ _ _ _ := ⟨_,.inr inner⟩
    have same := run.progressOwner.2.trans (BodyLayout.PathVisit.exprOwner lhs)
    exact ⟨(exprPreserves lhs).1,((Pass.step _).exprAt _ _).progress lhs,
      later,owner.trans same.symm,keep,cost shape⟩

  | afterAlias result _ lhs inner _ pick _ =>
    obtain ⟨shape,later,owner,keep⟩ := result.interval
    obtain ⟨_,_,_,rfl,_⟩ := traceExpr lhs
    have run : BodyLayout.ValueRun _ _ _ _ _ := ⟨_,.inr inner⟩
    have same := run.progressOwner.2.trans (BodyLayout.PathVisit.exprOwner lhs)
    have first := ((Pass.step _).exprAt _ _).progress (b := true) lhs
    have lookup := ((Pass.step _).resolveCtorAt _ _).progress (b := true) pick
    exact ⟨(BodyRecords.resolverScope pick).1.trans (exprPreserves lhs).1,
      first.trans lookup,later,owner.trans same.symm,keep,cost shape⟩

def PairChildren (q : BodyLimits.ScanCx) (Φ : FnTyEnv) (Γ : TyEnv)
    (d : Nat) (b : St) (parent : SExpr) (w : Option Check.Ty) (v : V) (z : St)
    (l r : SExpr) (n depth : Nat) : Prop :=
  ∀ {i a x hint y u σ j m mark}, PairEdge d b parent w v z l r i a x hint y u → m < n →
    (Check.exprAt i x hint).run a = .ok (y,u) →
    Index.Good (Index.extent a) hint → ConstantRegion q a u x true → ConstantPairs q x →
    Front.lay q.st Front.layDepth y.ty = some σ →
    BodyLimits.Failure.visit j q m (.value x) = .ok () →
    Ready m Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} x σ

theorem PairChildren.expected {q : BodyLimits.ScanCx} {l r parent j mark depth i hint u}
    (child : PairChildren q Φ Γ d b parent w v z l r n depth)
    (edge : PairEdge d b parent w v z l r i a x hint y u)
    (run : (Check.exprAt i x hint).run a = .ok (y,u))
    (good : Index.Good (Index.extent a) hint)
    (reg : ConstantRegion q a u x true) (pairs : ConstantPairs q x)
    (layout : Front.lay q.st Front.layDepth y.ty = some τ)
    (scan : BodyLimits.Failure.expected j q (valueBudget q n s) x = .ok ()) :
    ∃ t, trAt (valueBudget q n s) Φ Γ
      {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} τ x = .ok t := by
  apply expectedFrom run reg layout scan
  intro m spent seen
  exact child edge (by unfold valueBudget at spent; omega) run good reg pairs layout seen

/-- One operand in source order, with its own checker interval and
the edge back to the parent job. Keep the result indexed so its
scalar type can be recovered even when the pair join erased it. -/
def PairInput (q : BodyLimits.ScanCx) (d : Nat) (b : St) (parent : SExpr)
    (w : Option Check.Ty) (v : V) (z : St) (l r : SExpr) (i : Nat) (x : SExpr) (y : V) : Prop :=
  ∃ a hint u, PairEdge d b parent w v z l r i a x hint y u ∧
    (Check.exprAt i x hint).run a = .ok (y,u) ∧ Index.Good (Index.extent a) hint ∧
    ConstantRegion q a u x true

theorem PairRuns.inputs {q : BodyLimits.ScanCx} {l r i mid lv rv op}
    (runs : PairRuns i b l r lv rv mid)
    (result : BinaryResult d b w v z l r i mid (.mk (.binary op l r) s))
    (reg : ConstantRegion q b mid (.mk (.binary op l r) s) false) :
    PairInput q d b (.mk (.binary op l r) s) w v z l r i l lv ∧
    PairInput q d b (.mk (.binary op l r) s) w v z l r i r rv := by
  cases runs with
  | left order lhs rhs =>
    have good := (PairPosition.sibling order lhs).indices reg.slots.valid
    obtain ⟨one,two⟩ := reg.split .binary (BodyLayout.Operand.interval lhs Index.Good.none)
      (BodyLayout.Operand.interval rhs good.2)
    exact ⟨⟨_,_,_,.first (.forward result order) lhs rhs,lhs,Index.Good.none,one⟩,
      ⟨_,_,_,.second (.forward result order) lhs rhs,rhs,good.2,two⟩⟩
  | right order rhs lhs =>
    have good := (PairPosition.inferred order rhs).indices reg.slots.valid
    obtain ⟨one,two⟩ := reg.reverse .binary (BodyLayout.Operand.interval rhs Index.Good.none)
      (BodyLayout.Operand.interval lhs good.2)
    exact ⟨⟨_,_,_,.second (.reverse result order) rhs lhs,lhs,good.2,one⟩,
      ⟨_,_,_,.first (.reverse result order) rhs lhs,rhs,Index.Good.none,two⟩⟩

/-- The binary translator reserves two levels before expected-type
translation. An immediate literal may spend the last level directly. -/
theorem PairInput.expected {q : BodyLimits.ScanCx} {l r parent i j k mark depth}
    (operand : PairInput q d b parent w v z l r i x y)
    (child : PairChildren q Φ Γ d b parent w v z l r (k+3) depth)
    (pairs : ConstantPairs q x) (layout : Front.lay q.st Front.layDepth y.ty = some τ)
    (scan : BodyLimits.Failure.expected j q (k+1) x = .ok ()) :
    ∃ t, trAt (k+1) Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      τ x = .ok t := by
  obtain ⟨_,_,_,edge,run,good,reg⟩ := operand
  apply expectedFrom run reg layout scan
  intro m spent seen
  exact child edge (by omega) run good reg pairs layout seen

def PairStep (q : BodyLimits.ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (l r parent : SExpr) : Prop :=
  ∀ {d b w v z τ j n mark depth}, (Check.exprAt d parent w).run b = .ok (v,z) →
    Index.Good (Index.extent b) w → ConstantRegion q b z parent true → ConstantPairs q parent →
    Front.lay q.st Front.layDepth v.ty = some τ →
    BodyLimits.Failure.visit j q n (.value parent) = .ok () →
    PairChildren q Φ Γ d b parent w v z l r n depth →
    Ready n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} parent τ

theorem PairStep.tree {q : BodyLimits.ScanCx} {l r parent}
    (step : PairStep q Φ Γ l r parent) (lhs : ComponentReplay q Φ Γ l)
    (rhs : ComponentReplay q Φ Γ r) : ComponentReplay q Φ Γ parent := by
  intro d b w v z τ j n mark depth run good reg pairs layout scan
  apply step run good reg pairs layout scan
  intro i a x hint y u σ k m next edge _ check ok region inner ty seen
  rcases edge.source with rfl | rfl
  · exact lhs check ok region inner ty seen
  · exact rhs check ok region inner ty seen

theorem PairInput.scalarOperand {q : BodyLimits.ScanCx} {l r parent i t}
    (operand : PairInput q d b parent w v z l r i x y) (ty : scalar y.ty = some t) :
    ScalarOperand q x t := by
  obtain ⟨_,_,_,_,check,good,reg⟩ := operand
  exact ⟨_,_,_,_,_,check,good,reg,ty⟩

/-- Equality can request an ordinary value on the left. Use exactly
the branch selected by the scanner, with no extra expected-type step. -/
theorem PairInput.argument {q : BodyLimits.ScanCx} {l r parent i j k mark depth atType}
    (operand : PairInput q d b parent w v z l r i x y)
    (child : PairChildren q Φ Γ d b parent w v z l r (k+3) depth)
    (pairs : ConstantPairs q x) (layout : Front.lay q.st Front.layDepth y.ty = some τ)
    (scan : (BodyLayout.ValueOperands.input q atType (k+1) x).run j = .ok ()) :
    ComparisonArgument atType (k+1) Φ Γ
      {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} x τ := by
  cases atType with
  | true => exact operand.expected child pairs layout scan
  | false =>
    obtain ⟨_,_,_,edge,run,good,reg⟩ := operand
    exact (child (mark := mark) (j := j) (m := k+1) edge (by omega) run good reg pairs layout scan).1

theorem PairInput.compare {q : BodyLimits.ScanCx} {l r i op lv rv t j mark depth}
    (kind : NumericComparison op)
    (one : PairInput q d b (.mk (.binary op l r) s) w v z l r i l lv)
    (two : PairInput q d b (.mk (.binary op l r) s) w v z l r i r rv)
    (lt : scalar lv.ty = some t) (rt : scalar rv.ty = some t)
    (read : RecordedLayout q s .bool)
    (pairs : ConstantPairs q (.mk (.binary op l r) s))
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.binary op l r) s)) = .ok ())
    (child : PairChildren q Φ Γ d b (.mk (.binary op l r) s) w v z l r n depth) :
    Ready n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      (.mk (.binary op l r) s) .bool := by
  have plain := pairs.plain .boolean read (BodyLimits.Failure.valueSite scan).1
  obtain ⟨k,rfl,ls,rs⟩ := kind.scan plain scan
  obtain ⟨σ,lay⟩ := (two.scalarOperand rt).layout (BodyStmt.expectedSite rs)
  have rl := ((one.scalarOperand lt).number lay).2
  have rr := ((two.scalarOperand rt).number lay).2
  obtain ⟨lp,rp⟩ := pairs.split .binary
  have lhs := one.argument (mark := mark) child lp ((scalarLayout lt _).trans lay) ls
  obtain ⟨_,rhs⟩ := two.expected (mark := mark) child rp ((scalarLayout rt _).trans lay) rs
  let cx := {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  exact NumericComparison.term (cx := cx) kind plain ⟨_,lt⟩ lay rl rr (comparisonWidth q l r) lhs rhs

/-- At equal layouts the translation branch depends only on the
recorded bit width. In particular a non-scalar type can have a
bit-vector layout. Keep both source reads when choosing the branch. -/
theorem PairInput.equality {q : BodyLimits.ScanCx} {l r i op lv rv j mark depth}
    (kind : EqualityOp op)
    (one : PairInput q d b (.mk (.binary op l r) s) w v z l r i l lv)
    (two : PairInput q d b (.mk (.binary op l r) s) w v z l r i r rv)
    (same : LayoutEq lv.ty rv.ty)
    (read : RecordedLayout q s .bool)
    (pairs : ConstantPairs q (.mk (.binary op l r) s))
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.binary op l r) s)) = .ok ())
    (child : PairChildren q Φ Γ d b (.mk (.binary op l r) s) w v z l r n depth) :
    Ready n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      (.mk (.binary op l r) s) .bool := by
  have plain : q.wantAtRec q.unit s = none :=
    pairs.plain .boolean read (BodyLimits.Failure.valueSite scan).1
  obtain ⟨k,rfl,ls,rs⟩ := NumericComparison.scan (.inr (.inl kind)) plain scan
  obtain ⟨lp,rp⟩ := pairs.split .binary
  have check := two
  obtain ⟨_,_,_,_,right,_,rr⟩ := check
  obtain ⟨_,hit,ok⟩ := rr.read right
  obtain ⟨σ,lay⟩ := siteLayout (BodyStmt.expectedSite rs) hit
  have rightLayout := (compatibleLayout ok).symm.trans lay
  have leftLayout := (same _ _).trans rightLayout
  have lhs := one.argument (mark := mark) child lp leftLayout ls
  obtain ⟨_,rhs⟩ := two.expected (mark := mark) child rp rightLayout rs
  let cx := {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
  change trAt (k+1) Φ Γ cx σ r = _ at rhs
  have noMeet : cx.wantAtRec cx.unit s = none := plain
  have width : BodyLayout.ValueOperands.bits q l r =
      (bvAt cx l.sp <|> bvAt cx r.sp).isSome := comparisonWidth q l r
  rw [width] at lhs
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  change ∃ a, tr (k+3) Φ Γ cx (.mk (.binary op l r) s) = .ok ⟨.bool,a⟩
  cases bits : (bvAt cx l.sp <|> bvAt cx r.sp) with
  | none =>
    rw [bits] at lhs
    obtain ⟨val,left⟩ : ∃ a, tr (k+1) Φ Γ cx l = .ok ⟨σ,a⟩ := by cases kind <;> exact lhs
    change tr (k+1) Φ Γ cx l = .ok ⟨σ,val⟩ at left
    cases kind <;> rw [tr,noMeet,trBinary] <;>
      simp only [bits,left,rhs,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> exact ⟨_,rfl⟩
  | some sw =>
    obtain ⟨sign,width⟩ := sw
    have ty : σ = .bv sign width := by
      obtain ⟨_,_,_,_,left,_,lr⟩ := one
      have rl : RecordedLayout cx l.sp σ := lr.resultLayout left leftLayout
      have rr' : RecordedLayout cx r.sp σ := rr.resultLayout right rightLayout
      unfold RecordedLayout at rl rr'
      rw [bvAt,bvAt,rl,rr'] at bits
      cases σ <;> cases bits <;> rfl
    subst σ
    rw [bits] at lhs
    obtain ⟨val,left⟩ : ∃ a, trAt (k+1) Φ Γ cx (.bv sign width) l = .ok a := by cases kind <;> exact lhs
    change trAt (k+1) Φ Γ cx (.bv sign width) l = .ok val at left
    cases kind <;> rw [tr,noMeet,trBinary] <;>
      simp only [bits,left,rhs,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> exact ⟨_,rfl⟩

/-- A recorded set never uses the immediate bit-vector shortcut.
The expected scan therefore pays for both parts of Compared. -/
theorem PairInput.setCompared {q : BodyLimits.ScanCx} {l r parent i j k mark depth t}
    (operand : PairInput q d b parent w v z l r i x y)
    (child : PairChildren q Φ Γ d b parent w v z l r (k+3) depth)
    (pairs : ConstantPairs q x) (layout : Front.lay q.st Front.layDepth y.ty = some (.set t))
    (scan : BodyLimits.Failure.expected j q (k+1) x = .ok ()) :
    Compared k Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      x (.set t) := by
  obtain ⟨_,_,_,edge,run,good,reg⟩ := operand
  have read := reg.resultLayout run layout
  refine ⟨read,?_⟩
  cases imm : BodyLimits.Failure.immediate q x with
  | true => cases (immediateBits scan imm read).1
  | false =>
    rw [BodyLimits.Failure.expectedSucc,imm] at scan
    exact child (j := j) (m := k) edge (by omega) run good reg pairs layout scan

/-- Inclusion checks the right set in the current environment. Its
left operand is translated with the right set bound one level up. -/
theorem PairInput.subset {q : BodyLimits.ScanCx} {l r i lv rv j mark depth elt}
    (one : PairInput q d b (.mk (.binary .le l r) s) w v z l r i l lv)
    (two : PairInput q d b (.mk (.binary .le l r) s) w v z l r i r rv)
    (same : LayoutEq lv.ty rv.ty) (joined : LayoutEq lv.ty (.set elt))
    (read : RecordedLayout q s .bool)
    (pairs : ConstantPairs q (.mk (.binary .le l r) s))
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.binary .le l r) s)) = .ok ())
    (child : PairChildren q Φ Γ d b (.mk (.binary .le l r) s) w v z l r n depth)
    (under : ∀ t, PairChildren q Φ
      (Γ.extend ({q.toCx with tempDepth := depth}.temp "subsetS") (.set t))
      d b (.mk (.binary .le l r) s) w v z l r n (depth+1)) :
    Ready n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      (.mk (.binary .le l r) s) .bool := by
  have plain : q.wantAtRec q.unit s = none :=
    pairs.plain .boolean read (BodyLimits.Failure.valueSite scan).1
  obtain ⟨k,rfl,ls,rs⟩ := NumericComparison.scan (.inr (.inr rfl)) plain scan
  change BodyLimits.Failure.expected j q (k+1) l = .ok () at ls
  obtain ⟨lp,rp⟩ := pairs.split .binary
  have check := two
  obtain ⟨_,_,_,_,right,_,rr⟩ := check
  obtain ⟨_,hit,ok⟩ := rr.read right
  obtain ⟨σ,lay⟩ := siteLayout (BodyStmt.expectedSite rs) hit
  have rightLayout := (compatibleLayout ok).symm.trans lay
  have leftLayout := (same _ _).trans rightLayout
  obtain ⟨t,rfl,_⟩ := setLayout ((joined _ _).symm.trans leftLayout)
  have lhs := one.setCompared (mark := mark) child lp leftLayout ls
  have rhs := two.setCompared (mark := mark) child rp rightLayout rs
  apply readyOfValue (by simp [_root_.Surface.Expr.k])
  refine subsetBinary plain lhs rhs ?_
  intro u compared
  have rl := lhs.1
  have ru := compared.1
  unfold RecordedLayout at rl ru
  rw [rl] at ru
  cases ru
  exact one.expected (mark := mark) (under t) lp leftLayout ls

/-- The scalar operators share a checked pair and two expected-type
visits. Comparisons return Bool, so recover the common operand layout
from a recorded operand instead of assuming the result layout. -/
theorem ComponentReplay.scalar {q : BodyLimits.ScanCx} {op cmp l r} (kind : ScalarOp op cmp) :
    PairStep q Φ Γ l r (.mk (.binary op l r) s) := by
  intro d b w v z τ j n mark depth run _ reg pairs layout scan child
  obtain ⟨i,raw,a,levels,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨i,t,rfl,out,checked⟩ := scalarRun kind body
      have dispatch : UsesPair op l w := .inl (.inl ⟨_,kind⟩)
      obtain ⟨_,_,mid,pair,post⟩ := dispatch.body body
      obtain ⟨lv,rv,runs,lt,rt⟩ := checked.atExit (pairOrder pair)
      have result : BinaryResult d b w v z l r i mid (.mk (.binary op l r) s) :=
        .checked levels dispatch trace pair post
      obtain ⟨one,two⟩ := runs.inputs result ((reg.body trace).beforeBinary post)
      have rawLayout := trace.intrinsicLayout.trans layout
      cases cmp with
      | true =>
        change raw.ty = .bool at out
        rw [out] at rawLayout
        cases Option.some.inj (show some Ty.bool = some τ from rawLayout)
        exact PairInput.compare (.inl kind) one two lt rt (reg.resultLayout run layout) pairs scan child
      | false =>
        change Check.isBv t = true ∧ raw.ty = t at out
        rw [out.2] at rawLayout
        obtain ⟨sign,width,ty⟩ : ∃ sign width, t = .bv sign width := by
          have bits := out.1
          cases t <;> first | contradiction | exact ⟨_,_,rfl⟩
        obtain ⟨_,_,rfl⟩ := bitsLayout rawLayout ty
        have plain : q.wantAtRec q.unit s = none := pairs.plain .bits
          (reg.resultLayout run layout) (BodyLimits.Failure.valueSite scan).1
        obtain ⟨k,cost,ls,rs⟩ := ConstantNumber.scan (.inr (.inl ⟨_,kind⟩)) scan
        simp [BodyLimits.Failure.charge,plain] at cost
        subst n
        have rl := ((one.scalarOperand lt).number rawLayout).2
        obtain ⟨lp,rp⟩ := pairs.split .binary
        obtain ⟨_,lhs⟩ := one.expected (mark := mark) child lp ((scalarLayout lt _).trans rawLayout) ls
        obtain ⟨_,rhs⟩ := two.expected (mark := mark) child rp ((scalarLayout rt _).trans rawLayout) rs
        let cx := {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
        exact bitwiseAt (c := cx) kind plain rl lhs rhs

/-- Both endpoints have an integer hint. The parent conversion may
consume one step, so replay at the budget left by the scanner before
lifting each endpoint to the actual translation fuel. -/
theorem ComponentReplay.range {q : BodyLimits.ScanCx} {lo hi closed} :
    PairStep q Φ Γ lo hi (.mk (.range lo hi closed) s) := by
  intro d b w v z τ j n mark depth run _ reg pairs layout scan child
  obtain ⟨i,raw,mid,levels,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨ty,base,a,arg,left,right⟩ := intervalRun body
      have plan : PairPlan d b (.mk (.range lo hi closed) s) w v z lo hi i mid base lo hi
          (some .int) (some .int) := .ordered levels trace .range
      have intrinsic := trace.intrinsicLayout.trans layout
      rw [ty] at intrinsic
      obtain rfl := Option.some.inj (show some (Ty.set .int) = some τ from intrinsic)
      have hint (a : St) : Index.Good (Index.extent a) (some Check.Ty.int) :=
        Index.Good.some (Index.Nominal.scalar (by trivial))
      obtain ⟨lr,rr⟩ := (reg.body trace).split .range
        (BodyLayout.Operand.interval left (hint _)) (BodyLayout.Operand.interval right (hint _))
      obtain ⟨lp,rp⟩ := pairs.split .range
      obtain ⟨_,_,_,_,lt⟩ := traceExpr left
      obtain ⟨_,_,_,_,rt⟩ := traceExpr right
      have ls : BodyLimits.Failure.expected j q (valueBudget q n s) lo = .ok () :=
        BodyLayout.ValueOperands.Edge.passes .range .left scan
      have rs : BodyLimits.Failure.expected j q (valueBudget q n s) hi = .ok () :=
        BodyLayout.ValueOperands.Edge.passes .range .right scan
      apply readyOfValue (by simp [_root_.Surface.Expr.k])
      apply ConstantSource.value (pairs.source reg run) (reg.resultLayout run layout) scan
      intro k next enough skip
      obtain ⟨_,l⟩ := child.expected (mark := next) (.first plan left right) left (hint _) lr lp lt.intLayout ls
      obtain ⟨_,r⟩ := child.expected (mark := next) (.second plan left right) right (hint _) rr rp rt.intLayout rs
      let cx := {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
      change ∃ t, tr (k+1) Φ Γ cx _ = .ok ⟨.set .int,t⟩
      rcases skip with plain | same
      · exact ⟨_,interval closed plain (Fuel.atType enough l) (Fuel.atType enough r)⟩
      have off : (cx.met != some (cx.unit,s.lo,s.hi)) = false := by
        change next = some (cx.unit,s.lo,s.hi) at same
        rw [show cx.met = _ from same]
        simp
      have a := Fuel.atType enough l
      have b := Fuel.atType enough r
      change trAt k Φ Γ cx .int lo = _ at a
      change trAt k Φ Γ cx .int hi = _ at b
      rw [tr.eq_def]
      simp only [_root_.Surface.Expr.sp]
      cases cx.wantAtRec cx.unit s <;>
        simp only [off,Bool.false_eq_true,↓reduceIte,a,b] <;> exact ⟨_,rfl⟩

/-- An unhinted base retains its exact type. Projection needs the
tuple components themselves, not just the erased product layout. -/
theorem ConstantRegion.unhinted {q : BodyLimits.ScanCx}
    (reg : ConstantRegion q b z x true) (run : (Check.exprAt d x none).run b = .ok (v,z)) :
    q.tyAtRec q.unit x.sp = some v.ty := by
  have held := reg.slots.keep (.here run) (by simp)
  have active := (((Pass.step d).exprAt _ _).run (b := true) run).record.symm.trans held.active
  obtain ⟨_,hit,_,same⟩ := BodyStmt.TypeWrite.agreement run active held.stable
  rwa [same rfl] at hit

/-- Indexing visits the container directly and the key at its expected
type. Recover the domain from the container's own recorded layout. -/
theorem ComponentReplay.index {q : BodyLimits.ScanCx} {key} :
    PairStep q Φ Γ x key (.mk (.index x key) s) := by
  intro d b w v z τ j n mark depth run _ reg pairs layout scan child
  obtain ⟨i,raw,mid,levels,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨base,a,t,arg,left,dom,right⟩ := indexRun body
      have plan : PairPlan d b (.mk (.index x key) s) w v z x key i mid base x key none (some t) :=
        .ordered levels trace (.index dom)
      have hint := BodyLayout.Operand.indexExpected reg.slots.valid left dom
      obtain ⟨lr,rr⟩ := (reg.body trace).split .index
        (BodyLayout.Operand.interval left Index.Good.none) (BodyLayout.Operand.interval right hint)
      obtain ⟨lp,rp⟩ := pairs.split .index
      have ls : BodyLimits.Failure.visit j q (valueBudget q n s) (.value x) = .ok () :=
        BodyLayout.ValueOperands.Edge.passes (d := j) (child := .job q (valueBudget q n s) (.value x))
          .index (.left (atType := false)) scan
      have rs : BodyLimits.Failure.expected j q (valueBudget q n s) key = .ok () :=
        BodyLayout.ValueOperands.Edge.passes .index (.right (atType := false)) scan
      cases j with
      | zero => rw [BodyLimits.Failure.visit] at ls; contradiction
      | succ j =>
        obtain ⟨σ,lay⟩ := siteLayout (BodyLimits.Failure.valueSite ls).1 (lr.unhinted left)
        obtain ⟨κ,keyLayout,kind⟩ := dom.layout lay (trace.intrinsicLayout.trans layout)
        obtain ⟨_,_,_,_,arg⟩ := traceExpr right
        apply readyOfValue (by simp [_root_.Surface.Expr.k])
        apply ConstantSource.value (pairs.source reg run) (reg.resultLayout run layout) scan
        intro k next enough skip
        have smaller : valueBudget q n s < n := by
          have room := (BodyLimits.Failure.valueSite ls).2
          unfold valueBudget at *
          omega
        obtain ⟨_,baseTerm⟩ := (child (mark := next) (.first plan left right) smaller left Index.Good.none lr lp lay ls).1
        obtain ⟨_,keyTerm⟩ := child.expected (mark := next) (.second plan left right) right hint rr rp
          (arg.expectedLayout.trans keyLayout) rs
        let cx := {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
        have first := BodyQuant.moreValue enough baseTerm
        have last := Fuel.atType enough keyTerm
        change tr k Φ Γ cx x = _ at first
        change trAt k Φ Γ cx κ key = _ at last
        change ∃ t, tr (k+1) Φ Γ cx _ = .ok ⟨τ,t⟩
        have bypass : cx.wantAtRec cx.unit s = none ∨
            ∃ dst, cx.wantAtRec cx.unit s = some dst ∧ (cx.met != some (cx.unit,s.lo,s.hi)) = false :=
          BodyStmt.skipMeeting (c := q.toCx) (s := s) (mark := next) skip
        rcases bypass with plain | ⟨_,hit,off⟩
        · exact indexValue plain kind first last
        rw [tr.eq_def]
        simp only [_root_.Surface.Expr.sp,hit]
        cases kind <;> simp [off,first,last,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- A checked single operand has the parent's input state, no hint,
and three fewer checker levels. Translation uses the child's own
layout, marker and strictly smaller allowance. -/
def SingleChild (q : BodyLimits.ScanCx) (Φ : FnTyEnv) (Γ : TyEnv)
    (x : SExpr) (d : Nat) (b : St) (n depth : Nat) : Prop :=
  ∀ {i v z τ j m mark}, d = i+3 → m < n →
    (Check.exprAt i x none).run b = .ok (v,z) →
    ConstantRegion q b z x true → ConstantPairs q x →
    Front.lay q.st Front.layDepth v.ty = some τ →
    BodyLimits.Failure.visit j q m (.value x) = .ok () →
    Ready m Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} x τ

theorem SingleChild.expected {q : BodyLimits.ScanCx} {j mark depth i}
    (child : SingleChild q Φ Γ x d b n depth) (eq : d = i+3)
    (run : (Check.exprAt i x none).run b = .ok (v,z))
    (reg : ConstantRegion q b z x true) (pairs : ConstantPairs q x)
    (layout : Front.lay q.st Front.layDepth v.ty = some τ)
    (scan : BodyLimits.Failure.expected j q (valueBudget q n s) x = .ok ()) :
    ∃ t, trAt (valueBudget q n s) Φ Γ
      {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} τ x = .ok t := by
  apply expectedFrom run reg layout scan
  intro m spent seen
  exact child eq (by unfold valueBudget at spent; omega) run reg pairs layout seen

def SingleStep (q : BodyLimits.ScanCx) (Φ : FnTyEnv) (Γ : TyEnv) (x parent : SExpr) : Prop :=
  ∀ {d b w v z τ j n mark depth}, (Check.exprAt d parent w).run b = .ok (v,z) →
    Index.Good (Index.extent b) w → ConstantRegion q b z parent true → ConstantPairs q parent →
    Front.lay q.st Front.layDepth v.ty = some τ →
    BodyLimits.Failure.visit j q n (.value parent) = .ok () →
    SingleChild q Φ Γ x d b n depth →
    Ready n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} parent τ

theorem SingleStep.tree {q : BodyLimits.ScanCx} {parent}
    (step : SingleStep q Φ Γ x parent) (child : ComponentReplay q Φ Γ x) :
    ComponentReplay q Φ Γ parent := by
  intro d b w v z τ j n mark depth run good reg pairs layout scan
  apply step run good reg pairs layout scan
  intro i a u σ k m next _ _ check region inner ty seen
  exact child check Index.Good.none region inner ty seen

/-- The base has no checker hint, but translation projects from a
product at the recorded tuple layout. Keep the source component
index even when a singleton tuple erases to its only field. -/
theorem ComponentReplay.component {q : BodyLimits.ScanCx} {idx pos} :
    SingleStep q Φ Γ x (.mk (.component x idx pos) s) := by
  intro d b w v z τ j n mark depth run _ reg pairs layout scan child
  obtain ⟨i,raw,mid,levels,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨base,cs,check,ty,item⟩ := componentRun body
      have region := (reg.body trace).single .component
      have read := region.unhinted check
      have seen : BodyLimits.Failure.expected j q (valueBudget q n s) x = .ok () :=
        BodyLayout.ValueOperands.Edge.passes .projection (.one (atType := true)) scan
      obtain ⟨ρ,baseLayout⟩ := siteLayout (BodyStmt.expectedSite seen) read
      rw [ty] at read baseLayout
      apply readyOfValue (by simp [_root_.Surface.Expr.k])
      apply ConstantSource.value (pairs.source reg run) (reg.resultLayout run layout) scan
      intro k next enough skip
      let cx := {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
      obtain ⟨ts,σ,rfl,mapped,atIndex,field⟩ := projectionLayout (c := cx) baseLayout item
      cases Option.some.inj (field.symm.trans (trace.intrinsicLayout.trans layout))
      obtain ⟨t,term⟩ := child.expected (mark := next) levels check region
        (pairs.single .component) (ty.symm ▸ baseLayout) seen
      have translated := Fuel.atType enough term
      change trAt k Φ Γ cx (Front.tupTy ts) x = _ at translated
      change cx.tyAtRec cx.unit x.sp = some (.tuple cs) at read
      change ∃ u, tr (k+1) Φ Γ cx _ = .ok ⟨_,u⟩
      have bypass : cx.wantAtRec cx.unit s = none ∨
          ∃ dst, cx.wantAtRec cx.unit s = some dst ∧ (cx.met != some (cx.unit,s.lo,s.hi)) = false :=
        BodyStmt.skipMeeting (c := q.toCx) (s := s) (mark := next) skip
      rcases bypass with plain | ⟨_,hit,off⟩
      · exact componentValue plain read mapped atIndex translated
      rw [tr.eq_def]
      simp only [show (_root_.Surface.Expr.mk (.component x idx pos) s).sp = s from rfl,
        hit,off,Bool.false_eq_true,↓reduceIte,Cx.checkTy,read,
        Bind.bind,Except.bind,Pure.pure,Except.pure,mapped,translated]
      exact fieldAt atIndex t

/-- A negated Boolean may come from a projection or an index.
Use the scanner's exclusion of bitwise negation and the actual
unhinted check, without requiring a Boolean operator chain. -/
theorem ComponentReplay.invert {q : BodyLimits.ScanCx} :
    SingleStep q Φ Γ x (.mk (.unary .not x) s) := by
  intro d b w v z τ j n mark depth run good reg pairs layout scan child
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    have read := reg.resultLayout run layout
    obtain ⟨rfl,_,hit,_,m,cost,seen⟩ := constantNotChild (reg.slots.checked run good) read scan
    have plain := pairs.plain .boolean read (BodyLimits.Failure.valueSite scan).1
    simp only [_root_.Surface.Expr.sp] at plain
    have fuel : n = m+2 := by
      simp [valueBudget,BodyLimits.Failure.charge,plain] at cost
      omega
    subst n
    obtain ⟨i,_,_,levels,trace⟩ := traceExpr run
    have body := trace.body
    cases i with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ i =>
      have form : BodyLayout.Operand.Single (.unary .not x) x := .unary
      obtain ⟨arg,checked⟩ := form.visit (by intro _ eq; cases eq) body
      have region := (reg.body trace).single form
      have ty := Option.some.inj ((region.unhinted checked).symm.trans hit)
      obtain ⟨_,term⟩ := (child (mark := mark) levels (by omega) checked
        region (pairs.single form) (τ := .bool) (by rw [ty]; rfl) seen).2
      exact readyOfValue (by simp [_root_.Surface.Expr.k]) ⟨_,negation plain term⟩

/-- Computed negatives take the expected-type edge. The translator
folds the two literal forms without following that edge. -/
theorem ComponentReplay.minus {q : BodyLimits.ScanCx}
    (ordinary : ∀ i, x.k ≠ .int i) (unsuffixed : ∀ raw, x.k ≠ .bitVec raw) :
    SingleStep q Φ Γ x (.mk (.unary .neg x) s) := by
  intro d b w v z τ j n mark depth run _ reg pairs layout scan child
  obtain ⟨i,raw,mid,levels,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨shape,arg⟩ := negativeLayout (negativeRun body) (trace.intrinsicLayout.trans layout)
      obtain ⟨_,_,check,lay⟩ := arg ordinary
      have form : BodyLayout.Operand.Single (.unary .neg x) x := .unary
      obtain ⟨_,checked⟩ := form.visit (by
        intro n eq
        cases x with | mk k p => cases eq; exact ordinary n rfl) body
      rw [checked] at check
      cases check
      have seen : BodyLimits.Failure.expected j q (valueBudget q n s) x = .ok () := by
        apply BodyLayout.ValueOperands.Edge.passes (d := j)
          (child := .expected q (valueBudget q n s) x) .unary _ scan
        simp only [BodyLayout.ValueOperands.plan]
        exact .one (atType := true)
      have read := reg.resultLayout run layout
      apply readyOfValue (by simp [_root_.Surface.Expr.k])
      apply ConstantSource.value (pairs.source reg run) read scan
      intro k next enough skip
      let cx := {q.toCx with met := next, tempDepth := depth, locals := [], self := none}
      obtain ⟨_,term⟩ := child.expected (mark := next) levels checked
        ((reg.body trace).single form) (pairs.single form) lay seen
      have translated := Fuel.atType enough term
      change trAt k Φ Γ cx τ x = _ at translated
      change (cx.tyAtRec cx.unit s >>= Front.lay cx.st Front.layDepth) = some τ at read
      change ∃ t, tr (k+1) Φ Γ cx _ = .ok ⟨τ,t⟩
      have bypass : cx.wantAtRec cx.unit s = none ∨
          ∃ dst, cx.wantAtRec cx.unit s = some dst ∧ (cx.met != some (cx.unit,s.lo,s.hi)) = false :=
        BodyStmt.skipMeeting (c := q.toCx) (s := s) (mark := next) skip
      rcases shape with rfl | ⟨_,_,rfl⟩ <;>
        rcases bypass with eq | ⟨_,eq,off⟩ <;>
        rw [tr.eq_def] <;> simp only [show (_root_.Surface.Expr.mk (.unary .neg x) s).sp = s from rfl,
          *,bvAt,Bool.false_eq_true,↓reduceIte] <;> split
      all_goals first
        | exact (ordinary _ rfl).elim
        | exact (unsuffixed _ rfl).elim
        | exact ⟨_,rfl⟩

open BodyLayout.Conditions (Window blockWindow pastScope orderedInputs)

/-- The same committed interval that isolates a recorded type also
isolates an unwritten prefix and its conversion slot. -/
theorem ConstantRegion.window {q : BodyLimits.ScanCx} {root u full}
    (reg : ConstantRegion q b z root full) (pairs : ConstantPairs q root)
    (part : Window b z (.expr root) a u (.expr x)) :
    ConstantRegion q a u x true ∧ ConstantPairs q x := by
  refine ⟨⟨part.operand reg.slots,?_⟩,?_⟩
  · intro y cost _ keep
    obtain ⟨whole,proper,cut⟩ := part.lift (y := y) cost
    apply reg.vacant (y := y) whole (fun _ => proper _ rfl)
    intro mode n start room
    obtain ⟨⟨_,here⟩,frame⟩ := cut n room
    obtain ⟨pre,post⟩ := frame (k := focus mode y.sp) rfl
    exact post (keep (pre start) here)
  · intro y src dst cost
    exact pairs (y := y) (part.lift (y := y) cost).1

/-- Follow the actual tail run across scope entry and exit. In
particular, a block with no statements still changes checker state. -/
theorem ConstantRegion.emptyBlock {q : BodyLimits.ScanCx} {p u}
    (reg : ConstantRegion q b z (.mk (.block (.mk [] x p)) s) false)
    (pairs : ConstantPairs q (.mk (.block (.mk [] x p)) s))
    (good : Index.Good (Index.extent b) w)
    (enter : Check.enter.run b = .ok ((),a))
    (child : (Check.exprAt d x w).run a = .ok (v,u))
    (leave : Check.leave.run u = .ok ((),z)) :
    Index.Good (Index.extent a) w ∧ ConstantRegion q a u x true ∧ ConstantPairs q x := by
  obtain ⟨scope,dest⟩ := pastScope reg.slots.valid enter leave good (.mk [] x p)
  have seq : (BodyStmt.values d w [] x).run a = .ok (v,u) := by
    simpa only [BodyStmt.values,List.forIn_nil,pure_bind] using child
  obtain ⟨_,_,_,_,_,tail,_,_,pos⟩ := (orderedInputs (s := p) scope.valid seq dest).1
  cases pos
  exact ⟨dest,reg.window pairs ((blockWindow reg.slots.valid).trans (scope.trans tail))⟩

/-- Empty blocks spend a step on the wrapper and another on the
block. Use the tail's own recording even for a marked wrapper. -/
theorem ComponentReplay.emptyBlock {q : BodyLimits.ScanCx} {p} (child : ComponentReplay q Φ Γ x) :
    ComponentReplay q Φ Γ (.mk (.block (.mk [] x p)) s) := by
  intro d b w v z τ j n mark depth run good reg pairs layout scan
  obtain ⟨i,_,_,_,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    obtain ⟨_,_,_,_,enter,tail,leave⟩ := emptyBlockRun body
    obtain ⟨dest,region,inner⟩ := (reg.body trace).emptyBlock pairs good enter tail leave
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      apply readyOfValue (by simp [_root_.Surface.Expr.k])
      apply ConstantSource.value (pairs.source reg run) (reg.resultLayout run layout) scan
      intro k next enough skip
      obtain ⟨_,_,rest⟩ := BodyLimits.splitRun scan
      obtain ⟨_,_,passed⟩ := BodyLimits.splitRun rest
      change BodyLimits.Failure.visit j q (valueBudget q n s)
        (.block false (.mk [] x p)) = .ok () at passed
      cases j with
      | zero => contradiction
      | succ j =>
        obtain ⟨m,paid⟩ := Nat.exists_eq_succ_of_ne_zero
          (show valueBudget q n s ≠ 0 by intro h; rw [h] at passed; contradiction)
        change valueBudget q n s ≤ k at enough
        rw [paid] at passed enough
        obtain ⟨t,ok⟩ := (child (j := j) (n := m) (depth := depth) (mark := next)
          tail dest region inner (trace.intrinsicLayout.trans layout) passed).1
        have block := trBlock_mono enough (BodyStmt.valueNil ok)
        refine ⟨t,?_⟩
        rcases skip with plain | rfl
        · exact BodyStmt.valueBlock p s plain block
        have marked : (some (q.unit,s.lo,s.hi) != some (q.unit,s.lo,s.hi)) = false := by simp
        rw [tr.eq_def]
        simp only [_root_.Surface.Expr.sp,marked,Bool.false_eq_true,↓reduceIte]
        split <;> exact block

/-- A conversion on the product changes the marker inherited by
every component. Even a singleton product must use its own recorded
source to reconstruct that conversion. -/
theorem ComponentReplay.tuple {q : BodyLimits.ScanCx} {xs : List SExpr}
    (children : ∀ e ∈ xs, ComponentReplay q Φ Γ e) :
    ComponentReplay q Φ Γ (.mk (.tuple xs) s) := by
  intro d b w v z τ j n mark depth run good reg pairs layout scan
  obtain ⟨i,raw,mid,_,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨_,items,ty⟩ := tupleRun body
      have intrinsic := trace.intrinsicLayout.trans layout
      rw [ty] at intrinsic
      obtain ⟨ts,lay,rfl⟩ := tupleLayout intrinsic
      have lists := fun next => (reg.body trace).tupleList (mark := next) (depth := depth) pairs items
        (tupleIndices good) lay scan children
      obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
      change BodyLimits.Failure.charge q s < n at room
      let cx := {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
      change Ready n Φ Γ cx _ _
      cases want : cx.wantAtRec cx.unit s with
      | none =>
        have plain : q.wantAtRec q.unit s = none := want
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        obtain ⟨terms,translated,rfl⟩ := lists mark
        simp only [valueBudget,BodyLimits.Failure.charge,plain,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte,Nat.sub_zero] at translated
        change trList k Φ Γ cx xs = _ at translated
        apply readyOfValue (by simp [_root_.Surface.Expr.k])
        rw [tr,want]
        simp only [translated]
        exact ⟨_,rfl⟩
      | some dst =>
        have hit : q.wantAtRec q.unit s = some dst := want
        simp [BodyLimits.Failure.charge,hit] at room
        obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
        let inner := {cx with met := some (cx.unit,s.lo,s.hi)}
        obtain ⟨terms,translated,rfl⟩ := lists inner.met
        simp [valueBudget,BodyLimits.Failure.charge,hit] at translated
        change trList k Φ Γ inner xs = _ at translated
        have term : ∃ t, tr (k+1) Φ Γ inner (.mk (.tuple xs) s) =
            .ok ⟨Front.tupTy (terms.map (·.ty)),t⟩ := by
          have read : inner.wantAtRec inner.unit s = some dst := hit
          have paid : (inner.met != some (inner.unit,s.lo,s.hi)) = false := by simp [inner]
          rw [tr]
          simp only [read,paid,Bool.false_eq_true,↓reduceIte,translated]
          exact ⟨_,rfl⟩
        by_cases same : cx.met = some (cx.unit,s.lo,s.hi)
        · have eq : inner = cx := by simp [inner,← same]
          rw [eq] at term
          exact BodyRecords.Enclosing.more (by trivial) term
        obtain ⟨src,stored,ok,pair⟩ := pairs.source reg run
        have dest := (compatibleLayout (pair dst site hit).compatible).symm.trans
          ((compatibleLayout ok).trans layout)
        have parts : BodyRecords.PartsAt cx 64 src dst (Front.tupTy (terms.map (·.ty))) :=
          BodyRecords.PartsAt.ofSite (sc := q.toCx) (c := cx) (s := s) site stored hit dest
        exact readyOfValue (by simp [_root_.Surface.Expr.k])
          (parts.convert stored want dest (by simpa using same) term)

/-- Boolean constants built from literals, comparisons, negation, logic and Boolean equality.
The checker can flatten consecutive left operands of the same operator. -/
inductive ConstantBoolChain : SExpr → Prop where
  | literal {flag sp} : ConstantBoolChain (.mk (.bool flag) sp)
  | invert {e sp} (child : ConstantBoolChain e) : ConstantBoolChain (.mk (.unary .not e) sp)
  | binary {op l r sp} (logic : Logical op) (left : ConstantBoolChain l)
      (right : ConstantBoolChain r) : ConstantBoolChain (.mk (.binary op l r) sp)
  | compare {op l r sp} (kind : NumericComparison op) (left : ConstantArithmeticChain l)
      (right : ConstantArithmeticChain r) : ConstantBoolChain (.mk (.binary op l r) sp)
  | equal {op l r sp} (kind : EqualityOp op) (left : ConstantBoolChain l)
      (right : ConstantBoolChain r) : ConstantBoolChain (.mk (.binary op l r) sp)

private theorem boolCheckOfBody
    (ok : ∀ {d b v z}, (Check.exprBodyAt (d+1) x none).run b = .ok (v,z) → v.ty = .bool) :
    BoolCheck x := by
  intro d b v z run
  obtain ⟨i,raw,_,_,trace⟩ := traceExpr run
  have body := trace.body
  rw [show v = raw from trace.resultEq]
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i => exact ok body

/-- The first operand of a comparison has no sibling hint. For
negation, use the child result to exclude bit-vector negation. -/
theorem ConstantBoolChain.check (chain : ConstantBoolChain x) : BoolCheck x := by
  induction chain with
  | literal =>
    apply boolCheckOfBody
    intro _ _ _ _ body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [_root_.Surface.Expr.k] at body
    cases body
    rfl
  | invert _ ih =>
    apply boolCheckOfBody
    intro _ _ _ _ body
    obtain ⟨_,_,run,bits | ⟨_,out⟩⟩ := notRun body
    · rw [ih run] at bits
      contradiction
    · exact out
  | binary logic _ _ _ _ =>
    exact boolCheckOfBody fun body => (logicRun logic body).choose_spec.2.1
  | compare kind _ _ => exact boolCheckOfBody fun body => (kind.body body).1
  | equal kind _ _ _ _ => exact boolCheckOfBody fun body => (equalityRun kind body).1

theorem ConstantBoolChain.regular {q : Cx} (chain : ConstantBoolChain x) :
    BodyLimits.Failure.immediate q x = false := by
  unfold BodyLimits.Failure.immediate
  cases BodyLimits.typed q x.sp with
  | none => rfl
  | some t => cases t <;> first | rfl | cases chain <;> rfl

/-- Operand translation must allow the extra unit left when a caller
already marked the parent conversion. A guarded map entry changes
the temporary depth of translation but keeps the same scan. -/
def NumberReplay (q : BodyLimits.ScanCx) (key : String) (item : Check.ConstDef)
    (Φ : FnTyEnv) (Γ : TyEnv) (e : SExpr) : Prop :=
  let home := BodyLayout.PathVisit.home q key item
  ∀ {τ j n m mark depth}, ConstantNumber home e τ → ConstantPairs home e →
    BodyLimits.Failure.immediate home e = false →
    BodyLimits.Failure.visit j home n (.value e) = .ok () → n ≤ m →
    Ready m Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := mark, tempDepth := depth} key item.valueUnit) e τ

theorem ConstantPairs.numericConversion {q : BodyLimits.ScanCx}
    (pairs : ConstantPairs q x) (site : BodyLimits.site q x.sp = .ok ())
    (dispatch : q.wantAtRec q.unit x.sp = none ∨ ∃ src t, q.tyAtRec q.unit x.sp = some src ∧
      scalar src = some t ∧ Front.lay q.st Front.layDepth t = some τ) :
    ∀ dst, q.wantAtRec q.unit x.sp = some dst →
      dst = .nat ∧ τ = .int ∧ ∃ src, q.tyAtRec q.unit x.sp = some src := by
  intro dst want
  rcases dispatch with plain | ⟨src,t,hit,ty,layout⟩
  · cases plain.symm.trans want
  have pair := pairs (y := x) (fun i => costRoot i _) site hit want
  obtain rfl := scalarConversion ty pair
  have lay := (compatibleLayout pair.compatible).symm.trans ((scalarLayout ty _).trans layout)
  exact ⟨rfl,(Option.some.inj (show some Ty.int = some τ from lay)).symm,_,hit⟩

theorem NumberReplay.typed {q key item op l r} (kind : TypedOp op)
    (numeric : NumericChecks l) (il : NumberReplay q key item Φ Γ l)
    (ir : NumberReplay q key item Φ Γ r) :
    NumberReplay q key item Φ Γ (.mk (.binary op l r) s) := by
  intro τ j n m mark depth step pairs _ scan room
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    let home := BodyLayout.PathVisit.home q key item
    obtain ⟨dispatch,form,left,right,read⟩ := step.typedOperands kind numeric
    obtain ⟨k,rfl,ls,rs⟩ := typedScan kind scan
    obtain ⟨lp,rp⟩ := pairs.split .binary
    refine constantArithmeticValue (k := k) room
      (pairs.numericConversion (BodyLimits.Failure.valueSite scan).1 dispatch) ?_
    intro next fuel le
    let cx := BodyStmt.Picks.constantCx {q.toCx with met := next, tempDepth := depth} key item.valueUnit
    obtain ⟨_,rhs⟩ := right.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := fuel) rs
      (fun regular seen => ir right rp regular seen le)
    refine typedAt (c := cx) form left.width read (comparisonWidth home l r) ?_ rhs
    cases flag : BodyLayout.ValueOperands.bits home l r with
    | false =>
      rw [flag] at ls
      exact (il (depth := depth) (mark := next) left lp (left.regularLeft flag) ls (Nat.succ_le_succ le)).1
    | true =>
      rw [flag] at ls
      exact left.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := fuel) ls
        (fun regular seen => il left lp regular seen le)

theorem NumberReplay.bitwise {q key item op l r}
    (kind : ScalarOp op false) (il : NumberReplay q key item Φ Γ l)
    (ir : NumberReplay q key item Φ Γ r) : NumberReplay q key item Φ Γ (.mk (.binary op l r) s) := by
  intro τ j n m mark depth step pairs _ scan room
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    obtain ⟨⟨sign,width,rfl⟩,read,left,rl,right⟩ := step.bitwise kind
    have plain := pairs.plain .bits read (BodyLimits.Failure.valueSite scan).1
    obtain ⟨k,rfl,ls,rs⟩ := ConstantNumber.scan (.inr (.inl ⟨_,kind⟩)) scan
    obtain ⟨lp,rp⟩ := pairs.split .binary
    obtain ⟨fuel,rfl⟩ : ∃ fuel, m = fuel+3 := ⟨m-3,by omega⟩
    have le : k ≤ fuel := by omega
    let cx := BodyStmt.Picks.constantCx {q.toCx with met := mark, tempDepth := depth} key item.valueUnit
    obtain ⟨_,lhs⟩ := left.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := fuel) ls
      (fun regular seen => il left lp regular seen le)
    obtain ⟨_,rhs⟩ := right.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := fuel) rs
      (fun regular seen => ir right rp regular seen le)
    exact bitwiseAt (c := cx) kind plain rl lhs rhs

theorem NumberReplay.binary {q key item op l r}
    (kind : Arithmetic op) (il : NumberReplay q key item Φ Γ l)
    (ir : NumberReplay q key item Φ Γ r) : NumberReplay q key item Φ Γ (.mk (.binary op l r) s) := by
  intro τ j n m mark depth step pairs _ scan room
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    obtain ⟨t,source,layout,dispatch,left,right,read⟩ := step.binary kind
    obtain ⟨k,rfl,ls,rs⟩ := ConstantNumber.scan (.inr (.inr kind)) scan
    obtain ⟨lp,rp⟩ := pairs.split .binary
    refine constantArithmeticValue (k := k) room ?_ ?_
    · apply pairs.numericConversion (BodyLimits.Failure.valueSite scan).1
      exact dispatch.imp_right fun ⟨src,hit,ty⟩ => ⟨src,t,hit,ty,layout⟩
    · intro next fuel le
      let cx := BodyStmt.Picks.constantCx {q.toCx with met := next, tempDepth := depth} key item.valueUnit
      obtain ⟨_,lhs⟩ := left.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := fuel) ls
        (fun regular seen => il left lp regular seen le)
      obtain ⟨_,rhs⟩ := right.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := fuel) rs
        (fun regular seen => ir right rp regular seen le)
      exact arithmeticAt (cx := cx) kind source layout left.width read lhs rhs

theorem ConstantArithmeticChain.replay {q key item} (chain : ConstantArithmeticChain x) :
    NumberReplay q key item Φ Γ x := by
  induction chain with
  | digits lit =>
    intro τ j n m mark depth step pairs regular scan room
    cases step with
    | actual run _ reg read =>
      exact constantDigits rfl lit run (pairs.source reg run) read regular scan room
    | flattened | typedFold => cases lit
  | suffix =>
    intro τ j n m mark depth step pairs _ scan room
    cases step with
    | actual run _ reg read =>
      exact constantSuffix rfl run (pairs.source reg run) read scan room
  | minusSuffix =>
    intro τ j n m mark depth step pairs _ scan room
    cases step with
    | actual run good reg read =>
      exact constantMinusSuffix rfl (reg.slots.checked run good) (pairs.source reg run) read scan room
  | binary kind _ _ left right => exact NumberReplay.binary kind left right
  | bitwise kind _ _ left right => exact NumberReplay.bitwise kind left right
  | sub lhs _ left right => exact NumberReplay.typed .sub lhs.checks left right
  | mask kind lhs _ left right =>
    exact NumberReplay.typed (by rcases kind with rfl | rfl <;> constructor) lhs.checks left right

/-- Replay a comparison at the constant's own source unit.
The right scan supplies the common layout. An integer equality
uses one more unit for the left value than an expected-type edge. -/
theorem ConstantArithmeticChain.compare {q key item op l r j mark depth}
    (kind : NumericComparison op) (lhs : ConstantArithmeticChain l) (rhs : ConstantArithmeticChain r)
    (step : ConstantBoolRun (BodyLayout.PathVisit.home q key item) (.mk (.binary op l r) s) τ)
    (pairs : ConstantPairs (BodyLayout.PathVisit.home q key item) (.mk (.binary op l r) s))
    (passed : BodyLimits.Failure.visit j (BodyLayout.PathVisit.home q key item) n
      (.value (.mk (.binary op l r) s)) = .ok ()) :
    Ready n Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := mark, tempDepth := depth} key item.valueUnit)
      (.mk (.binary op l r) s) τ := by
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at passed; contradiction
  | succ j =>
    let home := BodyLayout.PathVisit.home q key item
    let cx := BodyStmt.Picks.constantCx {q.toCx with met := mark, tempDepth := depth} key item.valueUnit
    obtain ⟨rfl,layout,t,source,one,two⟩ := step.comparison kind lhs
    have plain := pairs.plain .boolean layout (BodyLimits.Failure.valueSite passed).1
    obtain ⟨k,rfl,ls,rs⟩ := kind.scan plain passed
    obtain ⟨σ,lay⟩ := two.layout (BodyStmt.expectedSite rs)
    obtain ⟨left,rl⟩ := one.number lay
    obtain ⟨right,rr⟩ := two.number lay
    obtain ⟨lp,rp⟩ := pairs.split .binary
    obtain ⟨_,rt⟩ := right.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := k) rs
      (fun regular seen => rhs.replay right rp regular seen (Nat.le_refl _))
    apply readyOfValue (by simp [_root_.Surface.Expr.k])
    have width := comparisonWidth home l r
    refine NumericComparison.term (cx := cx) kind plain source lay rl rr width ?_ rt
    cases flag : comparisonExpected op (BodyLayout.ValueOperands.bits home l r) with
    | false =>
      rw [flag] at ls
      exact (lhs.replay (depth := depth) (mark := mark) (Φ := Φ) (Γ := Γ) left lp
        (comparisonRegular rl flag) ls (Nat.le_refl (k+1))).1
    | true =>
      rw [flag] at ls
      exact left.argument (Φ := Φ) (Γ := Γ) (c := cx) (m := k) ls
        (fun regular seen => lhs.replay left lp regular seen (Nat.le_refl _))

theorem ConstantBoolChain.ready {q : BodyLimits.ScanCx} {key item mark j depth}
    (same : q.toCx = c) (chain : ConstantBoolChain x)
    (step : ConstantBoolRun (BodyLayout.PathVisit.home q key item) x τ)
    (pairs : ConstantPairs (BodyLayout.PathVisit.home q key item) x)
    (scan : BodyLimits.Failure.visit j (BodyLayout.PathVisit.home q key item) n
      (.value x) = .ok ()) :
    Ready n Φ Γ (BodyStmt.Picks.constantCx {c with met := mark, tempDepth := depth} key item.valueUnit) x τ := by
  subst c
  induction chain generalizing n j τ with
  | literal =>
    cases step with
    | actual run _ reg layout => exact constantBool rfl run (pairs.source reg run) layout scan
  | @invert e sp _ ih =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨rfl,layout,child,m,cost,seen⟩ := step.invert scan
      have plain := pairs.plain .boolean layout (BodyLimits.Failure.valueSite scan).1
      simp only [_root_.Surface.Expr.sp] at plain
      have fuel : n = m+2 := by
        simp [BodyLayout.valueBudget,BodyLimits.Failure.charge,plain] at cost
        omega
      subst n
      obtain ⟨_,term⟩ := (ih child (pairs.single .unary) seen).2
      exact readyOfValue (by simp [_root_.Surface.Expr.k]) ⟨_,negation plain term⟩
  | @binary op l r sp logic left right il ir =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨rfl,dispatch,childL,childR⟩ := step.logical logic
      have plain := dispatch.elim
        (fun layout => pairs.plain .boolean layout (BodyLimits.Failure.valueSite scan).1) id
      obtain ⟨m,rfl,ls,rs⟩ := ConstantRegion.logicalScan logic plain left.regular right.regular scan
      obtain ⟨lp,rp⟩ := pairs.split .binary
      obtain ⟨_,lt⟩ := (il childL lp ls).2
      obtain ⟨_,rt⟩ := (ir childR rp rs).2
      exact readyOfValue (by simp [_root_.Surface.Expr.k]) (logicTerm logic plain lt rt)
  | compare kind left right => exact ConstantArithmeticChain.compare kind left right step pairs scan
  | @equal op l r sp kind left right il ir =>
    cases j with
    | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
    | succ j =>
      obtain ⟨rfl,read,⟨one,rl⟩,⟨two,rr⟩⟩ := step.equality kind left.check right.check
      have plain := pairs.plain .boolean read (BodyLimits.Failure.valueSite scan).1
      obtain ⟨k,rfl,ls,rs⟩ := booleanEqualityScan kind plain rl rr right.regular scan
      obtain ⟨lp,rp⟩ := pairs.split .binary
      exact booleanEqualityTerm kind plain rl rr (il one lp ls) (ir two rp rs)

/-- Tuple components run as values even when an expected-type
visit could have used the bit-vector literal shortcut. Recover the
same signed magnitude checks from that actual value scan. -/
theorem componentDigits {q : BodyLimits.ScanCx} {j mark depth}
    (pairs : ConstantPairs q x) (read : RecordedLayout q x.sp τ)
    (imm : BodyLimits.Failure.immediate q x = true)
    (scan : BodyLimits.Failure.visit j q n (.value x) = .ok ()) :
    Ready n Φ Γ {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} x τ := by
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
    have leaf : BodyLimits.Failure.Leaf x.k none := by
      unfold BodyLimits.Failure.immediate at imm
      split at imm <;> try contradiction
      all_goals rename_i eq; rw [eq]; constructor
    have expected : BodyLimits.Failure.expected j q (n+1) x = .ok () := by
      rw [BodyLimits.Failure.expectedSucc,imm,ite_eq_left rfl,BodyLimits.immediateCheck,site]
      have same : BodyLimits.Failure.visit (j+1) q n (.value x) =
          BodyLimits.literalCheck q x.sp x.k :=
        BodyLimits.Failure.leafRun (d := j) leaf site room
      rw [same] at scan
      exact scan
    obtain ⟨lit,fits⟩ := immediateBits expected imm read
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let cx := {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
    change Ready (k+1) Φ Γ cx x τ
    refine ⟨?_,lit.argument fits⟩
    cases lit <;>
      have plain : cx.wantAtRec cx.unit _ = none := pairs.plain .bits read site
    all_goals
      change (cx.tyAtRec cx.unit _ >>= Front.lay cx.st Front.layDepth) = _ at read
      simp only [_root_.Surface.Expr.sp] at plain read
      rw [tr.eq_def]
      simp only [plain,bvAt,read]
      simp [bvLitAt,checkedBvLit,fits.1,fits.2,Bind.bind,Except.bind,pure,Except.pure]

theorem ComponentReplay.number {q key item} (chain : ConstantArithmeticChain e) :
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ e := by
  intro d b w v z τ j n mark depth run good reg pairs lay scan
  have read := reg.resultLayout run lay
  cases imm : BodyLimits.Failure.immediate (BodyLayout.PathVisit.home q key item) e with
  | true => exact componentDigits (mark := mark) pairs read imm scan
  | false =>
    exact chain.replay (q := q) (key := key) (item := item) (depth := depth) (mark := mark)
      (.actual run good reg read) pairs imm scan (Nat.le_refl _)

/-- Constant aggregates, reads and unary operators can mix both classes of operator trees. -/
inductive ConstantTree : SExpr → Prop where
  | boolean {e} : ConstantBoolChain e → ConstantTree e
  | number {e} : ConstantArithmeticChain e → ConstantTree e
  | tuple {xs s} : (∀ e ∈ xs, ConstantTree e) → ConstantTree (.mk (.tuple xs) s)
  | seq {xs s} : (∀ e ∈ xs, ConstantTree e) → ConstantTree (.mk (.seq xs) s)
  | set {xs s} : (∀ e ∈ xs, ConstantTree e) → ConstantTree (.mk (.set xs) s)
  | range {lo hi closed s} : ConstantTree lo → ConstantTree hi →
      ConstantTree (.mk (.range lo hi closed) s)
  | index {x key s} : ConstantTree x → ConstantTree key → ConstantTree (.mk (.index x key) s)
  | component {x i p s} : ConstantTree x → ConstantTree (.mk (.component x i p) s)
  | invert {e sp} : ConstantTree e → ConstantTree (.mk (.unary .not e) sp)
  | minus {e sp} : ConstantTree e → ConstantTree (.mk (.unary .neg e) sp)
  | block {e p sp} : ConstantTree e → ConstantTree (.mk (.block (.mk [] e p)) sp)
  | map {ps s} : (∀ e ∈ entries ps, ConstantTree e) → ConstantTree (.mk (.map ps) s)

theorem ConstantTree.replay {q key item} (tree : ConstantTree x) :
    ComponentReplay (BodyLayout.PathVisit.home q key item) Φ Γ x := by
  induction tree generalizing Γ with
  | range _ _ left right => exact PairStep.tree ComponentReplay.range left right
  | index _ _ base key => exact PairStep.tree ComponentReplay.index base key
  | component _ base => exact SingleStep.tree ComponentReplay.component base
  | invert _ child => exact SingleStep.tree ComponentReplay.invert child
  | @minus e sp _ child =>
    by_cases literal : ∃ i, e.k = .int i
    · obtain ⟨k,p⟩ := e
      obtain ⟨_,eq⟩ := literal
      cases eq
      exact ComponentReplay.number (.digits .neg)
    by_cases suffix : ∃ text, e.k = .bitVec text
    · obtain ⟨k,p⟩ := e
      obtain ⟨_,eq⟩ := suffix
      cases eq
      exact ComponentReplay.number .minusSuffix
    exact SingleStep.tree (ComponentReplay.minus (not_exists.mp literal) (not_exists.mp suffix)) child
  | block _ child => exact ComponentReplay.emptyBlock child
  | map _ ih => exact ComponentReplay.map (fun e mem Δ => ih e mem (Γ := Δ))
  | tuple _ ih => exact ComponentReplay.tuple (fun e mem => ih e mem)
  | @seq xs _ _ ih =>
    cases xs with
    | nil => exact ComponentReplay.emptyCollection (.inl rfl)
    | cons => exact ComponentReplay.collection (.inl rfl) (fun e mem => ih e mem)
  | @set xs _ _ ih =>
    cases xs with
    | nil => exact ComponentReplay.emptyCollection (.inr rfl)
    | cons => exact ComponentReplay.collection (.inr rfl) (fun e mem => ih e mem)
  | boolean chain =>
    intro d b w v z τ j n mark depth run good reg pairs lay scan
    exact chain.ready (q := q) (key := key) (item := item) (depth := depth) (mark := mark) rfl
      (.actual run good reg (reg.resultLayout run lay)) pairs scan
  | number chain => exact ComponentReplay.number chain

namespace ConstantPath
open BodyLayout.ConstantRows

/-- A plain assignment path has a complete checker trace. The fresh
constant body has no locals, so replay uses just the three global
branches of the same path judgment as ordinary expressions. -/
theorem dispatch {declared key item} (visit : Visit st declared key item x) :
    let b := entering visit.before item
    let w := some (visit.before.constTys.get! key)
    (∀ p s, x ≠ .mk (.path p) s) ∨
      ∃ p s d raw z, x = .mk (.path p) s ∧
        Trace (d+2) b x w raw z visit.result visit.after ∧ PathEnd d p w b raw z := by
  by_cases path : ∃ p s, x = .mk (.path p) s
  · obtain ⟨p,s,rfl⟩ := path
    obtain ⟨d,raw,z,_,trace⟩ := traceExpr visit.run
    have body := trace.body
    match d with
    | 0 => rw [Check.exprBodyAt] at body; contradiction
    | 1 =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k,Check.pathExprAt.eq_def] at body
      contradiction
    | d+2 => exact .inr ⟨_,_,_,_,_,rfl,trace,pathRun body⟩
  exact .inl fun p s eq => path ⟨p,s,eq⟩

end ConstantPath

/-- At every alias depth the declaration can end in the same literal
and operator trees as a direct read. Pass the smaller value scan to
the continuation only for assignments outside these classes. -/
theorem ConstantPath.destination {q : BodyLimits.ScanCx} {key item value declared mark t j fuel}
    (visit : BodyLayout.ConstantRows.Visit st declared key item value)
    (region : ConstantRegion (BodyLayout.PathVisit.home q key item)
      (BodyLayout.ConstantRows.entering visit.before item) visit.after value true)
    (pairs : ConstantPairs (BodyLayout.PathVisit.home q key item) value)
    (read : RecordedLayout (BodyLayout.PathVisit.home q key item) value.sp τ)
    (layout : Front.lay q.st Front.layDepth t = some τ)
    (scan : BodyLimits.Failure.destination j (BodyLayout.PathVisit.home q key item)
      fuel t value = .ok ())
    (work : let home := BodyLayout.PathVisit.home q key item
      BodyLayout.ValueRecording home value → BodyLimits.Failure.immediate home value = false →
      ¬ ConstantBoolChain value → ¬ ConstantArithmeticChain value →
      ∀ k, fuel = k+2 → BodyLimits.Failure.visit j home k (.value value) = .ok () →
        Ready k Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := mark} key item.valueUnit) value τ) :
    ∃ tm, trDest fuel Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := mark} key item.valueUnit)
      t τ value = .ok tm := by
  have saved := region.slots.checked visit.run visit.indices.2
  cases imm : BodyLimits.Failure.immediate (BodyLayout.PathVisit.home q key item) value with
  | true => exact immediateDestination scan imm read layout
  | false =>
    apply constantOfReady rfl saved layout scan imm
    by_cases flag : ConstantBoolChain value
    · intro k _ seen
      exact flag.ready (depth := q.tempDepth) rfl (.actual visit.run visit.indices.2 region read) pairs seen
    by_cases numeric : ConstantArithmeticChain value
    · intro k _ seen
      exact numeric.replay (depth := q.tempDepth) (q := q) (key := key) (item := item)
        (.actual visit.run visit.indices.2 region read) pairs imm seen (Nat.le_refl k)
    exact work saved imm flag numeric

/-- The destination shares the observed layout. After a Nat rewrite
the final type is Nat too, but Int still witnesses the conversion. -/
theorem BodyUse.meetInputs
    (here : BodyUse rs d b x w v z result out (n+1) Φ Γ c τ)
    (read : RecordedLayout c x.sp τ) (want : c.wantAtRec c.unit x.sp = some dst)
    (raw : ∃ a, tr n Φ Γ { c with met := some (c.unit,x.sp.lo,x.sp.hi) } x = .ok ⟨τ,a⟩) :
    MeetInputs n Φ Γ c x τ dst := by
  unfold RecordedLayout at read
  cases hit : c.tyAtRec c.unit x.sp with
  | none => simp [hit] at read
  | some src =>
    rw [hit] at read
    change Front.lay c.st Front.layDepth src = some τ at read
    have pair := here.conversion (src := src) (by rw [Cx.checkTy,hit]; rfl) want
    refine ⟨(compatibleLayout pair.compatible).symm.trans read,raw,?_⟩
    rcases pair with ⟨_,rfl⟩ | ⟨needs,_⟩
    · exact ⟨.int,by decide⟩
    exact ⟨_,needs⟩

/-- The expected-type scanner can skip a value only for a fixed-width
literal. Such a source cannot have a conversion destination. -/
theorem BodyUse.markedScan
    (here : BodyUse rs d b x w v z result out (n+1) Φ Γ c τ)
    (trace : ScanTrace rs c) (want : c.wantAtRec c.unit x.sp = some dst) :
    ∃ j, BodyLimits.Scanned j c (n+1) (.value x) ∧ 0 < n := by
  have exclude : ∀ {sign width}, BodyLimits.typed c x.sp ≠ some (.bv sign width) := by
    intro sign width hit
    change c.tyAtRec c.unit x.sp = some (.bv sign width) at hit
    have pair := here.conversion (src := .bv sign width) (by rw [Cx.checkTy,hit]; rfl) want
    rcases pair.source with bad | ⟨t,bad⟩
    · contradiction
    rw [Check.needsCoerce.eq_def] at bad
    split at bad <;> first | contradiction | (cases t <;> contradiction)
  have visit : ∃ j, BodyLimits.Scanned j c (n+1) (.value x) := by
    cases trace.visits here.path with
    | value h => exact ⟨_,h⟩
    | @expected j h _ =>
      change (BodyLimits.budget c x.sp (n+1+1) "expected type" >>= fun _ =>
        match BodyLimits.typed c x.sp, x.k with
        | some (.bv ..), .int _ | some (.bv ..), .unary .neg (.mk (.int _) _) =>
          BodyLimits.immediateCheck c x
        | _, _ => (_ : BodyLimits.Result)) = .ok () at h
      obtain ⟨_,_,tail⟩ := BodyLimits.splitRun h
      split at tail
      · exact (exclude (by assumption)).elim
      · exact (exclude (by assumption)).elim
      · exact ⟨j,tail⟩
  obtain ⟨j,ok⟩ := visit
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (BodyRecords.valueRoom ok).1)
  obtain ⟨a,same,scan,_⟩ := BodyRecords.openScan ok
  have room := (BodyLimits.Failure.valueSite scan).2
  rw [same] at room
  simp [BodyLimits.Failure.charge,want] at room
  exact ⟨_,ok,room⟩

/-- The conversion re-entry uses the scanner's literal checks at the
original span, including a negation folded into a single literal. -/
theorem BodyUse.markedLiteral {kind}
    (here : BodyUse rs (d+1) b (.mk kind s) w v z result out (n+1) Φ Γ c τ)
    (budget : PathBudget rs c) (read : RecordedLayout c s τ)
    (want : c.wantAtRec c.unit s = some dst) (room : 0 < n) (lit : ScanLiteral kind) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk kind s) = .ok ⟨τ,a⟩ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  have checked := here.finish.body
  have valid := PathBudget.digits budget here.path
  have shape : τ = .int ∨ ∃ sign width, τ = .bv sign width := by
    cases lit with
    | pos =>
      rcases intRun checked with ty | ⟨_,_,ty,_⟩
      · rw [ty] at layout
        exact .inl (Option.some.inj (show some Ty.int = some τ from layout)).symm
      exact .inr (bitsLayout layout ty)
    | neg => exact (negativeLayout (negativeRun checked) layout).1
  unfold RecordedLayout at read
  let marked := {c with met := some (c.unit,s.lo,s.hi)}
  have hit : marked.wantAtRec marked.unit s = some dst := want
  have source : (marked.tyAtRec marked.unit s >>= Front.lay marked.st Front.layDepth) = some τ := read
  change ∃ a, tr (k+1) Φ Γ marked (.mk kind s) = .ok ⟨τ,a⟩
  have same : (marked.met != some (marked.unit,s.lo,s.hi)) = false := by simp [marked]
  cases lit <;> rw [tr.eq_def] <;> rcases shape with rfl | ⟨sign,width,rfl⟩ <;>
    simp only [hit,same,Bool.false_eq_true,↓reduceIte,bvAt,source]
  · exact ⟨_,rfl⟩
  · simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,read,Bool.and_eq_true,Bool.false_eq_true,↓reduceIte] at valid
    simp [bvLitAt,checkedBvLit,valid.1,valid.2,Bind.bind,Except.bind,pure,Except.pure]
  · exact ⟨_,rfl⟩
  · simp only [BodyLimits.validLiteral,BodyLimits.fitsMagnitude,bvAt,read,Bool.and_eq_true,↓reduceIte] at valid
    simp [bvLitAt,checkedBvLit,valid.1,valid.2,Bind.bind,Except.bind,pure,Except.pure]

private theorem boundTerm {x : Var} (bound : Γ x = some τ) :
    ∃ a, Tm.var (Φ := Φ) (Γ := Γ) x = .ok ⟨τ,a⟩ := by
  unfold Tm.var
  split
  · rename_i σ h
    cases bound.symm.trans h
    exact ⟨_,rfl⟩
  · rename_i h
    rw [bound] at h
    contradiction

/-- The conversion marker leaves the receiver environment untouched. -/
theorem BodyUse.markedSelf
    (here : BodyUse rs (d+1) b (.mk .selfValue s) w v z result out (n+1) Φ Γ c τ)
    (want : c.wantAtRec c.unit s = some dst) (room : 0 < n) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk .selfValue s) = .ok ⟨τ,a⟩ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
  obtain ⟨x,σ,name,layout,bound⟩ :=
    here.toFrame.selfPresent (Δ := Γ) here.finish.body (fun _ _ bound => bound)
  rw [(here.finish.layout st Front.layDepth).symm.trans here.layout] at layout
  cases layout
  let marked := {c with met := some (c.unit,s.lo,s.hi)}
  have hit : marked.wantAtRec marked.unit s = some dst := want
  have same : (marked.met != some (marked.unit,s.lo,s.hi)) = false := by simp [marked]
  have receiver : marked.self = some x := name
  change ∃ a, tr (k+1) Φ Γ marked (.mk .selfValue s) = .ok ⟨_,a⟩
  rw [tr.eq_def]
  simp only [hit,same,Bool.false_eq_true,↓reduceIte,receiver]
  exact boundTerm bound

theorem BodyUse.markedBool {val}
    (here : BodyUse rs (d+1) b (.mk (.bool val) s) w v z result out (n+1) Φ Γ c τ)
    (want : c.wantAtRec c.unit s = some dst) (room : 0 < n) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.bool val) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  have run := here.finish.body
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  change Except.ok (ε := Check.Diag) (({ ty := .bool } : V),b) = .ok (v,z) at run
  cases run
  have eq := Option.some.inj (show some Ty.bool = some τ from layout)
  subst τ
  let marked := {c with met := some (c.unit,s.lo,s.hi)}
  have hit : marked.wantAtRec marked.unit s = some dst := want
  have same : (marked.met != some (marked.unit,s.lo,s.hi)) = false := by simp [marked]
  change ∃ a, tr (k+1) Φ Γ marked (.mk (.bool val) s) = .ok ⟨.bool,a⟩
  rw [tr.eq_def]
  simp only [hit,same,Bool.false_eq_true,↓reduceIte]
  exact ⟨_,rfl⟩

variable {p : _root_.Surface.Path} {j : Nat} {kind : ExprKind}

/-- The path lookup still has fuel after the conversion charge.
Conflicts are checked at the name span, not the expression span. -/
theorem PathForm.paid (path : PathForm p kind)
    (scan : BodyLimits.Scanned j c n (.value (.mk kind s))) :
    1 < n - BodyLimits.Failure.charge c s ∧
      BodyLimits.Failure.resolutionClash c p.span = false := by
  obtain ⟨q,same,ok,_⟩ := BodyRecords.openScan scan
  cases j with
  | zero => contradiction
  | succ j =>
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite ok
    have form : BodyLayout.PathVisit.Form kind p.span := by
      cases path
      · exact .plain
      · exact .generic
    rw [form.run (s := s) site room,BodyLayout.PathVisit.run,BodyLayout.PathVisit.resolutionRun] at ok
    obtain ⟨_,paid,rest⟩ := BodyLimits.splitRun ok
    obtain ⟨_,read,_⟩ := BodyLimits.splitRun rest
    split at read
    · contradiction
    rename_i clean
    refine ⟨?_,by rw [← same]; exact Bool.eq_false_iff.mpr clean⟩
    apply Nat.lt_of_not_ge
    intro short
    have empty : BodyLayout.valueBudget q n s = 0 := by
      unfold BodyLayout.valueBudget
      rw [same]
      omega
    rw [empty] at paid
    contradiction

theorem PathForm.marked {k} (form : PathForm p kind)
    (want : c.wantAtRec c.unit s = some dst) :
    tr (k+1) Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk kind s) =
      trPath k Φ Γ {c with met := some (c.unit,s.lo,s.hi)} p.span s := by
  let marked := {c with met := some (c.unit,s.lo,s.hi)}
  have hit : marked.wantAtRec marked.unit s = some dst := want
  have same : (marked.met != some (marked.unit,s.lo,s.hi)) = false := by simp [marked]
  change tr (k+1) Φ Γ marked _ = trPath k Φ Γ marked _ _
  cases form <;> rw [tr] <;> simp only [hit,same,Bool.false_eq_true,↓reduceIte]

namespace ConstantPath
open BodyLayout.ConstantRows
open BodyLayout.PathVisit (home)
open BodyLimits.Failure (charge)

/-- At an atom row the recorded slot has precisely the literal's
layout. The name and expression spans are paid separately. -/
theorem atomReady {g : Graph} {model key : String} {h : History g model st}
    {phase : Phases h} {item : Check.ConstDef} {q : BodyLimits.ScanCx}
    {i job mark tid idx label labels} {raw : V}
    (visit : Visit st phase.declared key item (.mk (.path p) s))
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some (.mk (.path p) s))
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (trace : Trace d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
    (ty : raw.ty = .def_ tid)
    (note : (Check.noteRes p.span (.atom tid idx)).run (entering visit.before item) = .ok ((),z))
    (source : ConstantSource q s visit.result.ty) (read : RecordedLayout q s τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.path p) s)) = .ok ())
    (row : st.types[tid]? = some ⟨label,.atoms labels⟩) :
    Ready n Φ Γ {q.toCx with met := mark, locals := [], self := none} (.mk (.path p) s) τ := by
  have hit := atomRead visit selected assigned caller state name unit trace note scan
  obtain ⟨stored,plain⟩ := source.nominal trace ty (BodyLimits.Failure.valueSite scan).1
  have room : BodyLayout.valueBudget q n s ≠ 0 := fun h =>
    (BodyLayout.PathVisit.Issue.spent h).rejects .plain scan
  change n - charge q s - 1 ≠ 0 at room
  simp [charge,plain] at room
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  let cx := {q.toCx with met := mark, locals := [], self := none}
  have visible : st.opaqueTys.contains tid = false := by rw [Pass.noOpaque h]; rfl
  obtain ⟨layout,term⟩ := atomTerm (cx := cx) (p := p) (sp := s) (k := k)
    (Φ := Φ) (Γ := Γ) plain hit visible row
  unfold RecordedLayout at read
  rw [stored] at read
  change Front.lay q.st Front.layDepth (.def_ tid) = some τ at read
  rw [state,layout] at read
  cases read
  exact readyOfValue (by simp [_root_.Surface.Expr.k]) ⟨_,term⟩

/-- Both aliases and constructors need the intrinsic layout after
the conversion charge. Replay the lookup at either conversion marker. -/
theorem pathReady {q : BodyLimits.ScanCx} {mark} {result raw : V}
    (form : PathForm p kind)
    (trace : Trace d b (.mk kind s) w raw z result a)
    (source : ConstantSource q s result.ty) (read : RecordedLayout q s τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk kind s)) = .ok ())
    (lookup : ∀ k, n - charge q s = k+2 → Front.lay q.st Front.layDepth raw.ty = some τ →
      ∀ next, ∃ t, trPath (k+1) Φ Γ
        {q.toCx with met := next, locals := [], self := none} p.span s = .ok ⟨τ,t⟩) :
    Ready n Φ Γ {q.toCx with met := mark, locals := [], self := none} (.mk kind s) τ := by
  obtain ⟨src,stored,ok,pair⟩ := source
  have srcLayout : Front.lay q.st Front.layDepth src = some τ := by
    unfold RecordedLayout at read
    rwa [stored] at read
  have rawLayout := (trace.intrinsicLayout (st := q.st)).trans
    ((compatibleLayout ok).symm.trans srcLayout)
  have room : BodyLayout.valueBudget q n s ≠ 0 := fun h =>
    by cases form
       · exact (BodyLayout.PathVisit.Issue.spent h).rejects .plain scan
       · exact (BodyLayout.PathVisit.Issue.spent h).rejects .generic scan
  change n - charge q s - 1 ≠ 0 at room
  obtain ⟨k,paid⟩ : ∃ k, n - charge q s = k+2 := ⟨n - charge q s - 2,by omega⟩
  have term := lookup k paid rawLayout
  let cx := {q.toCx with met := mark, locals := [], self := none}
  change Ready n Φ Γ cx _ _
  change n - charge cx s = k+2 at paid
  cases want : cx.wantAtRec cx.unit s with
  | none =>
    simp [charge,want] at paid
    subst n
    apply readyOfValue (by cases form <;> simp [_root_.Surface.Expr.k])
    cases form <;> rw [tr,want] <;> exact term mark
  | some dst =>
    simp [charge,want] at paid
    obtain rfl : n = k+3 := by omega
    have inner : ∃ t, tr (k+2) Φ Γ {cx with met := some (cx.unit,s.lo,s.hi)}
        (.mk kind s) = .ok ⟨τ,t⟩ := by
      rw [PathForm.marked form want]
      exact term _
    by_cases same : cx.met = some (cx.unit,s.lo,s.hi)
    · rw [← same] at inner
      exact BodyRecords.Enclosing.more (by cases form <;> trivial) inner
    have site := (BodyLimits.Failure.valueSite scan).1
    have dstLayout := (compatibleLayout (pair dst site want).compatible).symm.trans srcLayout
    have parts : BodyRecords.PartsAt cx 64 src dst τ :=
      BodyRecords.PartsAt.ofSite (sc := q.toCx) (c := cx) (s := s) site stored want dstLayout
    exact readyOfValue (by cases form <;> simp [_root_.Surface.Expr.k])
      (parts.convert stored want dstLayout (by simpa using same) inner)

/-- Ordinary and specialized constructors share the translation of
the recorded payload slot, even when the expression was converted. -/
theorem nullaryReady {q : BodyLimits.ScanCx} {mark idx} {cs : List Check.Ctor} {result raw : V}
    (form : PathForm p kind)
    (trace : Trace d b (.mk kind s) w raw z result a)
    (source : ConstantSource q s result.ty) (read : RecordedLayout q s τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk kind s)) = .ok ())
    (hit : q.resAtRec q.unit p.span = some (.ctor raw.ty idx))
    (bound : idx < cs.length) (empty : cs[idx]!.fields.isEmpty = true)
    (rows : DeclaredCtors q.st raw.ty cs) :
    Ready n Φ Γ {q.toCx with met := mark, locals := [], self := none} (.mk kind s) τ := by
  refine pathReady form trace source read scan ?_
  intro k _ layout next
  let cx := {q.toCx with met := next, locals := [], self := none}
  obtain ⟨ts,payload,rfl,slot⟩ := DeclaredCtors.payload (c := cx) rows bound empty layout
  obtain ⟨tm,ok⟩ := nullaryAt (Φ := Φ) (Γ := Γ) slot
  change cx.resAtRec cx.unit p.span = some (.ctor raw.ty idx) at hit
  refine ⟨tm,?_⟩
  change trPath (k+1) Φ Γ cx _ _ = _
  rw [trPath]
  simp only [Cx.res,hit,Bind.bind,Except.bind,Pure.pure,Except.pure,payload,ok]

/-- The checked index selects a Boolean placeholder for a nullary
payload, including None in a converted option. -/
theorem ctorReady {g : Graph} {model key : String} {h : History g model st}
    {phase : Phases h} {item : Check.ConstDef} {q : BodyLimits.ScanCx}
    {i job mark depth idx cs} {raw : V} {u : St}
    (visit : Visit st phase.declared key item (.mk (.path p) s))
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some (.mk (.path p) s))
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (trace : Trace d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
    (pick : (Check.resolveCtorAt depth p (some (visit.before.constTys.get! key))).run
      (entering visit.before item) = .ok (some (raw.ty,idx),a))
    (decl : (Check.variantCtors raw.ty).run a = .ok (cs,u))
    (empty : (cs.getD [])[idx]!.fields.isEmpty = true)
    (note : (Check.noteRes p.span (.ctor raw.ty idx)).run u = .ok ((),z))
    (source : ConstantSource q s visit.result.ty) (read : RecordedLayout q s τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.path p) s)) = .ok ()) :
    Ready n Φ Γ {q.toCx with met := mark, locals := [], self := none} (.mk (.path p) s) τ := by
  obtain ⟨hit,bound,rows⟩ := ctorRead visit selected assigned caller state name unit
    trace pick decl note scan
  rw [← state] at rows
  exact nullaryReady .simple trace source read scan hit bound empty rows

/-- Replay a direct alias in the assignment environment. The only
remaining translation is the target's smaller destination scan. Its
committed type has the layout of the alias, even across a conversion. -/
theorem ready {g : Graph} {model key target : String} {h : History g model st}
    {phase : Phases h} {item : Check.ConstDef} {q : BodyLimits.ScanCx}
    {i job mark depth loc} {raw : V}
    (visit : Visit st phase.declared key item (.mk (.path p) s))
    (selected : BodyLimits.roots st = .ok rs) (assigned : item.value = some (.mk (.path p) s))
    (caller : At h i job) (state : q.st = st) (name : q.key = job.key)
    (unit : q.unit = item.valueUnit)
    (trace : Trace d (entering visit.before item) (.mk (.path p) s)
      (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
    (note : (Check.noteRes p.span (.const target)).run (entering visit.before item) = .ok ((),a))
    (lookup : (Check.constTyAt depth target loc).run a = .ok (raw.ty,z))
    (source : ConstantSource q s visit.result.ty) (read : RecordedLayout q s τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.path p) s)) = .ok ())
    (child : ∀ {i k row value t next} (other : Visit st phase.declared target row value),
      k < n → q.consts.contains target = false → q.st.consts.get? target = some row →
      row.value = some value → q.tyAtRec q.unit s = some t →
      Front.lay q.st Front.layDepth t = some τ →
      Front.lay q.st Front.layDepth (other.before.constTys.get! target) = some τ →
      BodyLimits.Failure.destination i (home q target row) k t value = .ok () →
      ∃ tm, trDest k Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := next} target row.valueUnit)
        t τ value = .ok tm) :
    Ready n Φ Γ {q.toCx with met := mark, locals := [], self := none} (.mk (.path p) s) τ := by
  obtain ⟨hit,cached⟩ := alias visit selected assigned caller state name unit trace note lookup scan
  refine pathReady .simple trace source read scan ?_
  intro k paid rawLayout next
  refine constantAtVisit scan paid hit read ?_
  intro i row value t free found body slot layout pass
  have final := found
  rw [state] at final
  obtain ⟨other⟩ := committed phase final body
  exact child other (by omega) free found body slot layout (by rw [cached other]; exact rawLayout) pass

/-- A successful terminal outside the literal inductions cannot
be a scanner leaf. A constant starts with a fresh, receiverless body.
The scanner rejects every tagged leaf at the expression site. -/
theorem noLeaf {declared key item j tag} {q : BodyLimits.ScanCx}
    (visit : Visit st declared key item x)
    (scan : BodyLimits.Failure.visit j q n (.value x) = .ok ())
    (nonBool : ¬ ConstantBoolChain x) (nonNumber : ¬ ConstantArithmeticChain x)
    (leaf : BodyLimits.Failure.Leaf x.k tag) : False := by
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at scan; contradiction
  | succ j =>
    cases tag with
    | some t =>
      obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
      obtain ⟨_,bad⟩ := BodyLimits.Failure.leafRun (d := j) leaf site room
      rw [scan] at bad
      contradiction
    | none =>
      obtain ⟨kind,s⟩ := x
      change BodyLimits.Failure.Leaf kind none at leaf
      cases leaf with
      | boolean => exact nonBool .literal
      | integer => exact nonNumber (.digits .pos)
      | negative => exact nonNumber (.digits .neg)
      | receiver =>
        obtain ⟨d,_,_,_,trace⟩ := traceExpr visit.run
        have body := trace.body
        cases d with
        | zero => rw [Check.exprBodyAt] at body; contradiction
        | succ d =>
          rw [Check.exprBodyAt.eq_def] at body
          dsimp only [_root_.Surface.Expr.k] at body
          obtain ⟨_,_,read,rest⟩ := bindRun body
          cases read
          contradiction

/-- Empty tuples have Boolean layout. They still pay for the
translator's list traversal after the expression step. -/
theorem emptyProduct {declared key item j mark} {q : BodyLimits.ScanCx}
    (visit : Visit st declared key item (.mk (.tuple []) s))
    (pairs : ConstantPairs q (.mk (.tuple []) s))
    (source : ConstantSource q s visit.result.ty) (read : RecordedLayout q s τ)
    (scan : BodyLimits.Failure.visit (j+1) q n (.value (.mk (.tuple []) s)) = .ok ()) :
    Ready n Φ Γ {q.toCx with met := mark, locals := [], self := none} (.mk (.tuple []) s) τ := by
  obtain ⟨d,_,_,_,trace⟩ := traceExpr visit.run
  have body := trace.body
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ d =>
    obtain ⟨_,items,ty⟩ := tupleRun body
    generalize tupleWants [] _ = hints at items
    cases items
    obtain ⟨src,stored,ok,_⟩ := source
    have exactLayout : Front.lay q.st Front.layDepth src = some .bool := by
      rw [compatibleLayout ok,← trace.intrinsicLayout,ty]
      rfl
    have eq : τ = Ty.bool := by
      unfold RecordedLayout at read
      rw [stored] at read
      exact Option.some.inj (read.symm.trans exactLayout)
    subst τ
    obtain ⟨site,room⟩ := BodyLimits.Failure.valueSite scan
    have plain := pairs.plain .boolean read site
    simp only [_root_.Surface.Expr.sp] at plain
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    cases k with
    | zero =>
      change (BodyLimits.site q s >>= fun _ =>
        BodyLimits.budget q s (1 - charge q s) "expression" >>= fun _ =>
        BodyLimits.budget q s (1 - charge q s - 1) "literal list") = .ok () at scan
      obtain ⟨_,_,rest⟩ := BodyLimits.splitRun scan
      obtain ⟨_,_,last⟩ := BodyLimits.splitRun rest
      simp [charge,plain] at last
      contradiction
    | succ k =>
      exact readyOfValue (by simp [_root_.Surface.Expr.k])
        (BodyRecords.emptyTuple (k := k) (Φ := Φ) (Γ := Γ)
          (cx := {q.toCx with met := mark, locals := [], self := none}) body plain).2.2

/-- Evidence for replaying one checked assignment expression. Keep
the checker interval and hint indexed by this occurrence. A nested
scope may change the locals, marker, depth and translation environment. -/
structure ValueInput (q : BodyLimits.ScanCx) (Γ : TyEnv) (c : Cx)
    (d : Nat) (b : St) (x : SExpr) (w : Option Check.Ty) (v : V) (z : St) (τ : Ty) : Prop where
  run : (Check.exprAt d x w).run b = .ok (v,z)
  good : Index.Good (Index.extent b) w
  region : ConstantRegion q b z x true
  pairs : ConstantPairs q x
  scope : BodyEntry.Scope b Γ c
  context : c = {q.toCx with locals := c.locals, self := none, met := c.met, tempDepth := c.tempDepth}
  layout : Front.lay q.st Front.layDepth v.ty = some τ

/-- An assignment starts with a fresh checker body, even when its
caller has locals or a receiver. Recover the result layout from the
retained slot rather than assuming the cache and result types agree. -/
theorem assignmentInput {declared key item mark} {q : BodyLimits.ScanCx}
    (visit : Visit st declared key item x)
    (region : ConstantRegion (home q key item) (entering visit.before item) visit.after x true)
    (pairs : ConstantPairs (home q key item) x)
    (read : RecordedLayout (home q key item) x.sp τ) :
    ValueInput (home q key item) Γ
      (BodyStmt.Picks.constantCx {q.toCx with met := mark} key item.valueUnit)
      checkDepth (entering visit.before item) x (some (visit.before.constTys.get! key))
      visit.result visit.after τ := by
  obtain ⟨_,stored,ok⟩ := region.read visit.run
  unfold RecordedLayout at read
  rw [stored] at read
  refine ⟨visit.run,visit.indices.2,region,pairs,?_,rfl,(compatibleLayout ok).symm.trans read⟩
  constructor
  · intro bad
    contradiction
  · intro name t info bad
    contradiction

mutual
/-- The remaining assignment is reached from this use by checked
constant reads. Each step changes to the supplying unit, pushes the
actual key and spends fuel. Keep the original cache type at the root. -/
inductive Route (st declared : St) (start : BodyLimits.ScanCx) (first : String)
    (initial : Check.Ty) (budget : Nat) : BodyLimits.ScanCx → String → Check.Ty → Nat → Prop where
  | root : Route st declared start first initial budget start first initial budget
  | alias {q : BodyLimits.ScanCx} {key row fuel k target depth loc}
      {s : Span} {p : _root_.Surface.Path} {raw : V} {a z : St}
      (visit : Visit st declared key row (.mk (.path p) s))
      (prior : Route st declared start first initial budget q key (visit.before.constTys.get! key) fuel)
      (found : q.st.consts.get? key = some row) (assigned : row.value = some (.mk (.path p) s))
      (trace : Trace (depth+2) (entering visit.before row) (.mk (.path p) s)
        (some (visit.before.constTys.get! key)) raw z visit.result visit.after)
      (write : (Check.noteRes p.span (.const target)).run (entering visit.before row) = .ok ((),a))
      (look : (Check.constTyAt depth target loc).run a = .ok (raw.ty,z))
      (free : (home q key row).consts.contains target = false) (less : k < fuel) :
      Route st declared start first initial budget (home q key row) target raw.ty k
  | nested {q Γ c b p s w v z τ n j k target depth loc raw a mid}
      (site : ValueSite st declared start first initial budget q Γ c (depth+4) b (.mk (.path p) s) w v z τ n)
      (input : ValueInput q Γ c (depth+4) b (.mk (.path p) s) w v z τ)
      (seen : BodyLimits.Failure.visit j q n (.value (.mk (.path p) s)) = .ok ())
      (trace : Trace (depth+2) b (.mk (.path p) s) w raw mid v z)
      (write : (Check.noteRes p.span (.const target)).run b = .ok ((),a))
      (look : (Check.constTyAt depth target loc).run a = .ok (raw.ty,mid))
      (resolved : q.resAtRec q.unit p.span = some (.const target))
      (free : q.consts.contains target = false) (less : k < n) :
      Route st declared start first initial budget {q with tempDepth := c.tempDepth} target raw.ty k

/-- A value job starts at the exact assigned tree left by destination
dispatch. Keep the original route and scan when entering a child. -/
inductive ValueSite (st declared : St) (start : BodyLimits.ScanCx) (first : String)
    (initial : Check.Ty) (budget : Nat) :
    BodyLimits.ScanCx → TyEnv → Cx → Nat → St → SExpr → Option Check.Ty → V → St → Ty → Nat → Prop where
  | assignment {q : BodyLimits.ScanCx} {key item value fuel j mark t Γ τ k}
      (visit : Visit st declared key item value)
      (route : Route st declared start first initial budget q key (visit.before.constTys.get! key) fuel)
      (state : q.st = st) (owner : q.key = start.key)
      (found : q.st.consts.get? key = some item) (assigned : item.value = some value)
      (cached : Front.lay st Front.layDepth (visit.before.constTys.get! key) = some τ)
      (scan : BodyLimits.Failure.destination j (home q key item) fuel t value = .ok ())
      (regular : BodyLimits.Failure.immediate (home q key item) value = false)
      (other : ∀ p s, value ≠ .mk (.path p) s)
      (nonGeneric : ∀ p args member s, value ≠ .mk (.genericPath p args member) s)
      (nonLeaf : ∀ tag, ¬ BodyLimits.Failure.Leaf value.k tag)
      (spent : fuel = k+2) :
      ValueSite st declared start first initial budget (home q key item) Γ
        (BodyStmt.Picks.constantCx {q.toCx with met := mark} key item.valueUnit)
        checkDepth (entering visit.before item) value (some (visit.before.constTys.get! key))
        visit.result visit.after τ k
  | operand {q Γ c d b kind s w v z τ k j x m mark y a σ}
      (parent : ValueSite st declared start first initial budget q Γ c (d+3) b (.mk kind s) w v z τ k)
      (input : ValueInput q Γ c (d+3) b (.mk kind s) w v z τ)
      (seen : BodyLimits.Failure.visit j q k (.value (.mk kind s)) = .ok ())
      (single : BodyLayout.Operand.Single kind x)
      (ordinary : ∀ i, kind ≠ .unary .neg (.mk (.int i) x.sp))
      (less : m < k) :
      ValueSite st declared start first initial budget q Γ
        {q.toCx with met := mark, tempDepth := c.tempDepth, locals := [], self := none}
        d b x none y a σ m
  | paired {q Γ c d b parent w v z τ k j l r i a x hint y u σ m mark Δ depth}
      (site : ValueSite st declared start first initial budget q Γ c d b parent w v z τ k)
      (input : ValueInput q Γ c d b parent w v z τ)
      (seen : BodyLimits.Failure.visit j q k (.value parent) = .ok ())
      (edge : PairEdge d b parent w v z l r i a x hint y u)
      (less : m < k) :
      ValueSite st declared start first initial budget q Δ
        {q.toCx with met := mark, tempDepth := depth, locals := [], self := none}
        i a x hint y u σ m
end

variable {declared : St} {start q : BodyLimits.ScanCx} {first : String}
  {initial : Check.Ty} {budget k : Nat}

/-- Even after alternating operand visits and aliases, the two steps
spent entering an assignment are never reclaimed. This bound is on
the original destination budget, independent of the current unit. -/
theorem ValueSite.fuel
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k) :
    k + 2 ≤ budget := by
  induction site using ValueSite.rec (motive_1 := fun _ _ _ fuel _ => fuel ≤ budget) with
  | root => exact Nat.le_refl _
  | alias _ _ _ _ _ _ _ _ less ih => exact Nat.le_trans (Nat.le_of_lt less) ih
  | nested _ _ _ _ _ _ _ _ less ih => omega
  | assignment _ _ _ _ _ _ _ _ _ _ _ _ spent ih => omega
  | operand _ _ _ _ _ less ih | paired _ _ _ _ less ih => omega

theorem ValueSite.origin
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k) :
    (∃ root key item, q = home root key item) ∧ c.locals = [] := by
  induction site using ValueSite.rec (motive_1 := fun _ _ _ _ _ => True) with
  | root | alias | nested => trivial
  | assignment => exact ⟨⟨_,_,_,rfl⟩,rfl⟩
  | operand _ _ _ _ _ _ ih | paired _ _ _ _ _ ih => exact ⟨ih.1,rfl⟩

theorem ValueSite.context
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ) :
    c = {q.toCx with met := c.met, tempDepth := c.tempDepth, locals := [], self := none} := by
  have eq := input.context
  rw [site.origin.2] at eq
  exact eq

/-- Keep the enclosing assignment, its owner and all trailing writes
together. A nested name pays at the name span, which may differ from
the expression slot supplied by ValueInput. -/
theorem ValueSite.interval
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ) :
    ∃ root key item tree fuel, ∃ visit : Visit st declared key item tree,
      Route st declared start first initial budget root key (visit.before.constTys.get! key) fuel ∧
      root.st = st ∧ root.key = start.key ∧ root.st.consts.get? key = some item ∧
      item.value = some tree ∧ q = home root key item ∧ k < fuel ∧
      Pass.Progress true (entering visit.before item) b ∧ Pass.Progress true z visit.after ∧
      BodyLayout.PathVisit.owner visit.after = BodyLayout.PathVisit.owner z ∧
      (∀ {name ty}, ConstantCache.Has name ty z → ConstantCache.Has name ty visit.after) ∧
      ∀ {pos}, (∀ i, ByRole.Cost pos (BodyLimits.Occurrence.visit i (.expr x)) 1 .resolution) →
        ByRole.Cost pos (BodyLimits.Occurrence.exprSites tree) 1 .resolution := by
  induction site using ValueSite.rec (motive_1 := fun _ _ _ _ _ => True) with
  | root | alias | nested => trivial
  | assignment visit route state same found assigned _ _ _ _ _ _ spent =>
    exact ⟨_,_,_,_,_,visit,route,state,same,found,assigned,rfl,by omega,.refl _,.refl _,
      rfl,fun hit => hit,fun paid => paid _⟩
  | paired _ outer _ edge less ih =>
    obtain ⟨root,key,item,tree,fuel,visit,route,state,same,found,assigned,eq,lt,pre,post,
      mode,cache,cost⟩ := ih outer
    obtain ⟨_,first,last,owner,keep,lift⟩ := edge.interval
    exact ⟨root,key,item,tree,fuel,visit,route,state,same,found,assigned,eq,Nat.lt_trans less lt,
      pre.trans first,last.trans post,mode.trans owner,fun hit => cache (keep hit),
      fun paid => cost (lift paid)⟩
  | @operand q Γ c d b kind s w v z τ k j x m mark y a σ parent outer seen form ordinary less ih =>
    obtain ⟨root,key,item,tree,fuel,visit,route,state,same,found,assigned,eq,lt,pre,post,
      mode,cache,cost⟩ := ih outer
    obtain ⟨i,raw,mid,levels,trace⟩ := traceExpr outer.run
    cases Nat.add_right_cancel (show (d+1)+2 = i+2 from levels)
    obtain ⟨_,checked⟩ := form.visit ordinary trace.body
    rw [input.run] at checked
    cases checked
    have run : BodyLayout.ValueRun (d+1) b (.mk kind s) w z := ⟨_,.inl outer.run⟩
    obtain ⟨later,owner⟩ := run.afterBody trace.body
    refine ⟨root,key,item,tree,fuel,visit,route,state,same,found,assigned,eq,Nat.lt_trans less lt,
      pre,later.trans post,mode.trans owner,fun hit => cache (ConstantCache.throughResult trace hit),?_⟩
    intro pos paid
    apply cost
    intro n
    cases n with
    | zero => intro _ _ bad; contradiction
    | succ n =>
      cases form <;> rw [BodyLimits.Occurrence.visit] <;>
        exact ByRole.Cost.seq (i := 0) ByRole.growsAdd (paid n)

/-- A name below the assignment root still resolves in the value
unit. Both the nested lookup and the referenced assignment deliver
their cache entry to the end of the same declaration pass. -/
theorem ValueSite.alias {g model} {h : History g model st} {phase : Phases h}
    {i job raw mid target depth idx loc}
    (site : ValueSite st phase.declared start first initial budget q Γ c d b (.mk (.path p) s) w v z τ k)
    (input : ValueInput q Γ c d b (.mk (.path p) s) w v z τ)
    (selected : BodyLimits.roots st = .ok rs) (caller : At h i job) (name : start.key = job.key)
    (trace : Trace depth b (.mk (.path p) s) w raw mid v z)
    (note : (Check.noteRes p.span (.const target)).run b = .ok ((),a))
    (lookup : (Check.constTyAt idx target loc).run a = .ok (raw.ty,mid))
    (scan : BodyLimits.Failure.visit (j+1) q k (.value (.mk (.path p) s)) = .ok ()) :
    q.resAtRec q.unit p.span = some (.const target) ∧
      ∀ {row value} (other : Visit st phase.declared target row value),
        other.before.constTys.get! target = raw.ty := by
  obtain ⟨root,key,item,tree,fuel,visit,_,state,same,_,assigned,rfl,_,pre,post,mode,cache,cost⟩ :=
    site.interval input
  constructor
  · obtain ⟨_,_,_,full⟩ := trace.continuation
    have run : BodyLayout.ValueRun depth b (.mk (.path p) s) w z := ⟨_,.inl full⟩
    obtain ⟨after,endMode⟩ := run.afterBody trace.body
    have later := ((Pass.step _).constTyAt _ _).progress (b := true) lookup
    have wrote := (BodyLayout.PathVisit.constOwner lookup).trans (BodyLayout.PathVisit.resOwner note)
    exact recorded visit selected assigned caller state (same.trans name) rfl
      (cost fun n => BodyLayout.PathVisit.Form.plain.resolutionCost n)
      pre note (later.trans (after.trans post)) (mode.trans (endMode.trans wrote))
      (Bool.eq_false_iff.mpr fun clash =>
        (BodyLayout.PathVisit.Issue.conflict clash).rejects .plain scan)
  · intro row value other
    apply ConstantCache.agree (st := phase.declared) lookup (ConstantCache.atAssignment other)
    · exact fun _ hit => ConstantCache.afterValues other hit
    · intro ty hit
      exact ConstantCache.rows visit.suffixChecks ConstantCache.valueRow
        (cache (ConstantCache.throughResult trace hit))

/-- Both translations spend the same fuel. A destination can follow
an alias in another unit or enter its checked tree. Value jobs keep
their own environment, recording interval and layout. -/
inductive Job (st declared : St) (start : BodyLimits.ScanCx) (first : String)
    (initial : Check.Ty) (budget : Nat) (Φ : FnTyEnv) : Nat → Prop → Prop where
  | destination {q : BodyLimits.ScanCx} {key item value fuel j mark t Γ τ}
      (visit : Visit st declared key item value)
      (route : Route st declared start first initial budget q key (visit.before.constTys.get! key) fuel)
      (state : q.st = st) (owner : q.key = start.key)
      (found : q.st.consts.get? key = some item) (assigned : item.value = some value)
      (cached : Front.lay st Front.layDepth (visit.before.constTys.get! key) = some τ)
      (layout : Front.lay q.st Front.layDepth t = some τ)
      (scan : BodyLimits.Failure.destination j (home q key item) fuel t value = .ok ()) :
      Job st declared start first initial budget Φ fuel
        (∃ tm, trDest fuel Φ Γ (BodyStmt.Picks.constantCx {q.toCx with met := mark} key item.valueUnit)
          t τ value = .ok tm)
  | value {q Γ c d b x w v z τ k j : _}
      (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
      (input : ValueInput q Γ c d b x w v z τ)
      (seen : BodyLimits.Failure.visit j q k (.value x) = .ok ()) :
      Job st declared start first initial budget Φ k (Ready k Φ Γ c x τ)

def Smaller (st declared : St) (start : BodyLimits.ScanCx) (first : String)
    (initial : Check.Ty) (budget : Nat) (Φ : FnTyEnv) (fuel : Nat) : Prop :=
  ∀ k, k < fuel → ∀ {result : Prop}, Job st declared start first initial budget Φ k result → result

/-- Use the smaller-job hypothesis at the exact checker level and
state requested by the operator. No assumption about other runs of
the same operand is needed. -/
theorem Smaller.single {kind}
    (ih : Smaller st declared start first initial budget Φ k)
    (site : ValueSite st declared start first initial budget q Γ c d b (.mk kind s) w v z τ k)
    (input : ValueInput q Γ c d b (.mk kind s) w v z τ)
    (seen : BodyLimits.Failure.visit j q k (.value (.mk kind s)) = .ok ())
    (single : BodyLayout.Operand.Single kind x)
    (ordinary : ∀ i, kind ≠ .unary .neg (.mk (.int i) x.sp))
    (step : SingleStep q Φ Γ x (.mk kind s)) :
    Ready k Φ Γ c (.mk kind s) τ := by
  rw [site.context input]
  apply step input.run input.good input.region input.pairs input.layout seen
  intro i y a σ depth m mark levels less run region pairs layout passed
  subst d
  refine ih m less (.value (.operand site input seen single ordinary less)
    ⟨run,Index.Good.none,region,pairs,?_,rfl,layout⟩ passed)
  have scope := input.scope
  rw [site.context input] at scope
  exact ⟨scope.receiver,scope.visible⟩

/-- The constant branch of a checked path. The source and destination
states are those of the enclosing value job. -/
inductive AliasRead (b : St) (w : Option Check.Ty) (v : V) (z : St) : Nat → SExpr → Prop where
  | path {depth raw mid p s target loc a}
      (trace : Trace (depth+2) b (.mk (.path p) s) w raw mid v z)
      (note : (Check.noteRes p.span (.const target)).run b = .ok ((),a))
      (lookup : (Check.constTyAt depth target loc).run a = .ok (raw.ty,mid)) :
      AliasRead b w v z (depth+4) (.mk (.path p) s)

/-- Generated temporaries change the translation depth at a nested
constant read. Normalizing the two scans gives the identical visit,
including the active keys and supplying checker state. -/
theorem atDepth {depth : Nat}
    (seen : BodyLimits.Failure.visit j q k (.value x) = .ok ()) :
    BodyLimits.Failure.visit j {q with tempDepth := depth} k (.value x) = .ok () := by
  have same : BodyLimits.Failure.visit j {q with tempDepth := depth} =
      BodyLimits.Failure.visit j q :=
    (congrFun (VisitScan.normalVisit j) {q with tempDepth := depth}).symm.trans
      (congrFun (VisitScan.normalVisit j) q)
  rwa [same]

/-- An operand can return to destination checking in a different
unit and at a different layout from the original constant. -/
theorem Smaller.alias {g model} {h : History g model st} {phase : Phases h} {i job}
    (ih : Smaller st phase.declared start first initial budget Φ k)
    (selected : BodyLimits.roots st = .ok rs) (caller : At h i job) (name : start.key = job.key)
    (site : ValueSite st phase.declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ)
    (seen : BodyLimits.Failure.visit j q k (.value x) = .ok ())
    (alias : AliasRead b w v z d x) : Ready k Φ Γ c x τ := by
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at seen; contradiction
  | succ j =>
    cases alias with
    | @path depth raw mid p s target loc a trace note lookup =>
      obtain ⟨hit,cached⟩ := site.alias input selected caller name trace note lookup seen
      obtain ⟨root,key,item,_,_,_,_,state,owner,_,_,rfl,_⟩ := site.interval input
      have read := input.region.resultLayout input.run input.layout
      obtain ⟨src,stored,ok,pair⟩ := ConstantPairs.source input.pairs input.region input.run
      have source : ConstantSource { (home root key item).toCx with tempDepth := c.tempDepth } s v.ty :=
        ⟨src,stored,ok,fun dst _ => pair dst (BodyLimits.Failure.valueSite seen).1⟩
      have deeper := atDepth (depth := c.tempDepth) seen
      rw [site.context input]
      apply pathReady (q := {home root key item with tempDepth := c.tempDepth}) .simple trace
        source read deeper
      intro m paid rawLayout next
      apply constantAtVisit deeper paid hit read
      intro idx row value t free found assigned _ layout pass
      have final : st.consts.get? target = some row := by rw [← state]; exact found
      obtain ⟨other⟩ := committed phase final assigned
      have less : m < k := by omega
      have route := Route.nested site input seen trace note lookup hit free less
      rw [← cached other] at route
      have actual : Front.lay st Front.layDepth (other.before.constTys.get! target) = some τ := by
        rw [cached other,← state]
        exact rawLayout
      exact ih m less (.destination other route state owner found assigned actual layout pass)

/-- Assignment operands have no visible source names. A generated
binder in the translation environment cannot hide a checker binding,
even at the intermediate state of the second operand. -/
theorem ValueSite.childScope {Δ : TyEnv} {depth mark} {a : St}
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ)
    (body : a.body = b.body) :
    BodyEntry.Scope a Δ
      {q.toCx with met := mark, tempDepth := depth, locals := [], self := none} := by
  have scope := input.scope
  rw [site.context input] at scope
  constructor
  · rw [body]
    intro has
    obtain ⟨_,_,bad,_⟩ := scope.receiver has
    contradiction
  · rw [body]
    intro name ty info lookup
    obtain ⟨_,_,bad,_⟩ := scope.visible name ty info lookup
    rcases bad with localName | ⟨_,_,receiver⟩ <;> contradiction

/-- Both operands return to the same fuel induction. Use their own
checker hints, intermediate states and scanner allowances. -/
theorem Smaller.children {l r Δ childDepth}
    (ih : Smaller st declared start first initial budget Φ k)
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ)
    (seen : BodyLimits.Failure.visit j q k (.value x) = .ok ()) :
    PairChildren q Φ Δ d b x w v z l r k childDepth := by
  intro i a e hint y u σ depth m mark edge less run good region pairs layout passed
  exact ih m less (.value (.paired site input seen edge less)
    ⟨run,good,region,pairs,site.childScope input edge.interval.1,rfl,layout⟩ passed)

theorem Smaller.pair {l r}
    (ih : Smaller st declared start first initial budget Φ k)
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ)
    (seen : BodyLimits.Failure.visit j q k (.value x) = .ok ())
    (step : PairStep q Φ Γ l r x) : Ready k Φ Γ c x τ := by
  rw [site.context input]
  exact step input.run input.good input.region input.pairs input.layout seen
    (ih.children site input seen)

/-- Equality and less-or-equal accept more than one domain. Recover
the type returned by this particular pair check before choosing the
replay rule. The enclosing result type alone is always Boolean. -/
inductive ComparisonVisit (d : Nat) (b : St) (w : Option Check.Ty) (v : V) (z : St) :
    SExpr → Check.Ty → Prop where
  | checked {op l r s i raw a p other mid} (kind : ComparisonOp op)
      (levels : d = i+6) (trace : Trace (i+4) b (.mk (.binary op l r) s) w raw a v z)
      (out : raw.ty = .bool)
      (pair : (Check.pairAt (i+1) l r).run b = .ok ((p,other),mid))
      (post : (Check.binaryValuesAt (i+1) op p other s).run mid = .ok (raw,a)) :
      ComparisonVisit d b w v z (.mk (.binary op l r) s) p.ty

theorem comparisonVisit {op l r}
    (kind : ComparisonOp op)
    (run : (Check.exprAt d (.mk (.binary op l r) s) w).run b = .ok (v,z)) :
    ∃ t, ComparisonVisit d b w v z (.mk (.binary op l r) s) t := by
  obtain ⟨i,raw,a,levels,trace⟩ := traceExpr run
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    have shape : raw.ty = .bool ∧ ∃ j, i = j+3 := by
      rcases kind with equal | rfl
      · obtain ⟨out,j,_,_,_,eq,_⟩ := equalityRun equal body
        exact ⟨out,j,eq⟩
      obtain ⟨out,j,_,_,_,eq,_⟩ := lessRun body
      exact ⟨out,j,eq⟩
    obtain ⟨out,j,rfl⟩ := shape
    have dispatch : UsesPair op l w := .inr (.inl kind)
    obtain ⟨_,_,_,pair,post⟩ := dispatch.body body
    exact ⟨_,.checked kind levels trace out pair post⟩

/-- No syntactic restriction on the operands. In particular either
side can be a projection or an alias to another assignment. -/
theorem Smaller.comparison {domain t}
    (ih : Smaller st declared start first initial budget Φ k)
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ)
    (seen : BodyLimits.Failure.visit j q k (.value x) = .ok ())
    (visit : ComparisonVisit d b w v z x domain)
    (numeric : scalar domain = some t) : Ready k Φ Γ c x τ := by
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at seen; contradiction
  | succ j =>
    cases visit with
    | @checked op l r s i raw a p other mid kind levels trace out pair post =>
      have layout := trace.intrinsicLayout.trans input.layout
      rw [out] at layout
      cases Option.some.inj (show some Ty.bool = some τ from layout)
      obtain ⟨_,_,runs,lt,rt⟩ := (pairRun pair numeric).atExit (pairOrder pair)
      have result : BinaryResult d b w v z l r i mid (.mk (.binary op l r) s) :=
        .checked levels (.inr (.inl kind)) trace pair post
      obtain ⟨one,two⟩ := runs.inputs result ((input.region.body trace).beforeBinary post)
      rw [site.context input]
      exact PairInput.compare (.inr kind) one two lt rt (input.region.resultLayout input.run input.layout)
        input.pairs seen (ih.children site input seen)

def ComparisonForm (x : SExpr) : Prop :=
  ∃ op l r s, x = .mk (.binary op l r) s ∧ ComparisonOp op

/-- The intrinsic check has the same recording tail at either hint.
When its body is unchanged, the unhinted expected check is an identity
at exactly the sibling exit. No conversion is added. -/
theorem intrinsicUnhinted
    (inner : (Check.exprInnerAt (d-1) x w).run b = .ok (v,z))
    (same : (Check.exprBodyAt (d-2) x w).run b = (Check.exprBodyAt (d-2) x none).run b) :
    (Check.exprAt d x none).run b = .ok (v,z) := by
  match d with
  | 0 | 1 => rw [show _ - 1 = 0 from rfl,Check.exprInnerAt] at inner; contradiction
  | d+2 =>
    change (Check.exprInnerAt (d+1) x w).run b = _ at inner
    change (Check.exprBodyAt d x w).run b = (Check.exprBodyAt d x none).run b at same
    have bare : (Check.exprInnerAt (d+1) x none).run b = .ok (v,z) := by
      rw [Check.exprInnerAt,StateT.run_bind] at inner ⊢
      rw [same] at inner
      exact inner
    rw [Check.exprAt,StateT.run_bind,bare,BodyHistory.okBind]
    rfl

/-- These forms never inspect the outer expected type. Their nested
checks still use precisely the hints chosen by the checker. -/
def IgnoresHint (x : SExpr) : Prop :=
  match x.k with
  | .component .. | .field .. | .index .. | .method .. | .genericPath ..
  | .bool .. | .charLit .. | .strLit .. | .bitVec .. | .hole | .selfValue
  | .any .. | .random .. | .within .. | .try_ .. | .lambda .. | .closure ..
  | .range .. | .quant .. => True
  | _ => False

theorem ignoresHint (form : IgnoresHint x) :
    Check.exprBodyAt d x w = Check.exprBodyAt d x none := by
  cases d with
  | zero => rw [Check.exprBodyAt,Check.exprBodyAt]
  | succ d =>
    obtain ⟨kind,s⟩ := x
    cases kind <;> try exact False.elim form
    all_goals try (rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def]; rfl)
    case any bs _ => cases bs <;> rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def] <;> rfl
    rename_i quant _ _
    cases quant <;> rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def] <;> rfl

/-- Local and constant resolution precede contextual atoms and
constructors. Once the scoped name is a constant, changing the hint
cannot affect either the result or the resulting checker state. -/
theorem constHint {p : _root_.Surface.Path} {unit : Nat} {name : Ident}
    (home : (Check.scopedPath p).run b = .ok ((unit,[name]),b))
    (found : b.consts.contains (b.units[unit]!.pre ++ name.text) = true) :
    (Check.exprBodyAt d (.mk (.path p) s) w).run b =
      (Check.exprBodyAt d (.mk (.path p) s) none).run b := by
  match d with
  | 0 => rw [Check.exprBodyAt,Check.exprBodyAt]
  | 1 =>
    rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def]
    simp only [_root_.Surface.Expr.k,Check.pathExprAt]
  | d+2 =>
    rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def]
    dsimp only [_root_.Surface.Expr.k]
    rw [Check.pathExprAt.eq_def,Check.pathExprAt.eq_def]
    dsimp only
    split
    · simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure]
      split
      · rfl
      · simp only [StateT.run_bind,home,BodyHistory.okBind,StateT.run_get,pure_bind,found,↓reduceIte]
    · simp only [StateT.run_bind,home,BodyHistory.okBind,StateT.run_get,pure_bind,found,↓reduceIte]

/-- A constructor selected using an option hint either has the
hinted type itself or is selected at the identical exit without it.
A miss also replays, including qualified alias lookup. -/
theorem optionLookup {p : _root_.Surface.Path} {elem result}
    (pick : (Check.resolveCtorAt d p (some (.option elem))).run b = .ok (result,a))
    (other : ∀ i, result ≠ some (.option elem,i)) :
    (Check.resolveCtorAt d p none).run b = .ok (result,a) := by
  cases d with
  | zero => rw [Check.resolveCtorAt] at pick; contradiction
  | succ d =>
    have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
    rw [Check.resolveCtorAt.eq_def] at pick ⊢
    simp only [StateT.run_bind,scope,okBind,StateT.run_get,pure_bind] at pick ⊢
    generalize Check.scopedPath.go b b.cur p.segments = pair at pick ⊢
    obtain ⟨unit,xs⟩ := pair
    match xs with
    | [] | _::_::_::_ => exact pick
    | [x] =>
      simp only [StateT.run_bind,BodyStmt.Guard.variantRun,okBind,BodyStmt.Guard.variants] at pick
      split at pick
      · cases pick; exact (other _ rfl).elim
      · exact pick
    | [_,_] =>
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at pick ⊢
      split at pick <;> rename_i found <;> simp only [found,↓reduceIte] <;> exact pick

/-- Once bare lookup succeeds, any option hint preserves that lookup.
A singleton None or Some would have failed bare lookup, and the
qualified branch uses the same alias evaluation under every option. -/
theorem optionRehint {p : _root_.Surface.Path} {result}
    (pick : (Check.resolveCtorAt d p none).run b = .ok (result,a)) (elem : Check.Ty) :
    (Check.resolveCtorAt d p (some (.option elem))).run b = .ok (result,a) := by
  cases d with
  | zero => rw [Check.resolveCtorAt] at pick; contradiction
  | succ d =>
    have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
    rw [Check.resolveCtorAt.eq_def] at pick ⊢
    simp only [StateT.run_bind,scope,okBind,StateT.run_get,pure_bind] at pick ⊢
    generalize Check.scopedPath.go b b.cur p.segments = pair at pick ⊢
    obtain ⟨unit,xs⟩ := pair
    match xs with
    | [] | _::_::_::_ => exact pick
    | [x] =>
      dsimp only at pick
      split at pick
      · obtain ⟨_,_,bad,_⟩ := bindRun pick; contradiction
      rename_i miss
      have both := miss
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at both
      simp only [StateT.run_bind,BodyStmt.Guard.variantRun,okBind,BodyStmt.Guard.variants]
      have skip : ([⟨"None",[]⟩,⟨"Some",[⟨"0",elem⟩]⟩] : List Check.Ctor).findIdx?
          (·.name == x.text) = none := by
        simp [List.findIdx?_eq_none_iff,Ne.symm both.1,Ne.symm both.2]
      simp only [skip,miss]
      exact pick
    | [_,_] =>
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at pick ⊢
      split at pick <;> rename_i found <;> simp only [found,↓reduceIte] <;> exact pick

theorem optionCtorRun {p : _root_.Surface.Path} {elem t i}
    (pick : (Check.resolveCtorAt d p (some (.option elem))).run b = .ok (some (t,i),a))
    (other : t ≠ .option elem) :
    (Check.resolveCtorAt d p none).run b = .ok (some (t,i),a) := by
  apply optionLookup pick
  intro j eq
  cases eq
  exact other rfl

/-- An option hint leaves local, constant and atom lookup unchanged.
If the constructor returns a different type, its lookup also agrees,
so the enclosing path runs to the same exit with no hint. -/
theorem optionPathRun {p : _root_.Surface.Path} {elem t i} {a b : St}
    (pick : (Check.resolveCtorAt d p (some (.option elem))).run b = .ok (some (t,i),a))
    (other : t ≠ .option elem) :
    (Check.pathExprAt (d+1) p (some (.option elem))).run b =
      (Check.pathExprAt (d+1) p none).run b := by
  rw [Check.pathExprAt.eq_def,Check.pathExprAt.eq_def]
  dsimp -zeta only
  extract_lets constTy resolveCtor site name missing needType notAtom ctor atom global bareCtor bareAtom bareGlobal
  have ctorRun : (ctor ()).run b = (bareCtor ()).run b := by
    unfold ctor bareCtor resolveCtor
    rw [StateT.run_bind,StateT.run_bind,pick,optionCtorRun pick other]
  have atomRun : (atom ()).run b = (bareAtom ()).run b := by
    unfold atom bareAtom
    split
    · simp only [StateT.run_bind,StateT.run_get,pure_bind]
      split
      · simp only [StateT.run_bind,StateT.run_get,pure_bind]
        repeat' first | exact ctorRun | rfl | split
      · exact ctorRun
    · exact ctorRun
  have globalRun : (global ()).run b = (bareGlobal ()).run b := by
    have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
    unfold global bareGlobal
    simp only [StateT.run_bind,scope,BodyHistory.okBind]
    split
    · simp only [StateT.run_bind,StateT.run_get,pure_bind]
      split
      · rfl
      · exact atomRun
    · exact atomRun
  split
  · simp only [Check.lookup,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure]
    split
    · rfl
    · exact globalRun
  · exact globalRun

theorem nominalExit (id : Nat) (t : Check.Ty) : Check.needsCoerce (.def_ id) t = false := by
  cases t <;> try rfl
  rw [Check.needsCoerce.eq_def]
  split <;> rfl

/-- Nominal constructors do not convert. The remaining constructor
selection can only convert to a different option type. -/
theorem ctorTarget {p src t i}
    (pick : (Check.resolveCtorAt d p (some t)).run b = .ok (some (src,i),a))
    (need : Check.needsCoerce src t = true) :
    ∃ elem, t = .option elem ∧ src ≠ .option elem := by
  cases d with
  | zero => rw [Check.resolveCtorAt] at pick; contradiction
  | succ d =>
    have option : ∃ elem, src = .option elem := by
      have nominal : ∀ id, src ≠ .def_ id := by
        intro id eq
        rw [eq,nominalExit] at need
        contradiction
      cases BodyLayout.RecordVisit.tag pick with
      | globalIndex => exact (nominal _ rfl).elim
      | localIndex decl _ =>
        cases src <;> try contradiction
        case def_ => exact (nominal _ rfl).elim
        case option => exact ⟨_,rfl⟩
    have target : ∃ elem, t = .option elem := by
      obtain ⟨elem,eq⟩ := option
      rw [eq,Check.needsCoerce.eq_def] at need
      cases t <;> simp [Check.narrowsToNat] at need ⊢
    obtain ⟨elem,rfl⟩ := target
    refine ⟨elem,rfl,?_⟩
    intro eq
    rw [eq,Check.needsCoerce.eq_def,beq_self_eq_true] at need
    contradiction

/-- No path both depends on a sibling hint and needs a coercion.
The only possible contextual type is an option. Returning the hint
needs no conversion, and every other selection replays without it. -/
theorem siblingPath {t : Check.Ty} {p : _root_.Surface.Path}
    (scope : BodyEntry.Scope b Γ {c with locals := [], self := none})
    (inner : (Check.exprInnerAt (d-1) (.mk (.path p) s) (some t)).run b = .ok (v,z))
    (need : Check.needsCoerce v.ty t = true)
    (depends : (Check.exprBodyAt (d-2) (.mk (.path p) s) (some t)).run b ≠
      (Check.exprBodyAt (d-2) (.mk (.path p) s) none).run b) :
    False := by
  match d with
  | 0 | 1 => rw [show _ - 1 = 0 from rfl,Check.exprInnerAt] at inner; contradiction
  | d+2 =>
    change (Check.exprInnerAt (d+1) _ _).run b = _ at inner
    obtain ⟨_,body⟩ := innerRun inner
    match d with
    | 0 => rw [Check.exprBodyAt] at body; contradiction
    | 1 =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k,Check.pathExprAt.eq_def] at body
      contradiction
    | d+2 =>
      cases pathRun body with
      | local_ _ visible _ =>
        obtain ⟨_,_,names,_⟩ := scope.visible _ _ _ visible
        rcases names with name | ⟨_,_,receiver⟩ <;> contradiction
      | const home name found _ _ =>
        rw [name] at found
        exact (depends (constHint home found)).elim
      | atom _ _ _ ty _ _ => rw [ty,nominalExit] at need; contradiction
      | ctor pick _ _ _ =>
        obtain ⟨_,rfl,other⟩ := ctorTarget pick need
        apply depends
        change (Check.exprBodyAt (d+2) _ _).run b = (Check.exprBodyAt (d+2) _ _).run b
        rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def]
        exact optionPathRun pick other

/-- A full check consumes the requested conversion. Compatible sequences
cannot need an element conversion, even though coerceTy leaves them alone. -/
theorem checkedExit {t : Check.Ty} (run : (Check.exprAt d x (some t)).run b = .ok (v,z)) :
    Check.needsCoerce v.ty t = false := by
  obtain ⟨_,raw,_,_,trace⟩ := traceExpr run
  have ok := trace.accepts t rfl
  rw [show v = Check.coerce raw t from trace.resultEq]
  have same : Check.needsCoerce t t = false := by
    rw [Check.needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  unfold Check.coerce
  cases need : Check.needsCoerce raw.ty t with
  | false => exact need
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true,↓reduceIte]
    split
    · rename_i narrow
      have eq := eq_of_beq (Bool.and_eq_true_iff.mp narrow).2
      subst t
      split <;> first | exact same | split <;> exact same
    · rename_i narrow
      have target : Check.coerceTy raw.ty t = t := by
        generalize raw.ty = u at need ok narrow ⊢
        unfold Check.coerceTy
        simp only [need,Bool.not_true,Bool.false_eq_true,↓reduceIte,narrow]
        rw [Check.needsCoerce.eq_def] at need
        split at need
        · contradiction
        · rename_i diff
          split at need <;> try rfl
          · rw [Check.compatible.eq_def, ite_eq_right diff] at ok
            simp [Check.isInt,need] at ok
          · contradiction
      change Check.needsCoerce (Check.coerceTy raw.ty t) t = false
      rwa [target]

theorem checkedItems {ts : List Check.Ty} {xs vs}
    (items : Items d b xs (ts.map some) z vs) :
    Check.needsCoerceAny (vs.map (·.ty)) ts = false := by
  induction ts generalizing b xs vs with
  | nil => cases items; rfl
  | cons t ts ih =>
    cases items with
    | cons run rest =>
      simp only [List.map_cons,Check.needsCoerceAny,checkedExit run,ih rest,Bool.false_or]

/-- Sibling checks cannot convert a collection literal at its root.
Tuple, set and map checks already consume the hint internally. A sequence
conversion would violate element compatibility. -/
def CollectionLiteralKind : _root_.Surface.ExprKind → Prop
  | .tuple .. | .set .. | .seq .. | .map .. => True
  | _ => False

theorem collectionExit {kind t}
    (form : CollectionLiteralKind kind)
    (body : (Check.exprBodyAt (d+1) (.mk kind s) (some t)).run b = .ok (v,z))
    (ok : Check.compatible v.ty t = true) :
    Check.needsCoerce v.ty t = false := by
  cases kind <;> try exact False.elim form
  case tuple xs =>
    obtain ⟨vs,items,ty⟩ := tupleRun body
    rw [ty]
    cases t <;> try rfl
    rename_i ts
    rw [Check.needsCoerce.eq_def]
    split
    · rfl
    · change ((vs.map (·.ty)).length == ts.length && Check.needsCoerceAny (vs.map (·.ty)) ts) = false
      simp only [tupleWants] at items
      split at items
      · rw [checkedItems items,Bool.and_false]
      · rename_i diff
        have len : ∀ {a b xs ws vs}, Items d a xs ws b vs → vs.length = xs.length := by
          intro a b xs ws vs h
          induction h with
          | nil => rfl
          | cons _ _ ih => exact congrArg Nat.succ ih
        simp [len items,Ne.symm (mt (beq_iff_eq.mpr) diff)]
  case set => exact BodyQuant.setNoCoerce body t rfl
  case map => exact BodyQuant.mapNoCoerce body t rfl
  case seq xs =>
    rw [Check.exprBodyAt.eq_def] at body
    cases xs with
    | nil =>
      simp only [_root_.Surface.Expr.k,List.isEmpty_nil,↓reduceIte] at body
      cases body
      rw [Check.needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
    | cons x xs =>
      simp only [_root_.Surface.Expr.k,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at body
      obtain ⟨⟨_,ty⟩,_,_,last⟩ := BodyHistory.bindRun body
      cases last
      change Check.needsCoerce (.seq ty) t = false
      change Check.compatible (.seq ty) t = true at ok
      cases t <;> try rfl
      rw [Check.compatible.eq_def] at ok
      rw [Check.needsCoerce.eq_def]
      split
      · rfl
      · rename_i diff
        rw [ite_eq_right diff] at ok
        change (Check.compatible ty _ && !Check.needsCoerce ty _) = true at ok
        simpa [Check.narrowsToNat] using (Bool.and_eq_true_iff.mp ok).2

theorem siblingCollection {t}
    (inner : (Check.exprInnerAt d x (some t)).run b = .ok (v,z))
    (ok : Check.compatible v.ty t = true)
    (need : Check.needsCoerce v.ty t = true) : ¬ CollectionLiteralKind x.k := by
  obtain ⟨kind,s⟩ := x
  intro form
  cases d with
  | zero => rw [Check.exprInnerAt] at inner; contradiction
  | succ d =>
    obtain ⟨_,body⟩ := innerRun inner
    cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ d => exact Bool.noConfusion (need.symm.trans (collectionExit form body ok))

/-- A block with a hint finishes with a full check of its tail. The
wrapper for a nonempty statement list drops literal data but keeps the type. -/
theorem checkedBlockExit {blk t}
    (run : (Check.blockAt d blk (some t)).run b = .ok (v,z)) :
    Check.needsCoerce v.ty t = false := by
  obtain ⟨xs,e,s⟩ := blk
  cases d with
  | zero => rw [Check.blockAt] at run; contradiction
  | succ d =>
    rw [BodyStmt.blockRun] at run
    obtain ⟨_,_,_,body,_⟩ := BodyHistory.scopeRun run
    obtain ⟨y,_,check,ret⟩ := BodyHistory.bindRun body
    have exit : ∀ {a u ss}, (BodyStmt.values d (some t) ss e).run a = .ok (y,u) →
        Check.needsCoerce y.ty t = false := by
      intro a u ss h
      induction ss generalizing a with
      | nil =>
        simp only [BodyStmt.values,List.forIn_nil,pure_bind] at h
        exact checkedExit h
      | cons _ _ ih => exact ih (BodyStmt.valuesCons h).choose_spec.2
    cases ret
    split <;> exact exit check

/-- The element is checked after all binders and the optional filter.
The full element check consumes any matching set or sequence hint. -/
theorem collectExit (seq : Bool) {bs g t}
    (run : (Check.exprBodyAt (d+1)
      (.mk (BodyLayout.BinderVisit.collect seq x bs g) s) (some t)).run b = .ok (v,z)) :
    Check.needsCoerce v.ty t = false := by
  cases seq <;> rw [Check.exprBodyAt.eq_def] at run <;>
    dsimp only [BodyLayout.BinderVisit.collect,_root_.Surface.Expr.k,Bool.false_eq_true,↓reduceIte] at run
  all_goals
    obtain ⟨_,_,_,body,_⟩ := BodyHistory.scopeRun run
    obtain ⟨_,_,_,rest⟩ := BodyHistory.bindRun body
    cases g <;> dsimp only at rest
    case' some => obtain ⟨_,_,_,rest⟩ := BodyHistory.bindRun rest
  all_goals
    obtain ⟨_,_,item,ret⟩ := BodyHistory.bindRun rest
    cases ret
    cases t <;> try rfl
    have plain := checkedExit item
    rw [Check.needsCoerce.eq_def]
    split
    · rfl
    · exact plain

/-- Singleton and tuple binders can infer their key types differently.
Both check the projected value against the same value hint. -/
theorem mapProjection {key bs t}
    (run : (Check.mapOfAt d key x bs (some t) s).run b = .ok (v,z)) :
    ∃ kt a y u, (Check.exprAt (d-1) x
      (match t with | .map _ vt => some vt | _ => none)).run a = .ok (y,u) ∧
      v.ty = .map kt y.ty := by
  cases d with
  | zero => rw [Check.mapOfAt] at run; contradiction
  | succ d =>
    rw [Check.mapOfAt.eq_def] at run
    dsimp only at run
    have finish : ∀ (kt : Check.Ty) (a u : St),
        (do
          let y ← Check.exprAt d x
            (match some t with | some (.map k vt) => (some k,some vt) | _ => (none,none)).2
          pure ({ty := .map kt y.ty} : V) : Check.M V).run a = .ok (v,u) →
        ∃ kt a y u, (Check.exprAt d x
          (match t with | .map _ vt => some vt | _ => none)).run a = .ok (y,u) ∧
          v.ty = .map kt y.ty := by
      intro kt a u tail
      obtain ⟨y,_,item,ret⟩ := BodyHistory.bindRun tail
      cases ret
      refine ⟨kt,a,y,u,?_,rfl⟩
      cases t <;> exact item
    split at run
    case' h_1 =>
      split at run
      case' h_1 =>
        split at run
        · obtain ⟨_,_,_,inside,_⟩ := BodyHistory.scopeRun run
          obtain ⟨kt,_,_,more⟩ := BodyHistory.bindRun inside
          obtain ⟨⟨⟩,_,_,rest⟩ := BodyHistory.bindRun more
          obtain ⟨⟨⟩,_,_,tail⟩ := BodyHistory.bindRun rest
          exact finish kt _ _ tail
    all_goals
      split at run
      · obtain ⟨_,_,_,inside,_⟩ := BodyHistory.scopeRun run
        obtain ⟨kt,_,_,more⟩ := BodyHistory.bindRun inside
        split at more
        · obtain ⟨⟨⟩,_,_,rest⟩ := BodyHistory.bindRun more
          obtain ⟨⟨⟩,_,_,tail⟩ := BodyHistory.bindRun rest
          exact finish kt _ _ tail
        · contradiction
      · contradiction

theorem mapOfExit {key bs t}
    (run : (Check.mapOfAt d key x bs (some t) s).run b = .ok (v,z))
    (ok : Check.compatible v.ty t = true) : Check.needsCoerce v.ty t = false := by
  obtain ⟨kt,a,y,u,item,ty⟩ := mapProjection run
  rw [ty] at ok ⊢
  cases t <;> try rfl
  rename_i k vt
  rw [Check.needsCoerce.eq_def]
  split
  · rfl
  · rename_i diff
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    change (Check.compatible kt k && !Check.needsCoerce kt k && Check.compatible y.ty vt) = true at ok
    have keyOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    change (Check.needsCoerce kt k || Check.needsCoerce y.ty vt) = false
    simpa [checkedExit item] using keyOk

/-- Numeric literals only inspect bit-vector, float or rational hints.
None of those types can be the destination of a pending conversion. -/
def NumericForm : _root_.Surface.ExprKind → Prop
  | .int .. | .floatLit .. | .unary .. => True
  | _ => False

theorem numericHint {src t : Check.Ty} (need : Check.needsCoerce src t = true)
    (form : NumericForm x.k) :
    Check.exprBodyAt d x (some t) = Check.exprBodyAt d x none := by
  have bv : ∀ n sp, Check.bvWant n (some t) sp = Check.bvWant n none sp := by
    intro n sp
    cases t <;> try rfl
    cases src <;> try contradiction
    rw [Check.needsCoerce.eq_def] at need
    split at need <;> contradiction
  have dec : ∀ raw, Check.decimalType? raw (some t) = Check.decimalType? raw none := by
    intro raw
    cases t <;> try rfl
    all_goals cases src <;> try contradiction
    rw [Check.needsCoerce.eq_def] at need
    split at need <;> contradiction
  cases d with
  | zero => rw [Check.exprBodyAt,Check.exprBodyAt]
  | succ d =>
    obtain ⟨kind,s⟩ := x
    cases kind <;> try exact False.elim form
    all_goals
      rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def]
      simp only [_root_.Surface.Expr.k,bv,dec]

/-- When the arm loop starts with a target, it never seeds a sibling
join. The result before expectedV is already the requested type. -/
theorem matchExit {xs t}
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) (some t)).run b = .ok (v,z)) :
    Check.needsCoerce v.ty t = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,joined,_⟩ := BodyRecords.valueMatchTrace run
  have same : t = v.ty := Option.some.inj joined
  rw [same,Check.needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]

theorem guardedRefused {xs q}
    (seen : BodyLimits.Failure.expected d q n (.mk (.guardedMatch x xs) s) = .ok ()) :
    False := by
  have regular : BodyLimits.Failure.immediate q.toCx (.mk (.guardedMatch x xs) s) = false := by
    unfold BodyLimits.Failure.immediate
    dsimp only [_root_.Surface.Expr.k]
    split <;> first | rfl | contradiction
  obtain ⟨i,m,_,_,visit⟩ := BodyRecords.expectedValueStart seen regular
  have site := BodyLimits.Failure.valueSite visit
  obtain ⟨_,bad⟩ := BodyLimits.Failure.leafRun (d := i) (c := q)
    (e := .mk (.guardedMatch x xs) s) .guarded site.1 site.2
  rw [visit] at bad
  contradiction

/-- Only the four typed operators pass a collection hint to their
operands. All other binary checks can use the unhinted run verbatim. -/
theorem binaryHint {op l r t}
    (miss : ¬ (TypedOp op ∧ Check.isSetOrSeq t = true)) :
    Check.binaryAt d op l r (some t) s = Check.binaryAt d op l r none s := by
  cases d with
  | zero => rw [Check.binaryAt,Check.binaryAt]
  | succ d =>
    have simple : Check.defaultBinaryAt d op l r (some t) s =
        Check.defaultBinaryAt d op l r none s := by
      cases d with
      | zero => rw [Check.defaultBinaryAt,Check.defaultBinaryAt]
      | succ d =>
        rw [Check.defaultBinaryAt.eq_def,Check.defaultBinaryAt.eq_def]
        cases op <;> try rfl
        all_goals
          have off : Check.isSetOrSeq t = false := Bool.eq_false_iff.mpr fun h =>
            miss ⟨by constructor,h⟩
          simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,off,Bool.true_and,
            Bool.false_eq_true,↓reduceIte]
    rw [Check.binaryAt.eq_def,Check.binaryAt.eq_def]
    cases op <;> try rfl
    all_goals
      first
      | exact simple
      | simp only [simple]
    all_goals
      have off : Check.isSetOrSeq t = false := Bool.eq_false_iff.mpr fun h =>
        miss ⟨by constructor,h⟩
      cases d with
      | zero => rw [Check.typedChainAt,Check.typedChainAt]
      | succ d =>
        rw [Check.typedChainAt.eq_def,Check.typedChainAt.eq_def]
        simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,off,
          Bool.false_eq_true,↓reduceIte]

theorem binaryPending {op l r t u}
    (ok : Check.compatible u t = true) (need : Check.needsCoerce u t = true)
    (depends : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) (some t)).run b ≠
      (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) none).run b) :
    TypedOp op ∧ ∃ y, t = .set y := by
  have both : TypedOp op ∧ Check.isSetOrSeq t = true := by
    apply Classical.byContradiction
    intro miss
    apply depends
    rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def]
    exact congrArg (fun f : Check.M V => f.run b) (binaryHint miss)
  refine ⟨both.1,?_⟩
  have kept := both.2
  cases t <;> try contradiction
  case set y => exact ⟨y,rfl⟩
  cases u <;> try contradiction
  rw [Check.needsCoerce.eq_def] at need
  split at need
  · contradiction
  · rename_i diff
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    simp [Check.narrowsToNat] at need
    simp [Check.isInt,need] at ok

/-- A sibling hint has no remaining Nat leaves, even inside tuples. -/
theorem siblingFixed (t : Check.Ty) : Check.siblingTy (Check.siblingTy t) = Check.siblingTy t := by
  induction t using Check.siblingTy.induct
  case case6 ts ih =>
    simp only [Check.siblingTy,List.map_map]
    exact congrArg Check.Ty.tuple (List.map_congr_left ih)
  case case7 t h₁ h₂ h₃ h₄ h₅ h₆ =>
    have eq : Check.siblingTy t = t := by
      rw [Check.siblingTy.eq_def]
      split <;> first | rfl | (exfalso; solve_by_elim)
    rw [eq,eq]
  all_goals simp_all only [Check.siblingTy]

/-- Widening the accumulator of a union cannot introduce a coercion
to a hint already widened by the enclosing comparison. -/
theorem widenExit {u t : Check.Ty} (fixed : Check.siblingTy t = t)
    (plain : Check.needsCoerce u t = false) :
    Check.needsCoerce (Check.siblingTy u) t = false := by
  induction u using Check.siblingTy.induct generalizing t
  case case7 u h₁ h₂ h₃ h₄ h₅ h₆ =>
    rw [Check.siblingTy.eq_def]
    split <;> first | exact plain | (exfalso; solve_by_elim)
  all_goals cases t <;> (rw [Check.siblingTy.eq_def] <;> try rfl)
  case case1.nat => rw [Check.siblingTy] at fixed; contradiction
  all_goals
    rw [Check.needsCoerce.eq_def] at plain
    split at plain
    · rename_i eq
      have same := (congrArg Check.siblingTy (eq_of_beq eq)).trans fixed
      rw [Check.siblingTy.eq_def] at same
      rw [same,Check.needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  all_goals
    simp only [Check.siblingTy,Check.narrowsToNat,Bool.false_and,Bool.false_eq_true,
      ↓reduceIte] at plain fixed
    try contradiction
  all_goals
    dsimp only
    rw [Check.needsCoerce.eq_def]
    split
    · rfl
  all_goals simp only [Check.narrowsToNat,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  · rename_i _ ih _ _ _
    exact ih (Check.Ty.set.inj fixed) plain
  · rename_i _ ih _ _ _
    exact ih (Check.Ty.seq.inj fixed) plain
  · rename_i _ _ ik iv _ _ _ _
    obtain ⟨fk,fv⟩ := Check.Ty.map.inj fixed
    obtain ⟨pk,pv⟩ := Bool.or_eq_false_iff.mp plain
    exact Bool.or_eq_false_iff.mpr ⟨ik fk pk,iv fv pv⟩
  · rename_i xs ih ys before after
    have stable := Check.Ty.tuple.inj fixed
    rw [List.length_map]
    cases eq : xs.length == ys.length with
    | false => rfl
    | true =>
      rw [eq,Bool.true_and] at plain
      rw [Bool.true_and]
      clear eq fixed before after
      induction xs generalizing ys with
      | nil => rfl
      | cons x xs tail =>
        cases ys with
        | nil => rfl
        | cons y ys =>
          obtain ⟨fy,fs⟩ := List.cons.inj stable
          rw [Check.needsCoerceAny,Bool.or_eq_false_iff] at plain
          rw [List.map_cons,Check.needsCoerceAny,Bool.or_eq_false_iff]
          exact ⟨ih x (.head _) fy plain.1,tail (fun a h => ih a (.tail _ h)) ys plain.2 fs⟩

/-- The set result is the old accumulator type or its sibling widening.
Concatenation cannot successfully consume a set accumulator. -/
theorem setStep {op q t y} {p : V}
    (kind : TypedOp op) (shape : p.ty = Check.Ty.set y)
    (plain : Check.needsCoerce p.ty (Check.siblingTy (.set t)) = false)
    (run : (Check.binaryValuesAt d op p q s).run b = .ok (v,z)) :
    (∃ y, v.ty = .set y) ∧ Check.needsCoerce v.ty (Check.siblingTy (.set t)) = false := by
  have widened := widenExit (siblingFixed (.set t)) plain
  rw [shape] at plain widened
  cases d with
  | zero => rw [Check.binaryValuesAt] at run; contradiction
  | succ d =>
    rw [Check.binaryValuesAt.eq_def] at run
    dsimp only at run
    rw [shape] at run
    cases kind <;>
      simp only [Check.isBv,Check.isDecimal,Check.isInt,↓reduceIte,
        Bool.false_eq_true,pure_bind] at run
    case concat =>
      obtain ⟨_,_,fail,_⟩ := BodyHistory.bindRun run
      obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun fail
      contradiction
    all_goals repeat' split at run
    all_goals
      cases run
      first
      | exact ⟨⟨_,rfl⟩,plain⟩
      | exact ⟨⟨_,Check.siblingTy.eq_def _⟩,widened⟩

theorem checkedSet {t}
    (run : (Check.exprAt d x (some (.set t))).run b = .ok (v,z)) :
    ∃ y, v.ty = .set y := by
  obtain ⟨_,raw,_,_,trace⟩ := traceExpr run
  have ok := trace.accepts _ rfl
  rw [show v = Check.coerce raw (.set t) from trace.resultEq]
  cases eq : raw.ty <;> rw [eq] at ok <;> try contradiction
  unfold Check.coerce
  simp only [eq,Check.coerceTy,Check.narrowsToNat,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split
  · exact ⟨_,eq⟩
  · exact ⟨_,rfl⟩

/-- The first pair receives the widened set hint. Each further pair
uses the previous accumulator, even if a union changed its element type. -/
theorem setSpine {op t} (kind : TypedOp op)
    (spine : TypedOp.Spine op d (some (Check.siblingTy (.set t))) b x v z) :
    (∃ y, v.ty = .set y) ∧ Check.needsCoerce v.ty (Check.siblingTy (.set t)) = false := by
  have probe : Check.operandTy op (Check.siblingTy (.set t)) = Check.siblingTy (.set t) := by
    cases kind <;> cases t <;> simp only [Check.siblingTy,Check.operandTy,Check.probeTy]
  have keep : Check.isSetOrSeq (Check.siblingTy (.set t)) = true := by rw [Check.siblingTy]; rfl
  induction spine with
  | start _ pair combine =>
    simp only [TypedOp.first,Option.map_some,Option.getD_some,probe,
      keep,↓reduceIte] at pair
    obtain ⟨_,_,left,rest⟩ := BodyHistory.bindRun pair
    obtain ⟨_,_,_,ret⟩ := BodyHistory.bindRun rest
    cases ret
    have plain := checkedExit left
    rw [Check.siblingTy] at left
    obtain ⟨_,shape⟩ := checkedSet left
    exact setStep kind shape plain combine
  | extend _ pair combine ih =>
    simp only [TypedOp.next,Option.map_some,Option.getD_some,
      keep,↓reduceIte] at pair
    obtain ⟨_,_,_,ret⟩ := BodyHistory.bindRun pair
    cases ret
    exact setStep kind ih.1.choose_spec ih.2 combine

theorem binaryExit {op l r left}
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) (some (Check.siblingTy left))).run b =
      .ok (v,z))
    (ok : Check.compatible v.ty (Check.siblingTy left) = true)
    (depends : (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) (some (Check.siblingTy left))).run b ≠
      (Check.exprBodyAt (d+1) (.mk (.binary op l r) s) none).run b) :
    Check.needsCoerce v.ty (Check.siblingTy left) = false := by
  cases need : Check.needsCoerce v.ty (Check.siblingTy left) with
  | false => rfl
  | true =>
    obtain ⟨kind,_,shape⟩ := binaryPending ok need depends
    cases left <;> simp [Check.siblingTy] at shape
    obtain ⟨_,_,spine⟩ := TypedOp.recover kind run
    exact need.symm.trans (setSpine kind spine).2

/-- Skip an identical prefix of two checker runs, keeping the actual
value and state supplied to both continuations. -/
theorem replayBind {α : Type} {f : Check.M α} {g h : α → Check.M V}
    (run : (f >>= g).run b = .ok (v,z))
    (next : ∀ x a, (g x).run a = .ok (v,z) → (h x).run a = .ok (v,z)) :
    (f >>= h).run b = .ok (v,z) := by
  obtain ⟨x,a,hit,rest⟩ := BodyHistory.bindRun run
  rw [StateT.run_bind,hit,BodyHistory.okBind]
  exact next x a rest

/-- An option hint cannot select a generic struct owner. On the variant
fallback it either supplies the result type or leaves constructor lookup
unchanged. In the latter case the fields run from exactly the same state. -/
theorem optionStructRun {p args gs base elem}
    (run : (Check.structExprAt (d+1) p args gs base (some (.option elem)) s).run b = .ok (v,z))
    (other : v.ty ≠ .option elem) :
    (Check.structExprAt (d+1) p args gs base none s).run b = .ok (v,z) := by
  rw [Check.structExprAt.eq_def] at run ⊢
  dsimp -zeta only at run ⊢
  extract_lets -underBinder +onlyGivenNames expr path resolve valueOf selfName go at run
  extract_lets -underBinder +onlyGivenNames go'
  have cont : ∀ this a, (go this).run a = .ok (v,z) → (go' this).run a = .ok (v,z) := by
    intro this a hit
    dsimp -zeta only [go,go'] at hit ⊢
    extract_lets -underBinder +onlyGivenNames build at hit
    extract_lets -underBinder +onlyGivenNames build'
    have finish : ∀ named u, (build named).run u = .ok (v,z) → (build' named).run u = .ok (v,z) := by
      intro named u body
      dsimp -zeta only [build,build'] at body ⊢
      extract_lets -underBinder +onlyGivenNames variant at body
      extract_lets -underBinder +onlyGivenNames variant'
      have fallback {u} : (variant ()).run u = .ok (v,z) → (variant' ()).run u = .ok (v,z) := by
        intro checked
        dsimp only [variant,variant',resolve] at checked ⊢
        obtain ⟨_,mid,pick,tail⟩ := BodyHistory.bindRun checked
        split at tail
        · rename_i t i
          have afterPick := tail
          split at tail
          · obtain ⟨_,_,bad,_⟩ := BodyHistory.bindRun tail; contradiction
          obtain ⟨_,_,_,rows⟩ := BodyHistory.bindRun tail
          obtain ⟨_,_,_,last⟩ := BodyHistory.bindRun rows
          split at last
          · obtain ⟨_,_,bad,_⟩ := BodyHistory.bindRun last; contradiction
          obtain ⟨⟨⟩,_,_,ret⟩ := BodyHistory.bindRun last
          cases ret
          rw [StateT.run_bind,optionCtorRun pick other,BodyHistory.okBind]
          exact afterPick
        · contradiction
      clear_value variant variant'
      cases named with
      | none => exact fallback body
      | some pair =>
        obtain ⟨id,name⟩ := pair
        dsimp only at body ⊢
        refine replayBind body ?_
        intro info m rest
        split at rest <;> first | exact rest | exact fallback rest
    clear_value build build'
    cases empty : args.isEmpty <;>
      simp only [empty,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at hit ⊢
    repeat' first
      | exact finish _ _ hit
      | (split at hit <;> try (rename_i h; first | rw [ite_eq_left h] | rw [ite_eq_right h]))
      | (refine replayBind hit ?_; intro y next hit)
  clear_value go go' selfName
  cases selfName <;> dsimp only at run ⊢
  · exact replayBind run cont
  · refine replayBind run ?_
    intro st u body
    split at body <;> exact replayBind body cont


theorem structExit {p args gs base t}
    (run : (Check.exprBodyAt (d+1) (.mk (.struct p args gs base) s) (some t)).run b = .ok (v,z))
    (depends : (Check.exprBodyAt (d+1) (.mk (.struct p args gs base) s) (some t)).run b ≠
      (Check.exprBodyAt (d+1) (.mk (.struct p args gs base) s) none).run b) :
    Check.needsCoerce v.ty t = false := by
  rw [Check.exprBodyAt.eq_def] at run
  rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def] at depends
  dsimp only [_root_.Surface.Expr.k] at run depends
  cases d with
  | zero => rw [Check.structExprAt] at run; contradiction
  | succ d =>
    cases (BodyRecords.structChecks run).1 with
    | record => exact nominalExit _ _
    | variant _ pick _ _ _ _ =>
      cases need : Check.needsCoerce _ t with
      | false => rfl
      | true =>
        obtain ⟨_,rfl,other⟩ := ctorTarget pick need
        exact (depends (run.trans (optionStructRun run other).symm)).elim

/-- A hint that can require coercion is never nominal. Outside options
it leaves both constructor lookup and the special Some call unchanged. -/
theorem callHint {src t : Check.Ty} {args}
    (need : Check.needsCoerce src t = true)
    (miss : ∀ elem, t ≠ .option elem) :
    Check.callExprAt d x args (some t) s = Check.callExprAt d x args none s := by
  have nominal : ∀ id, t ≠ .def_ id := by
    rintro id rfl
    cases src <;> try contradiction
    rw [Check.needsCoerce.eq_def] at need
    split at need <;> contradiction
  cases d with
  | zero => rw [Check.callExprAt,Check.callExprAt]
  | succ d =>
    have ctor : ∀ p, Check.resolveCtorAt d p (some t) = Check.resolveCtorAt d p none := by
      intro p
      cases d with
      | zero => rw [Check.resolveCtorAt,Check.resolveCtorAt]
      | succ d =>
        rw [Check.resolveCtorAt.eq_def,Check.resolveCtorAt.eq_def]
        cases t <;> first
          | exact (nominal _ rfl).elim
          | exact (miss _ rfl).elim
          | rfl
    rw [Check.callExprAt.eq_def,Check.callExprAt.eq_def]
    simp only [ctor]
    cases t <;> first | exact (miss _ rfl).elim | rfl

theorem callPending {args src t}
    (need : Check.needsCoerce src t = true)
    (depends : (Check.exprBodyAt (d+1) (.mk (.call x args) s) (some t)).run b ≠
      (Check.exprBodyAt (d+1) (.mk (.call x args) s) none).run b) :
    (∃ elem, t = .option elem) ∧ ∃ p, x.k = .path p := by
  rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def] at depends
  dsimp only [_root_.Surface.Expr.k] at depends
  constructor
  · apply Classical.byContradiction
    intro miss
    exact depends (by rw [callHint need (fun _ eq => miss ⟨_,eq⟩)])
  cases d with
  | zero => rw [Check.callExprAt,Check.callExprAt] at depends; contradiction
  | succ d =>
    rw [Check.callExprAt.eq_def,Check.callExprAt.eq_def] at depends
    obtain ⟨kind,sp⟩ := x
    cases kind <;> try exact (depends rfl).elim
    case path => exact ⟨_,rfl⟩

/-- An option hint can be replaced by another option, or dropped
outside the two spellings of inferred Some. Unless lookup returns
the original hint, constructor hits and misses resume at the same state. -/
theorem optionCallRun {p : _root_.Surface.Path} {sp args elem}
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) args (some (.option elem)) s).run b =
      .ok (v,z))
    (other : v.ty ≠ .option elem)
    (target : Option Check.Ty)
    (ordinary : target = none →
      (Check.pathText p == "Some" || Check.pathText p == "Option::Some") = false) :
    (Check.callExprAt (d+1) (.mk (.path p) sp) args (target.map Check.Ty.option) s).run b = .ok (v,z) := by
  rw [Check.callExprAt.eq_def] at run ⊢
  dsimp only [_root_.Surface.Expr.k] at run ⊢
  simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at run ⊢
  refine replayBind run ?_
  intro unit u rest
  refine replayBind rest ?_
  intro scalar m main
  split at main
  · rename_i yes
    rw [ite_eq_left yes]
    exact main
  rename_i no
  rw [ite_eq_right no]
  split at main <;> try exact main
  split
  case' h_2 =>
    rename_i miss
    have empty : target = none := by
      cases target with
      | none => rfl
      | some => exact (miss _ rfl).elim
    rw [ordinary empty]
  all_goals
    simp only [Bool.not_true,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    refine replayBind main ?_
    intro key a hit
    refine replayBind hit ?_
    intro st c body
    split at body
    · rename_i absent
      rw [ite_eq_left absent]
      obtain ⟨res,next,pick,tail⟩ := BodyHistory.bindRun body
      have diff : ∀ i, res ≠ some (.option elem,i) := by
        rintro i rfl
        dsimp only at tail
        obtain ⟨_,_,_,rows⟩ := BodyHistory.bindRun tail
        obtain ⟨_,_,_,note⟩ := BodyHistory.bindRun rows
        obtain ⟨_,_,_,ret⟩ := BodyHistory.bindRun note
        cases ret
        exact other rfl
      have replay : (Check.resolveCtorAt d p (target.map Check.Ty.option)).run c = .ok (res,next) := by
        cases target with
        | none => exact optionLookup pick diff
        | some y => exact optionRehint (optionLookup pick diff) y
      rw [StateT.run_bind,replay,BodyHistory.okBind]
      exact tail
    · rename_i found
      rw [ite_eq_right found]
      exact body

theorem callShadow {args t}
    (run : (Check.exprBodyAt (d+1) (.mk (.call x args) s) (some t)).run b = .ok (v,z))
    (need : Check.needsCoerce v.ty t = true)
    (depends : (Check.exprBodyAt (d+1) (.mk (.call x args) s) (some t)).run b ≠
      (Check.exprBodyAt (d+1) (.mk (.call x args) s) none).run b) :
    (∃ elem, t = .option elem) ∧
      ∃ p, x.k = .path p ∧ Check.pathText p ∈ ["Some","Option::Some"] := by
  obtain ⟨⟨elem,rfl⟩,p,path⟩ := callPending need depends
  refine ⟨⟨elem,rfl⟩,p,path,?_⟩
  obtain ⟨kind,sp⟩ := x
  cases path
  have other : v.ty ≠ .option elem := by
    intro eq
    rw [eq,Check.needsCoerce.eq_def,beq_self_eq_true] at need
    contradiction
  rw [Check.exprBodyAt.eq_def] at run
  rw [Check.exprBodyAt.eq_def,Check.exprBodyAt.eq_def] at depends
  dsimp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.callExprAt] at run; contradiction
  | succ d =>
    cases test : (Check.pathText p == "Some" || Check.pathText p == "Option::Some") with
    | true => simpa using test
    | false => exact (depends (run.trans (optionCallRun run other none (fun _ => test)).symm)).elim

/-- A bare constructor lookup can change the state only by forcing
a qualified alias whose exact entry was absent from the cache. -/
def ColdAlias (b : St) (p : _root_.Surface.Path) : Prop :=
  ∃ u tn name target home,
    Check.scopedPath.go b b.cur p.segments = (u,[tn,name]) ∧
    let key := b.units[u]!.pre ++ tn.text
    b.names.get? key = some (.alias target home) ∧ b.aliasTys.get? key = none

theorem lookupChange {p : _root_.Surface.Path} {result}
    (pick : (Check.resolveCtorAt d p none).run b = .ok (result,a))
    (changed : a ≠ b) : ColdAlias b p := by
  cases d with
  | zero => rw [Check.resolveCtorAt] at pick; contradiction
  | succ d =>
    have scope : (Check.scopedPath p).run b = .ok (Check.scopedPath.go b b.cur p.segments,b) := rfl
    rw [Check.resolveCtorAt.eq_def] at pick
    simp only [StateT.run_bind,scope,okBind,StateT.run_get,pure_bind] at pick
    generalize path : Check.scopedPath.go b b.cur p.segments = pair at pick
    obtain ⟨unit,xs⟩ := pair
    match xs with
    | [] | _::_::_::_ => cases pick; contradiction
    | [_] =>
      dsimp only at pick
      repeat' first
        | contradiction
        | (obtain ⟨_,_,bad,_⟩ := bindRun pick; contradiction)
        | split at pick
        | simp only [StateT.run_bind,StateT.run_get,pure_bind] at pick
        | (cases pick; contradiction)
    | [tn,name] =>
      simp only [StateT.run_bind,StateT.run_get,pure_bind] at pick
      split at pick <;> simp only [StateT.run_bind,StateT.run_get,pure_bind] at pick
      all_goals
        split at pick
        case' h_2 =>
          rename_i target home found
          cases cached : b.aliasTys.get? (b.units[unit]!.pre ++ tn.text) with
          | none => exact ⟨_,_,_,_,_,path,found,cached⟩
          | some t =>
            cases d with
            | zero =>
              rw [StateT.run_bind,Check.typeNamedAt] at pick
              contradiction
            | succ d =>
              rw [StateT.run_bind,Pass.aliasCached found cached tn d,okBind,
                StateT.run_bind,BodyStmt.Guard.variantRun,okBind] at pick
              repeat' first | contradiction | split at pick | (cases pick; contradiction)
      all_goals
        try rw [StateT.run_bind,BodyStmt.Guard.variantRun,okBind] at pick
        repeat' first | contradiction | split at pick | (cases pick; contradiction)

/-- In the absence of a callable, a converting result requires a
successful constructor lookup even with no option hint. This rules
out a scoped singleton Some, including names reached via an import. -/
theorem bareLookup {p : _root_.Surface.Path} {i hit} {xid : Ident}
    (run : (Check.resolveCtorAt d p none).run b = .ok (hit,z))
    (scope : Check.scopedPath.go b b.cur p.segments = (i,[xid]))
    (name : xid.text = "Some") : False := by
  cases d with
  | zero => rw [Check.resolveCtorAt] at run; contradiction
  | succ d =>
    have read : (Check.scopedPath p).run b = .ok ((i,[xid]),b) := by
      rw [← scope]
      rfl
    rw [Check.resolveCtorAt.eq_def] at run
    simp only [StateT.run_bind,read,okBind,StateT.run_get,pure_bind,name,beq_self_eq_true,
      Bool.or_true,↓reduceIte] at run
    contradiction

/-- Move the entry of the operand interval past the actual constructor
lookup. The lookup protects every expression slot, including slots that
the operand skips, and the exit and source walk stay fixed. -/
theorem afterLookup {q : BodyLimits.ScanCx} {p hit}
    (reg : ConstantRegion q b z x true)
    (pick : (Check.resolveCtorAt d p none).run b = .ok (hit,a)) :
    ConstantRegion q a z x true := by
  have before := ((Pass.step d).resolveCtorAt _ _).progress (b := true) pick
  have valid := ((Index.step d).resolveCtorAt _ _ Index.Good.none
    (Index.Extent.refl _) reg.slots.valid pick).2.1
  refine ⟨⟨reg.slots.registry,reg.slots.ready,valid,before.cur.trans reg.slots.home,
    reg.slots.tables,?_⟩,?_⟩
  · intro y u site full
    refine reg.slots.keep ⟨site.later,site.cost,?_⟩ full
    intro mode n k start active room
    exact site.protect (((Slots.step d).resolveCtorAt _ _ start pick).1)
      (before.record.trans active) room
  · intro y cost proper keep
    apply reg.vacant (y := y) cost proper
    intro mode n start room
    exact keep (((Slots.step d).resolveCtorAt _ _ start pick).1) room

/-- A constructor type is indexed at the lookup exit even when
evaluating a qualified alias first records a range there. -/
theorem lookupIndex {p ty i}
    (valid : Index.State (Index.extent b) b)
    (pick : (Check.resolveCtorAt d p none).run b = .ok (some (ty,i),a)) :
    Index.Good (Index.extent a) ty := by
  have hit := ((Index.step d).resolveCtorAt _ _ Index.Good.none
    (Index.Extent.refl _) valid pick).2.2
  exact Index.Good.first (Index.Good.unsome hit)

/-- Repeating a qualified lookup uses the alias entry installed by the
first run. Neither the constructor choice nor the exit changes. -/
theorem lookupAgain {p hit}
    (cold : ColdAlias b p)
    (pick : (Check.resolveCtorAt d p none).run b = .ok (hit,a)) :
    (Check.resolveCtorAt d p none).run a = .ok (hit,a) := by
  obtain ⟨u,tn,name,target,home,path,decl,_⟩ := cold
  cases d with
  | zero => rw [Check.resolveCtorAt] at pick; contradiction
  | succ d =>
    have pr := ((Pass.step (d+1)).resolveCtorAt _ _).progress (b := true) pick
    have tab := pr.tables rfl
    have scope : (Check.scopedPath p).run b = .ok ((u,[tn,name]),b) := by rw [← path]; rfl
    have read : (Check.scopedPath p).run a = .ok ((u,[tn,name]),a) := by
      rw [← path,← BodyStmt.Guard.scopeEq tab.units,← pr.cur]
      rfl
    rw [Check.resolveCtorAt.eq_def] at pick ⊢
    simp only [StateT.run_bind,scope,read,okBind,StateT.run_get,pure_bind,
      tab.units,tab.generic] at pick ⊢
    split at pick <;> rename_i flag
    all_goals
      simp only [flag,Bool.false_eq_true,↓reduceIte,StateT.run_bind,StateT.run_get,pure_bind,tab.names,decl] at pick ⊢
      cases alias : (Check.typeNamedAt d (b.units[u]!.pre ++ tn.text) tn).run b
      · rw [alias] at pick; contradiction
      rename_i pair
      obtain ⟨ty,m⟩ := pair
      rw [alias,okBind,BodyStmt.Guard.variantRun,okBind] at pick
      have same : m = a := by repeat' first | contradiction | split at pick | (cases pick; rfl)
      subst m
      cases d with
      | zero => rw [Check.typeNamedAt] at alias; contradiction
      | succ n =>
        obtain ⟨_,_,_,cached⟩ := Pass.aliasRun (Pass.step n).bareAliasStepAt (Pass.step n).tyAt alias
        have again := Pass.aliasCached (s := a) (by rw [tab.names]; exact decl)
          (cached _ _ decl) tn n
        rw [again,okBind,BodyStmt.Guard.variantRun,okBind]
        exact pick

/-- Qualification still selects the same callable key after looking
through an alias, including the plain implementation override. -/
theorem qualifyAfter {p key hit}
    (qual : (Check.qualify p).run b = .ok (key,b))
    (pick : (Check.resolveCtorAt d p none).run b = .ok (hit,a)) :
    (Check.qualify p).run a = .ok (key,a) := by
  have pr := ((Pass.step d).resolveCtorAt _ _).progress (b := true) pick
  have env := pr.toEffect.env
  have read (st : St) : (Check.scopedPath p).run st =
      .ok (Check.scopedPath.go st st.cur p.segments,st) := rfl
  simp only [Check.qualify,StateT.run_bind,read,okBind,BodyStmt.Guard.scopeEq env.units,
    pr.cur] at qual ⊢
  repeat' first
    | (split <;> rename_i h <;> simp only [h,↓reduceIte] at qual ⊢)
    | simp only [StateT.run_bind,StateT.run_get,pure_bind,env.plain,env.units] at qual ⊢
    | (cases qual; rfl)

/-- Shift an option call to its cached lookup exit. A miss can
immediately use a function installed during lookup. For a constructor
hit the caller must exclude a new callable shadowing that constructor. -/
theorem callAfter {p : _root_.Surface.Path} {sp args elem key hit}
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) args (some (.option elem)) s).run b =
      .ok (v,z))
    (name : Check.pathText p ∈ ["Some","Option::Some"])
    (qual : (Check.qualify p).run b = .ok (key,b))
    (absent : b.callables.contains key = false)
    (cold : ColdAlias b p)
    (pick : (Check.resolveCtorAt d p none).run b = .ok (hit,a))
    (clear : a.callables.contains key = true → hit = none)
    (y : Check.Ty) :
    (Check.callExprAt (d+1) (.mk (.path p) sp) args (some (.option y)) s).run a = .ok (v,z) := by
  have later := qualifyAfter qual pick
  have before := optionRehint pick elem
  have after := optionRehint (lookupAgain cold pick) y
  have read (u : St) : ∃ t, (Check.scalarType? "Rational").run u = .ok (t,u) := by
    simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
      StateT.run_pure,pure_bind]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨_,one⟩ := read b
  obtain ⟨_,two⟩ := read a
  have rat : (Check.pathText p == "Rational::new" || Check.pathText p == "Rational::from_int") =
      false := by
    rcases List.mem_cons.mp name with h | h
    · rw [h]; rfl
    · rw [List.mem_singleton.mp h]; rfl
  rw [Check.callExprAt.eq_def] at run ⊢
  dsimp only [_root_.Surface.Expr.k] at run ⊢
  have unit (u : St) : (Check.unit).run u = .ok (u.units[u.cur]!,u) := rfl
  rw [StateT.run_bind,unit,okBind,StateT.run_bind,one,okBind] at run
  rw [StateT.run_bind,unit,okBind,StateT.run_bind,two,okBind]
  simp only [rat,Bool.false_and,Bool.false_eq_true,Bool.not_true,Bool.and_false,↓reduceIte] at run ⊢
  split at run <;> try contradiction
  all_goals try (rename_i eq; rw [eq] at name; simp at name)
  rw [StateT.run_bind,qual,okBind,StateT.run_bind,StateT.run_get,pure_bind,absent] at run
  simp only [Bool.not_false,↓reduceIte] at run
  rw [StateT.run_bind,before,okBind] at run
  rw [StateT.run_bind,later,okBind,StateT.run_bind,StateT.run_get,pure_bind]
  cases found : a.callables.contains key with
  | false =>
    simp only [Bool.not_false,↓reduceIte]
    rw [StateT.run_bind,after,okBind]
    exact run
  | true =>
    rw [clear found] at run
    exact run

/-- Scope lookup consumes a prefix only. Even for arbitrary identifier
texts, a path printed as Some or Option::Some cannot select None. -/
theorem someSuffix {p : _root_.Surface.Path} {u tn last}
    (path : Check.scopedPath.go b b.cur p.segments = (u,[tn,last]))
    (name : Check.pathText p ∈ ["Some","Option::Some"]) : last.text ≠ "None" := by
  have suffix (i : Nat) (xs : List Ident)
      (ok : Check.scopedPath.go b i xs = (u,[tn,last])) :
      last.text.toList <:+ ("::".intercalate (xs.map (·.text))).toList := by
    induction i, xs using Check.scopedPath.go.induct b with
    | case1 i a h tail child hit ih =>
      rw [Check.scopedPath.go.eq_def] at ok
      simp only [hit] at ok
      rw [List.map_cons,List.map_cons,String.intercalate_cons_cons,String.toList_append]
      exact (ih ok).trans (List.suffix_append _ _)
    | case2 i a h tail miss =>
      rw [Check.scopedPath.go.eq_def] at ok
      simp only [miss] at ok
      cases ok
      rw [List.map_cons,List.map_cons,String.intercalate_cons_cons,List.map_nil,String.intercalate_singleton,
        String.toList_append]
      exact List.suffix_append _ _
    | case3 i xs miss =>
      rw [Check.scopedPath.go.eq_def] at ok
      split at ok
      · exact (miss _ _ _ rfl).elim
      · cases ok; exact (miss _ _ _ rfl).elim
  have ends : last.text.toList <:+ (Check.pathText p).toList := suffix _ _ path
  intro wrong
  rw [wrong] at ends
  rcases List.mem_cons.mp name with h | h
  · rw [h] at ends
    exact (by decide : ¬ "None".toList <:+ "Some".toList) ends
  · rw [List.mem_singleton.mp h] at ends
    exact (by decide : ¬ "None".toList <:+ "Option::Some".toList) ends

/-- If a qualified alias yields an option constructor, the checker
selected the unary payload, even if evaluating the alias installed a
callable under that same name. -/
theorem someIndex {p : _root_.Surface.Path} {elem i}
    (cold : ColdAlias b p)
    (name : Check.pathText p ∈ ["Some","Option::Some"])
    (pick : (Check.resolveCtorAt d p none).run b = .ok (some (.option elem,i),a)) :
    i = 1 := by
  obtain ⟨u,tn,last,target,home,path,decl,_⟩ := cold
  have notNone := someSuffix path name
  cases d with
  | zero => rw [Check.resolveCtorAt] at pick; contradiction
  | succ d =>
    have scope : (Check.scopedPath p).run b = .ok ((u,[tn,last]),b) := by rw [← path]; rfl
    rw [Check.resolveCtorAt.eq_def] at pick
    simp only [StateT.run_bind,scope,okBind,StateT.run_get,pure_bind] at pick
    split at pick <;> simp only [StateT.run_bind,StateT.run_get,pure_bind,decl] at pick
    all_goals
      obtain ⟨⟨ty,m⟩,_,rest⟩ := bindResult pick
      rw [BodyStmt.Guard.variantRun,okBind] at rest
      split at rest
      case h_2 => cases rest
      rename_i cs rows
      split at rest <;> try contradiction
      rename_i j index
      cases rest
      cases rows
      obtain ⟨lt,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp index
      cases i with
      | zero => exact (notNone (eq_of_beq hit).symm).elim
      | succ n => simp at lt; omega

/-- Recover the actual payload visit, including the parameter hint and
the exit immediately before the constructor resolution is recorded. -/
theorem oneArgument {args elem label vs}
    (run : (Check.callArgsAt d args [elem] label s).run b = .ok (vs,z)) :
    ∃ n id x y, d = n+1 ∧ args = [.mk id x] ∧ vs = [y] ∧
      (Check.exprAt n x (some elem)).run b = .ok (y,z) := by
  cases d with
  | zero => rw [Check.callArgsAt] at run; contradiction
  | succ d =>
    rw [Check.callArgsAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,pos,rest⟩ := bindRun run
    cases BodyLayout.Arguments.positional pos
    split at rest
    · contradiction
    rename_i ok
    have len : args.length = 1 := by simpa using ok
    obtain ⟨⟨id,x⟩,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [List.zip_cons_cons,List.mapM_cons] at rest
    obtain ⟨y,_,checked,done⟩ := bindRun rest
    cases done
    exact ⟨_,_,_,_,rfl,rfl,rfl,checked⟩

/-- The selected constructor, its single checked child and the exact
resolution write. The argument starts *after* the alias lookup. -/
def SomePayload (p : _root_.Surface.Path) (args : List SArg) (d : Nat) (a : St)
    (hit : Option (Check.Ty × Nat)) (v : V) (z : St) : Prop :=
  ∃ elem n id x y m, v.ty = .option elem ∧ hit = some (v.ty,1) ∧
    d = n+1 ∧ args = [.mk id x] ∧ (Check.exprAt n x (some elem)).run a = .ok (y,m) ∧
    (Check.noteRes p.span (.ctor v.ty 1)).run m = .ok ((),z)

/-- A constructor payload keeps the argument's recording and vacancy
evidence even if the alias lookup changed the callable table. -/
theorem SomePayload.region {p : _root_.Surface.Path} {q : BodyLimits.ScanCx}
    {sp args hit exit w}
    (payload : SomePayload p args (d-4) a hit v exit)
    (pick : (Check.resolveCtorAt (d-4) p none).run b = .ok (hit,a))
    (reg : ConstantRegion q b z (.mk (.call (.mk (.path p) sp) args) s) true)
    (pairs : ConstantPairs q (.mk (.call (.mk (.path p) sp) args) s))
    (inner : (Check.exprInnerAt (d-1) (.mk (.call (.mk (.path p) sp) args) s) w).run b =
      .ok (v,z))
    (body : (Check.exprBodyAt (d-2) (.mk (.call (.mk (.path p) sp) args) s) w).run b =
      .ok (v,exit)) :
    ∃ elem n id child y m, v.ty = .option elem ∧ d = n+5 ∧ args = [.mk id child] ∧
      (Check.exprAt n child (some elem)).run a = .ok (y,m) ∧
      Index.Good (Index.extent a) (some elem) ∧ ConstantRegion q a m child true ∧
      ConstantPairs q child ∧ (Check.noteRes p.span (.ctor v.ty 1)).run m = .ok ((),exit) := by
  obtain ⟨elem,n,id,child,y,m,ty,rfl,level,rfl,checked,note⟩ := payload
  have indexed := lookupIndex reg.slots.valid pick
  rw [ty] at indexed
  have good : Index.Good (Index.extent a) elem := by
    change Index.Nominal _ (.option elem) at indexed
    cases indexed with
    | option valid => exact valid
    | scalar impossible => contradiction
  refine ⟨_,_,_,_,_,_,ty,by omega,rfl,checked,Index.Good.some good,?_⟩
  rw [show d-1 = d-2+1 by omega] at inner
  have region := reg.atBody ⟨_,.inr inner⟩ body
  have valid := ((Index.step _).resolveCtorAt _ _ Index.Good.none
    (Index.Extent.refl _) reg.slots.valid pick).2.1
  have pre := ((Pass.step _).resolveCtorAt _ _).progress (b := true) pick
  have post := (Pass.Safe.noteRes _ _).progress (b := true) note
  have both := region.window (x := child) (a := a) (u := m) pairs (by
    refine BodyLayout.Arguments.window (args := [.mk id child]) (ls := []) (rs := [])
      (head := fun j => BodyLimits.Occurrence.visit j (.expr (.mk (.path p) sp)))
      ?_ (fun _ => Slots.growsVisit) rfl valid pre post ?_ ?_
    · intro j
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [← BodyLayout.Arguments.walks]
      rfl
    · intro k j _ _ start
      exact ((Slots.step _).resolveCtorAt _ _ start pick).1
    · intro k _ start
      exact (Slots.Safe.noteRes (k := k) _ _ trivial start note).1)
  exact ⟨both.1,@both.2,note⟩

/-- The resolution charge belongs to the callee span, independently
of the argument visits or the type slot for the enclosing call. -/
theorem callNameCost {p : _root_.Surface.Path} {sp args} (n : Nat) :
    ByRole.Cost p.span (BodyLimits.Occurrence.visit n
      (.expr (.mk (.call (.mk (.path p) sp) args) s))) 1 .resolution := by
  cases n with
  | zero => intro _ _ bad; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit]
    dsimp only
    refine ByRole.Cost.seq (i := 0) (j := 1) ByRole.growsAdd ?_
    refine ByRole.Cost.seq (i := 1) (j := 0)
      (BodyLayout.PathVisit.Form.plain.resolutionCost n) ?_
    apply ByRole.growsList
    rintro ⟨_,_⟩
    exact ByRole.growsVisit

/-- A callable installed while resolving the alias cannot retroactively
replace the constructor write at this occurrence. Use the actual
operand interval and the scanner's resolution conflict check. -/
theorem SomePayload.recorded {g model st} {h : History g model st} {phase : Phases h}
    {rs : BodyLimits.RequestRoots st} {i job start first initial budget q Γ k w τ}
    {p : _root_.Surface.Path} {sp args hit exit hint j l r u mid rv}
    (site : ValueSite st phase.declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ)
    (selected : BodyLimits.roots st = .ok rs) (caller : At h i job) (name : start.key = job.key)
    (edge : PairEdge d b x w v z l r j u (.mk (.call (.mk (.path p) sp) args) s) hint rv mid)
    (inner : (Check.exprInnerAt (j-1) (.mk (.call (.mk (.path p) sp) args) s) hint).run u =
      .ok (rv,mid))
    (body : (Check.exprBodyAt (j-2) (.mk (.call (.mk (.path p) sp) args) s) hint).run u =
      .ok (rv,exit))
    (pick : (Check.resolveCtorAt (j-4) p none).run u = .ok (hit,a))
    (payload : SomePayload p args (j-4) a hit rv exit)
    (clean : BodyLimits.Failure.resolutionClash q p.span = false) :
    q.resAtRec q.unit p.span = some (.ctor rv.ty 1) := by
  obtain ⟨root,key,item,tree,fuel,visit,_,state,same,_,assigned,rfl,_,pre,post,mode,_,cost⟩ :=
    site.interval input
  obtain ⟨_,before,later,owner,_,lift⟩ := edge.interval
  obtain ⟨_,_,_,_,_,_,_,_,level,_,checked,note⟩ := payload
  rw [show j-1 = j-2+1 by omega] at inner
  have run : BodyLayout.ValueRun (j-2) u _ _ mid := ⟨_,.inr inner⟩
  obtain ⟨after,endMode⟩ := run.afterBody body
  have lookup := ((Pass.step _).resolveCtorAt _ _).progress (b := true) pick
  have child := ((Pass.step _).exprAt _ _).progress (b := true) checked
  exact ConstantPath.recorded visit selected assigned caller state (same.trans name) rfl
    (cost (lift callNameCost)) (((pre.trans before).trans lookup).trans child) note
    (after.trans (later.trans post))
    (mode.trans (owner.trans (endMode.trans (BodyLayout.PathVisit.resOwner note)))) clean

/-- A successful path call checks conflicts at the name. When that
name records Some, the scanner visits its payload at the constructor
destination budget, including room for the expected-value step. -/
theorem callScan {q : BodyLimits.ScanCx} {j sp args} {p : _root_.Surface.Path}
    (seen : BodyLimits.Failure.visit (j+1) q n
      (.value (.mk (.call (.mk (.path p) sp) args) s)) = .ok ()) :
    BodyLimits.Failure.resolutionClash q p.span = false ∧
    ∀ id child elem, args = [.mk id child] →
      q.resAtRec q.unit p.span = some (.ctor (.option elem) 1) →
      BodyLimits.Failure.destination j q (BodyLayout.valueBudget q n s - 2) elem child = .ok () ∧
      3 < BodyLayout.valueBudget q n s := by
  rw [BodyLayout.Requirements.callsRun .call] at seen
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun seen
  obtain ⟨_,_,scan⟩ := BodyLimits.splitRun rest
  simp only [BodyLayout.Requirements.calls,BodyLayout.Requirements.call,_root_.Surface.Expr.k,pure_bind] at scan
  obtain ⟨r,read,tail⟩ := BodyLimits.splitRun scan
  obtain ⟨r',resolved,done⟩ := BodyLimits.splitRun read
  change (do
    if BodyLimits.Failure.resolutionClash q p.span then
      (BodyLayout.Requirements.actual j q).limit p.span .siteConflict "conflicting name resolutions"
    return BodyLimits.resolved q p.span) = Except.ok r' at resolved
  have clean : BodyLimits.Failure.resolutionClash q p.span = false := by
    cases hit : BodyLimits.Failure.resolutionClash q p.span
    · rfl
    rw [hit] at resolved
    contradiction
  refine ⟨clean,?_⟩
  rintro id child elem rfl hit
  simp only [clean, Bool.false_eq_true,↓reduceIte,BodyLimits.resolved,hit] at resolved
  cases resolved
  simp only [Option.isSome_some,↓reduceIte] at done
  split at done <;> try contradiction
  cases done
  have arg : BodyLimits.Failure.destination j q (BodyLayout.valueBudget q n s - 2) elem child = .ok () := by
    obtain ⟨_,loop,_⟩ := BodyLimits.splitRun tail
    obtain ⟨_,step,_⟩ := BodyLimits.splitRun loop
    obtain ⟨_,ask,_⟩ := BodyLimits.splitRun step
    exact ask
  refine ⟨arg,?_⟩
  have exp := BodyRecords.destinationExpected arg
  apply Classical.byContradiction
  intro bad
  rw [show BodyLayout.valueBudget q n s - 2 - 1 = 0 by omega] at exp
  obtain ⟨_,stop⟩ := BodyLimits.Failure.expectedZero (d := j) (c := q) (e := child)
  rw [stop] at exp
  contradiction

/-- A Some spelling can reach an installed function or a constructor.
Only a cold qualified alias can supply a result whose indices have
not already been established at entry. -/
theorem installedCall {p : _root_.Surface.Path} {sp args elem}
    (run : (Check.callExprAt (d+1) (.mk (.path p) sp) args (some (.option elem)) s).run b =
      .ok (v,z))
    (name : Check.pathText p ∈ ["Some","Option::Some"])
    (need : Check.needsCoerce v.ty (.option elem) = true)
    (valid : Index.State (Index.extent b) b) :
    (∃ key, (Check.qualify p).run b = .ok (key,b) ∧ b.callables.contains key = false ∧
        ColdAlias b p ∧ ¬ Index.Good (Index.extent b) v.ty ∧
        (∃ hit next, (Check.resolveCtorAt d p none).run b = .ok (hit,next) ∧
          Index.Good (Index.extent next) v.ty ∧
          (hit ≠ none → SomePayload p args d next hit v z) ∧
          ((next.callables.contains key = true → hit = none) → ∀ y,
            (Check.callExprAt (d+1) (.mk (.path p) sp) args (some (.option y)) s).run next =
              .ok (v,z))) ∧
        ∀ i xid, Check.scopedPath.go b b.cur p.segments = (i,[xid]) → xid.text ≠ "Some") ∨
    (Index.Good (Index.extent b) v.ty ∧ ∀ elem',
      (Check.callExprAt (d+1) (.mk (.path p) sp) args (some (.option elem')) s).run b =
        .ok (v,z)) := by
  have replay (y : Check.Ty) :
      (Check.callExprAt (d+1) (.mk (.path p) sp) args (some (.option y)) s).run b = .ok (v,z) := by
    have other : v.ty ≠ .option elem := by
      intro eq
      rw [eq,Check.needsCoerce.eq_def,beq_self_eq_true] at need
      contradiction
    exact optionCallRun run other (some y) (by intro h; contradiction)
  have original := run
  rw [Check.callExprAt.eq_def] at run
  dsimp only [_root_.Surface.Expr.k] at run
  obtain ⟨_,_,unit,rest⟩ := bindRun run
  cases unit
  obtain ⟨_,m,scalar,main⟩ := bindRun rest
  have read : m = b := by
    simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
      StateT.run_pure,pure_bind] at scalar
    split at scalar <;> cases scalar <;> rfl
  subst m
  split at main
  · rename_i used
    rcases List.mem_cons.mp name with h | h
    · rw [h] at used; contradiction
    · have eq := List.mem_singleton.mp h
      rw [eq] at used; contradiction
  split at main <;> try contradiction
  all_goals try (rename_i eq; rw [eq] at name; simp at name)
  simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at main
  obtain ⟨key,m,qual,part⟩ := bindRun main
  have read := BodyRecords.qualifyRead qual
  subst m
  obtain ⟨_,_,read,body⟩ := bindRun part
  cases read
  cases found : b.callables.contains key with
  | false =>
    rw [found] at body
    simp only [Bool.not_false,↓reduceIte] at body
    obtain ⟨hit,next,pick,tail⟩ := bindRun body
    have diff : ∀ i, hit ≠ some (.option elem,i) := by
      rintro i rfl
      dsimp only at tail
      obtain ⟨_,_,_,rows⟩ := bindRun tail
      obtain ⟨_,_,_,note⟩ := bindRun rows
      obtain ⟨_,_,_,ret⟩ := bindRun note
      cases ret
      rw [Check.needsCoerce.eq_def,beq_self_eq_true] at need
      contradiction
    have bare := optionLookup pick diff
    by_cases good : Index.Good (Index.extent b) v.ty
    · exact .inr ⟨good,replay⟩
    have data : Index.Good (Index.extent next) v.ty ∧
        (hit ≠ none → SomePayload p args d next hit v z) := by
      cases hit with
      | none =>
        have state := ((Index.step d).resolveCtorAt _ _ Index.Good.none
          (Index.Extent.refl _) valid bare).2.1
        obtain ⟨_,_,read,tail⟩ := bindRun tail
        cases read
        split at tail <;> try contradiction
        rename_i ps ret sig
        obtain ⟨_,_,_,refs⟩ := bindRun tail
        obtain ⟨_,_,_,note⟩ := bindRun refs
        obtain ⟨_,_,_,out⟩ := bindRun note
        obtain ⟨_,_,read,done⟩ := bindRun out
        cases read
        cases done
        have known : Index.Good (Index.extent next) (ps,ret) := state.callables key _ sig
        exact ⟨Index.Good.second known,fun h => (h rfl).elim⟩
      | some pair =>
        obtain ⟨ty,i⟩ := pair
        dsimp only at tail
        rw [StateT.run_bind,BodyStmt.Guard.variantRun,okBind] at tail
        obtain ⟨_,_,params,note⟩ := bindRun tail
        obtain ⟨_,_,wrote,ret⟩ := bindRun note
        cases ret
        have indexed := lookupIndex valid bare
        refine ⟨indexed,fun _ => ?_⟩
        have option : ∃ inner, ty = .option inner := by
          change Check.needsCoerce ty _ = true at need
          cases ty <;> try contradiction
          exact ⟨_,rfl⟩
        obtain ⟨inner,rfl⟩ := option
        have changed : next ≠ b := by rintro rfl; exact good indexed
        cases someIndex (lookupChange bare changed) name bare
        obtain ⟨n,id,x,y,depth,only,_,checked⟩ :=
          oneArgument (elem := inner) params
        exact ⟨inner,n,id,x,y,_,rfl,rfl,depth,only,checked,wrote⟩
    obtain ⟨indexed,payload⟩ := data
    have changed : next ≠ b := by rintro rfl; exact good indexed
    have cold := lookupChange bare changed
    exact .inl ⟨_,qual,found,cold,good,⟨_,_,bare,indexed,payload,callAfter original name qual found cold bare⟩,
      fun _ _ scope name => bareLookup bare scope name⟩
  | true =>
    right
    rw [found] at body
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at body
    refine ⟨?_,replay⟩
    obtain ⟨_,_,read,tail⟩ := bindRun body
    cases read
    split at tail <;> try contradiction
    rename_i ps ret sig
    obtain ⟨_,_,_,refs⟩ := bindRun tail
    obtain ⟨_,_,_,note⟩ := bindRun refs
    obtain ⟨_,_,_,out⟩ := bindRun note
    obtain ⟨_,_,read,done⟩ := bindRun out
    cases read
    cases done
    have known : Index.Good (Index.extent b) (ps,ret) := valid.callables key _ sig
    exact Index.Good.second known

/-- Remaining syntax in a hint-dependent right operand that still needs a
conversion after its intrinsic check. -/
def PendingSibling (t : Check.Ty) : _root_.Surface.ExprKind → Prop
  | .call callee _ => (∃ elem, t = .option elem) ∧
      ∃ p, callee.k = .path p ∧ Check.pathText p ∈ ["Some","Option::Some"]
  | .if_ .. => True
  | _ => False

theorem pendingSibling {left q j k}
    (seen : BodyLimits.Failure.expected j q k x = .ok ())
    (inner : (Check.exprInnerAt d x (some (Check.siblingTy left))).run b = .ok (v,z))
    (ok : Check.compatible v.ty (Check.siblingTy left) = true)
    (need : Check.needsCoerce v.ty (Check.siblingTy left) = true)
    (depends : (Check.exprBodyAt (d-1) x (some (Check.siblingTy left))).run b ≠
      (Check.exprBodyAt (d-1) x none).run b)
    (contextual : ¬ (IgnoresHint x ∨ NumericForm x.k))
    (notPath : ∀ p pos, x ≠ .mk (.path p) pos) : PendingSibling (Check.siblingTy left) x.k := by
  have other := siblingCollection inner ok need
  cases d with
  | zero => rw [Check.exprInnerAt] at inner; contradiction
  | succ d =>
    obtain ⟨_,body⟩ := innerRun inner
    cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ d =>
      obtain ⟨kind,s⟩ := x
      cases kind <;> first
        | exact True.intro
        | exact False.elim (contextual (.inl True.intro))
        | exact False.elim (contextual (.inr True.intro))
        | exact False.elim (other True.intro)
        | exact False.elim (notPath _ _ rfl)
        | exact callShadow body need depends
        | refine False.elim (Bool.noConfusion (show true = false from need.symm.trans ?_))
      case struct => exact structExit body depends
      case binary => exact binaryExit body ok depends
      case setOf => exact collectExit false body
      case seqOf => exact collectExit true body
      case mapOf =>
        rw [Check.exprBodyAt.eq_def] at body
        exact mapOfExit body ok
      case match_ => exact matchExit body
      case guardedMatch => exact (guardedRefused seen).elim
      case block =>
        rw [Check.exprBodyAt.eq_def] at body
        exact checkedBlockExit body

/-- Use the exact option result as a fresh hint for either dispatch.
This reconstructs a full check with the original inner exit, including
the original resolution write. A first alias lookup supplies an indexed
restart point if its constructor remains unshadowed. -/
theorem shadowReplay {t}
    (pending : PendingSibling t x.k)
    (inner : (Check.exprInnerAt (d-1) x (some t)).run b = .ok (v,z))
    (need : Check.needsCoerce v.ty t = true)
    (valid : Index.State (Index.extent b) b) :
    (∀ p sp args pos, x = .mk (.call (.mk (.path p) sp) args) pos →
      ∃ key, (Check.qualify p).run b = .ok (key,b) ∧ b.callables.contains key = false ∧
        ColdAlias b p ∧ ¬ Index.Good (Index.extent b) v.ty ∧
        (∃ hit next, (Check.resolveCtorAt (d-4) p none).run b = .ok (hit,next) ∧
          Index.Good (Index.extent next) v.ty ∧
          (hit ≠ none → ∃ exit, (Check.exprBodyAt (d-2) x (some t)).run b = .ok (v,exit) ∧
            SomePayload p args (d-4) next hit v exit) ∧
          ((next.callables.contains key = true → hit = none) →
            (Check.exprAt d x (some v.ty)).run next = .ok (v,z))) ∧
        ∀ i xid, Check.scopedPath.go b b.cur p.segments = (i,[xid]) → xid.text ≠ "Some") ∨
    (Index.Good (Index.extent b) v.ty ∧
      (Check.exprAt d x (some v.ty)).run b = .ok (v,z)) := by
  by_cases no : Index.Good (Index.extent b) v.ty ∧
      (Check.exprAt d x (some v.ty)).run b = .ok (v,z)
  · exact .inr no
  left
  rintro p sp args pos rfl
  obtain ⟨⟨elem,rfl⟩,p',path,name⟩ := pending
  cases path
  match d with
  | 0 | 1 => rw [show _ - 1 = 0 from rfl,Check.exprInnerAt] at inner; contradiction
  | d+2 =>
    change (Check.exprInnerAt (d+1) _ _).run b = _ at inner
    obtain ⟨a,body⟩ := innerRun inner
    cases d with
    | zero => rw [Check.exprBodyAt] at body; contradiction
    | succ d =>
      have original := body
      rw [Check.exprBodyAt.eq_def] at body
      dsimp only [_root_.Surface.Expr.k] at body
      cases d with
      | zero => rw [Check.callExprAt] at body; contradiction
      | succ d =>
        have complete (start : St)
            (again : ∀ y, (Check.callExprAt (d+1) (.mk (.path p) sp) args
              (some (.option y)) pos).run start = .ok (v,a)) :
            (Check.exprAt (d+4) (.mk (.call (.mk (.path p) sp) args) pos) (some v.ty)).run start =
              .ok (v,z) := by
          have option : ∃ y, v.ty = .option y := by
            cases eq : v.ty <;> rw [eq] at need <;> try contradiction
            exact ⟨_,rfl⟩
          obtain ⟨y,eq⟩ := option
          rw [Check.exprAt,StateT.run_bind,Check.exprInnerAt,StateT.run_bind]
          rw [Check.exprInnerAt,StateT.run_bind] at inner
          rw [Check.exprBodyAt.eq_def] at inner ⊢
          dsimp only [_root_.Surface.Expr.k,_root_.Surface.Expr.sp] at body inner ⊢
          rw [body,okBind] at inner
          rw [eq,again,okBind,inner,okBind]
          have compat : Check.compatible v.ty (.option y) = true := by
            rw [eq,Check.compatible.eq_def,beq_self_eq_true]; rfl
          have clear : Check.needsCoerce v.ty (.option y) = false := by
            rw [eq,Check.needsCoerce.eq_def,beq_self_eq_true]; rfl
          have notNat : (Check.Ty.option y == Check.Ty.nat) = false := rfl
          have narrow : Check.narrowsToNat v.ty (.option y) = false := by rw [eq]; rfl
          simp only [Check.expectedV,Check.expectTy,compat,notNat,narrow,clear,
            Check.coerce,_root_.Surface.Expr.k,Bool.not_false,Bool.false_and,
            Bool.false_eq_true,↓reduceIte,StateT.run_bind,StateT.run_get,pure_bind]
          repeat' first | rfl | split
        obtain miss | ⟨good,again⟩ := installedCall body name need valid
        · obtain ⟨key,qual,found,cold,bad,⟨hit,next,pick,indexed,payload,again⟩,scope⟩ := miss
          exact ⟨key,qual,found,cold,bad,⟨hit,next,pick,indexed,
            fun hit => ⟨_,original,payload hit⟩,fun clear => complete next (again clear)⟩,scope⟩
        exact (no ⟨good,complete b again⟩).elim

/-- A left-first comparison records the intrinsic right type. Read it
at the actual exit of pairRhsAt and recover the common layout from
the expected visit, even when expectedV would change the recording. -/
theorem siblingLayouts {l r i op lv rv u mid}
    (result : BinaryResult d b w v z l r i mid (.mk (.binary op l r) s))
    (kind : ComparisonOp op) (order : LeftFirst b l r)
    (lhs : (Check.exprAt i l none).run b = .ok (lv,u))
    (inner : (Check.exprInnerAt (i-1) r (some (Check.siblingTy lv.ty))).run u = .ok (rv,mid))
    (ok : Check.compatible rv.ty (Check.siblingTy lv.ty) = true)
    (reg : ConstantRegion q b mid (.mk (.binary op l r) s) false)
    (plain : q.wantAtRec q.unit s = none)
    (seen : BodyLimits.Failure.visit (j+1) q k (.value (.mk (.binary op l r) s)) = .ok ()) :
    PairInput q d b (.mk (.binary op l r) s) w v z l r i l lv ∧
    PairEdge d b (.mk (.binary op l r) s) w v z l r i u r (some (Check.siblingTy lv.ty)) rv mid ∧
    ConstantRegion q u mid r true ∧
    Index.Good (Index.extent u) (some (Check.siblingTy lv.ty)) ∧
    q.tyAtRec q.unit r.sp = some rv.ty ∧
    ∃ σ, Front.lay q.st Front.layDepth lv.ty = some σ ∧
      Front.lay q.st Front.layDepth rv.ty = some σ ∧
      RecordedLayout q l.sp σ ∧ RecordedLayout q r.sp σ := by
  have good := (PairPosition.sibling order lhs).indices reg.slots.valid
  obtain ⟨left,right⟩ := reg.split .binary (BodyLayout.Operand.interval lhs Index.Good.none)
    (BodyLayout.Operand.intrinsicInterval inner good.2)
  have hit := (right.slots.intrinsic inner good.2).2
  obtain ⟨_,_,_,rs⟩ := NumericComparison.scan (.inr kind) plain seen
  obtain ⟨σ,layout⟩ := siteLayout (BodyStmt.expectedSite rs) hit
  have same : Front.lay q.st Front.layDepth lv.ty = some σ :=
    ((compatibleLayout ok).trans siblingLayout).symm.trans layout
  exact ⟨⟨_,_,_,.beforeInner result order lhs inner,lhs,Index.Good.none,left⟩,
    .inner result order lhs inner (.inl rfl),right,good.2,hit,σ,same,layout,left.resultLayout lhs same,by
    unfold RecordedLayout
    change q.tyAtRec q.unit r.sp = _ at hit
    rw [hit]
    exact layout⟩

/-- A range embedded in a checker type, without descending through
nominal references. These are exactly the positions indexed by Origin. -/
inductive RangeAt (l h : String) : Check.Ty → Prop where
  | here : RangeAt l h (.range l h)
  | option {t : Check.Ty} : RangeAt l h t → RangeAt l h (.option t)
  | set {t : Check.Ty} : RangeAt l h t → RangeAt l h (.set t)
  | seq {t : Check.Ty} : RangeAt l h t → RangeAt l h (.seq t)
  | key {k v : Check.Ty} : RangeAt l h k → RangeAt l h (.map k v)
  | value {k v : Check.Ty} : RangeAt l h v → RangeAt l h (.map k v)
  | item {t : Check.Ty} {ts : List Check.Ty} : t ∈ ts → RangeAt l h t → RangeAt l h (.tuple ts)

theorem RangeAt.origin {l h} {t : Check.Ty} {n : Index.Extent} (atTy : RangeAt l h t)
    (valid : Index.Nominal n t) : Index.Origin n l h := by
  induction atTy <;> cases valid <;> try contradiction
  case here.range src => exact src
  case item.list mem _ ih many => exact ih (many _ mem)
  all_goals solve | apply_assumption <;> assumption

/-- Compatibility preserves the nominal indices of the expected type.
An integer-compatible range needs its own endpoint evidence. -/
theorem compatibleIndices (n : Index.Extent) (a b : Check.Ty) :
    Check.compatible a b = true → Index.Nominal n b →
    (∀ l h, RangeAt l h a → Index.Origin n l h) → Index.Nominal n a := by
  induction a,b using Check.compatible.induct (motive_2 := fun xs ys =>
    xs.length = ys.length → Check.compatibleAll xs ys = true →
    (∀ t ∈ ys, Index.Nominal n t) →
    (∀ t ∈ xs, ∀ l h, RangeAt l h t → Index.Origin n l h) →
    ∀ t ∈ xs, Index.Nominal n t) with
  | case1 a b eq =>
    rw [eq_of_beq eq]
    exact fun _ good _ => good
  | case2 a b ints _ =>
    intro _ _ ranges
    have left := (Bool.and_eq_true_iff.mp ints).1
    cases a <;> first | contradiction | exact .scalar trivial | exact .range (ranges _ _ .here)
  | case3 _ _ _ diff ih =>
    intro ok good ranges
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    cases good <;> try contradiction
    exact .option (ih ok (by assumption) fun _ _ r => ranges _ _ (.option r))
  | case4 _ _ _ diff ih =>
    intro ok good ranges
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    cases good <;> try contradiction
    exact .set (ih ok (by assumption) fun _ _ r => ranges _ _ (.set r))
  | case5 _ _ _ diff ih =>
    intro ok good ranges
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    cases good <;> try contradiction
    exact .seq (ih (Bool.and_eq_true_iff.mp ok).1 (by assumption) fun _ _ r => ranges _ _ (.seq r))
  | case6 _ _ _ _ _ diff keys values =>
    intro ok good ranges
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    cases good <;> try contradiction
    obtain ⟨both,val⟩ := Bool.and_eq_true_iff.mp ok
    exact .map (keys (Bool.and_eq_true_iff.mp both).1 (by assumption) fun _ _ r => ranges _ _ (.key r))
      (values val (by assumption) fun _ _ r => ranges _ _ (.value r))
  | case7 _ _ _ diff ih =>
    intro ok good ranges
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    cases good <;> try contradiction
    obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
    exact .list (ih (eq_of_beq len) all (by assumption) fun _ mem _ _ r => ranges _ _ (.item mem r))
  | case8 a b ints opt set seq map tuple diff =>
    intro ok
    rw [Check.compatible.eq_def,ite_eq_right diff] at ok
    dsimp only at ok
    rw [ite_eq_right ints] at ok
    split at ok <;> try contradiction
    · exact (opt _ _ rfl rfl).elim
    · exact (set _ _ rfl rfl).elim
    · exact (seq _ _ rfl rfl).elim
    · exact (map _ _ _ _ rfl rfl).elim
    · exact (tuple _ _ rfl rfl).elim
  | case9 a xs b ys head tail len ok good ranges t mem =>
    rw [Check.compatibleAll] at ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact head one (good _ (by simp)) (ranges _ (by simp))
    · exact tail (Nat.succ.inj len) more (fun _ h => good _ (List.mem_cons_of_mem _ h))
        (fun _ h => ranges _ (List.mem_cons_of_mem _ h)) t rest
  | case10 xs ys last len _ _ _ t mem =>
    cases xs <;> cases ys <;> simp_all only [List.length_cons,List.length_nil,List.not_mem_nil,
      Nat.succ_ne_zero]
    exact (last _ _ _ _ rfl rfl).elim

/-- The actual sibling check establishes the range by its exit.
If the result cannot serve as an entry hint, some range in it lacked
that evidence on entry. -/
theorem newRangeAt {t}
    (inner : (Check.exprInnerAt d x (some t)).run b = .ok (v,z))
    (valid : Index.State (Index.extent b) b)
    (hint : Index.Good (Index.extent b) (some t))
    (ok : Check.compatible v.ty t = true)
    (bad : ¬ Index.Good (Index.extent b) v.ty) :
    ∃ l h, RangeAt l h v.ty ∧ ¬ Index.Origin (Index.extent b) l h ∧
      Index.Origin (Index.extent z) l h := by
  have checked := (Index.step d).exprInnerAt _ _ hint (Index.Extent.refl _) valid inner
  apply Classical.byContradiction
  intro absent
  apply bad
  apply compatibleIndices _ _ _ ok (Index.Good.unsome hint)
  intro l h atTy
  apply Classical.byContradiction
  exact fun missing => absent ⟨l,h,atTy,missing,atTy.origin (Index.Good.val checked.2.2)⟩

/-- The residual sibling both depends on its hint and would record
a conversion if the checker applied the expected wrapper. -/
inductive ComparisonRest (q : BodyLimits.ScanCx) (d : Nat) (b : St) (w : Option Check.Ty) (v : V) (z : St) :
    SExpr → Prop where
  | other {x : SExpr} (outside : ¬ ComparisonForm x) : ComparisonRest q d b w v z x
  | sibling {op l r s i raw a p other mid lv rv u} (kind : ComparisonOp op)
      (levels : d = i+6) (trace : Trace (i+4) b (.mk (.binary op l r) s) w raw a v z)
      (pair : (Check.pairAt (i+1) l r).run b = .ok ((p,other),mid))
      (post : (Check.binaryValuesAt (i+1) op p other s).run mid = .ok (raw,a))
      (domain : scalar p.ty = none) (order : LeftFirst b l r)
      (lhs : (Check.exprAt i l none).run b = .ok (lv,u))
      (inner : (Check.exprInnerAt (i-1) r (some (Check.siblingTy lv.ty))).run u = .ok (rv,mid))
      (compatible : Check.compatible rv.ty (Check.siblingTy lv.ty) = true)
      (need : Check.needsCoerce rv.ty (Check.siblingTy lv.ty) = true)
      (depends : (Check.exprBodyAt (i-2) r (some (Check.siblingTy lv.ty))).run u ≠
        (Check.exprBodyAt (i-2) r none).run u)
      (pending : PendingSibling (Check.siblingTy lv.ty) r.k)
      (missing : ∀ p sp args pos, r = .mk (.call (.mk (.path p) sp) args) pos →
        ∃ key, (Check.qualify p).run u = .ok (key,u) ∧ u.callables.contains key = false ∧
          ColdAlias u p ∧ ¬ Index.Good (Index.extent u) rv.ty ∧
          (∃ lo hi, RangeAt lo hi rv.ty ∧ ¬ Index.Origin (Index.extent u) lo hi ∧
            Index.Origin (Index.extent mid) lo hi) ∧
          (∃ hit next, (Check.resolveCtorAt (i-4) p none).run u = .ok (hit,next) ∧
            Index.Good (Index.extent next) rv.ty ∧
            next.callables.contains key = true ∧ hit ≠ none ∧
            ∃ exit, (Check.exprBodyAt (i-2) r (some (Check.siblingTy lv.ty))).run u =
              .ok (rv,exit) ∧ SomePayload p args (i-4) next hit rv exit) ∧
          ∀ i xid, Check.scopedPath.go u u.cur p.segments = (i,[xid]) → xid.text ≠ "Some")
      (left : PairInput q d b (.mk (.binary op l r) s) w v z l r i l lv)
      (edge : PairEdge d b (.mk (.binary op l r) s) w v z l r i u r (some (Check.siblingTy lv.ty)) rv mid)
      (right : ConstantRegion q u mid r true)
      (good : Index.Good (Index.extent u) (some (Check.siblingTy lv.ty)))
      (hit : q.tyAtRec q.unit r.sp = some rv.ty)
      (layouts : ∃ σ, Front.lay q.st Front.layDepth lv.ty = some σ ∧
        Front.lay q.st Front.layDepth rv.ty = some σ ∧
        RecordedLayout q l.sp σ ∧ RecordedLayout q r.sp σ) :
      ComparisonRest q d b w v z (.mk (.binary op l r) s)

theorem Smaller.nonScalar {domain}
    (ih : Smaller st declared start first initial budget Φ k)
    (site : ValueSite st declared start first initial budget q Γ c d b x w v z τ k)
    (input : ValueInput q Γ c d b x w v z τ)
    (seen : BodyLimits.Failure.visit j q k (.value x) = .ok ())
    (visit : ComparisonVisit d b w v z x domain)
    (other : scalar domain = none) :
    Ready k Φ Γ c x τ ∨ ComparisonRest q d b w v z x := by
  cases j with
  | zero => rw [BodyLimits.Failure.visit] at seen; contradiction
  | succ j =>
    cases visit with
    | @checked op l r s i raw a p y mid kind levels trace out pair post =>
      have layout := trace.intrinsicLayout.trans input.layout
      rw [out] at layout
      cases Option.some.inj (show some Ty.bool = some τ from layout)
      have read := input.region.resultLayout input.run input.layout
      have result : BinaryResult d b w v z l r i mid (.mk (.binary op l r) s) :=
        .checked levels (.inr (.inl kind)) trace pair post
      have reg := (input.region.body trace).beforeBinary post
      have finish {lv rv}
          (one : PairInput q d b (.mk (.binary op l r) s) w v z l r i l lv)
          (two : PairInput q d b (.mk (.binary op l r) s) w v z l r i r rv)
          (same : LayoutEq lv.ty rv.ty) (inferred : LayoutEq lv.ty p.ty) :
          Ready k Φ Γ c (.mk (.binary op l r) s) .bool := by
        rw [site.context input]
        rcases kind with equal | rfl
        · exact PairInput.equality equal one two same read input.pairs seen
            (ih.children site input seen)
        obtain ⟨t,eq⟩ := subsetDomain post other
        rw [eq] at inferred
        exact PairInput.subset one two same inferred read input.pairs seen
          (ih.children site input seen) (fun _ => ih.children site input seen)
      cases BodyStmt.Binary.siblings pair with
      | right order rhs lhs same inferred =>
        obtain ⟨one,two⟩ := (PairRuns.right order rhs lhs).inputs result reg
        exact .inl (finish one two same inferred)
      | @left lv rv u order lhs inner ok inferred =>
        have same : LayoutEq lv.ty rv.ty := fun _ _ => ((compatibleLayout ok).trans siblingLayout).symm
        cases need : Check.needsCoerce rv.ty (Check.siblingTy lv.ty) with
        | true =>
          have plain := ConstantPairs.plain input.pairs .boolean read (BodyLimits.Failure.valueSite seen).1
          obtain ⟨left,edge,right,good,hit,layouts⟩ :=
            siblingLayouts result kind order lhs inner ok reg plain seen
          by_cases bare : (Check.exprBodyAt (i-2) r (some (Check.siblingTy lv.ty))).run u =
              (Check.exprBodyAt (i-2) r none).run u
          · have rhs := intrinsicUnhinted inner bare
            exact .inl (finish left ⟨_,_,_,.inner result order lhs inner (.inr ⟨.inl rfl,rhs⟩),
              rhs,Index.Good.none,right⟩ same inferred)
          have contextual : ¬ (IgnoresHint r ∨ NumericForm r.k) := by
            rintro (plain | numeric)
            · exact bare (by rw [ignoresHint plain])
            · exact bare (by rw [numericHint need numeric])
          have notPath : ∀ p pos, r ≠ .mk (.path p) pos := by
            rintro p pos rfl
            exact siblingPath (Γ := Γ) (c := q.toCx)
              (site.childScope (mark := q.met) (depth := q.tempDepth) input edge.interval.1)
              inner need bare
          obtain ⟨_,_,_,rhsScan⟩ := NumericComparison.scan (.inr kind) plain seen
          have pending := pendingSibling rhsScan inner ok need
            (by rw [Nat.sub_sub]; exact bare) contextual notPath
          rcases shadowReplay (d := i) pending inner need right.slots.valid with missing | ⟨valid,rhs⟩
          · by_cases ready : PairInput q d b (.mk (.binary op l r) s) w v z l r i r rv
            · exact .inl (finish left ready same inferred)
            refine .inr (.sibling kind levels trace pair post other order lhs inner ok need
              bare pending ?_ left edge right good hit layouts)
            intro path sp args pos eq
            obtain ⟨key,qual,absent,cold,bad,shift,scope⟩ := missing path sp args pos eq
            obtain ⟨choice,next,pick,indexed,payload,replay⟩ := shift
            have clash : ¬ (next.callables.contains key = true → choice = none) := by
              intro clear
              have rhs := replay clear
              exact ready ⟨_,_,_,.afterAlias result order lhs inner eq pick rhs,
                rhs,Index.Good.some indexed,afterLookup right pick⟩
            have chosen : choice ≠ none := fun miss => clash (fun _ => miss)
            refine ⟨key,qual,absent,cold,bad,newRangeAt inner right.slots.valid good ok bad,
              ⟨choice,next,pick,indexed,?_,chosen,payload chosen⟩,scope⟩
            exact Classical.byContradiction fun absent => clash fun found => (absent found).elim
          · exact .inl (finish left ⟨_,_,_,.inner result order lhs inner (.inr ⟨.inr rfl,rhs⟩),
              rhs,Index.Good.some valid,right⟩ same inferred)
        | false =>
          obtain ⟨_,_,_,cost,_⟩ := traceExpr lhs
          have rhs := siblingExpected inner (by omega) ok need
          obtain ⟨one,two⟩ := (PairRuns.left order lhs rhs).inputs result reg
          exact .inl (finish one two same inferred)

inductive OrderedForm : SExpr → Prop where
  | range {l r closed s} : OrderedForm (.mk (.range l r closed) s)
  | index {l r s} : OrderedForm (.mk (.index l r) s)
  | scalar {l r s op cmp} (kind : ScalarOp op cmp) : OrderedForm (.mk (.binary op l r) s)

/-- Only the checked value cases left by dispatch need a step proof.
Recursion for the step is available at strictly smaller budgets. -/
def Remaining (st declared : St) (start : BodyLimits.ScanCx) (first : String)
    (initial : Check.Ty) (budget : Nat) (Φ : FnTyEnv) : Prop :=
  ∀ {q Γ c d b x w v z τ k j},
    ValueSite st declared start first initial budget q Γ c d b x w v z τ k →
    ValueInput q Γ c d b x w v z τ →
    BodyLimits.Failure.visit j q k (.value x) = .ok () →
    Smaller st declared start first initial budget Φ k →
    ¬ ConstantTree x → (¬ ∃ child, BodyLayout.Operand.Single x.k child) →
    ¬ AliasRead b w v z d x → ¬ OrderedForm x →
    ComparisonRest q d b w v z x → Ready k Φ Γ c x τ

theorem replay {g model} {h : History g model st} {phase : Phases h}
    {start : BodyLimits.ScanCx} {first initial budget i job fuel} {result : Prop}
    (selected : BodyLimits.roots st = .ok rs) (caller : At h i job)
    (name : start.key = job.key) (coercions : CoercionsTyped st)
    (work : Remaining st phase.declared start first initial budget Φ)
    (request : Job st phase.declared start first initial budget Φ fuel result) : result := by
  induction fuel using Nat.strongRecOn generalizing result with
  | ind fuel ih =>
    cases request with
    | @value q Γ c d b x w v z τ fuel j site input seen =>
      by_cases tree : ConstantTree x
      · obtain ⟨root,key,item,rfl⟩ := site.origin.1
        rw [site.context input]
        exact tree.replay (q := root) (key := key) (item := item)
          input.run input.good input.region input.pairs input.layout seen
      by_cases child : ∃ operand, BodyLayout.Operand.Single x.k operand
      · obtain ⟨kind,s⟩ := x
        obtain ⟨operand,form⟩ := child
        change BodyLayout.Operand.Single kind operand at form
        cases form with
        | component =>
          exact Smaller.single ih site input seen .component (by intro _ eq; cases eq)
            ComponentReplay.component
        | @unary op =>
          cases op with
          | not =>
            exact Smaller.single ih site input seen .unary (by intro _ eq; cases eq)
              ComponentReplay.invert
          | neg =>
            obtain ⟨a,p⟩ := operand
            have plain : ∀ i, a ≠ .int i := by
              rintro i rfl
              exact tree (.number (.digits .neg))
            have suffix : ∀ t, a ≠ .bitVec t := by
              rintro t rfl
              exact tree (.number .minusSuffix)
            exact Smaller.single ih site input seen .unary
              (by intro i eq; cases eq; exact plain i rfl)
              (ComponentReplay.minus (x := .mk a p) plain suffix)
      by_cases alias : AliasRead b w v z d x
      · exact Smaller.alias ih selected caller name site input seen alias
      by_cases pair : OrderedForm x
      · cases pair with
        | range => exact Smaller.pair ih site input seen ComponentReplay.range
        | index => exact Smaller.pair ih site input seen ComponentReplay.index
        | scalar kind => exact Smaller.pair ih site input seen (ComponentReplay.scalar kind)
      by_cases form : ComparisonForm x
      · obtain ⟨op,l,r,s,rfl,kind⟩ := form
        obtain ⟨domain,visit⟩ := comparisonVisit kind input.run
        cases numeric : scalar domain with
        | some t => exact Smaller.comparison ih site input seen visit numeric
        | none =>
          rcases Smaller.nonScalar ih site input seen visit numeric with ready | pending
          · exact ready
          exact work site input seen ih tree child alias pair pending
      exact work site input seen ih tree child alias pair (.other form)
    | @destination q key item value fuel j mark t Γ τ visit route state owner found assigned cached layout scan =>
      obtain ⟨region,pairs,source,record⟩ := recording (τ := τ) visit selected assigned caller
        state (owner.trans name) coercions
      have read := record cached
      apply destination visit region pairs read layout scan
      intro atValue _ regular nonBool nonNumber k spent seen
      rcases dispatch visit with other | ⟨p,s,d,raw,z,rfl,trace,path⟩
      · by_cases generic : ∃ p args member s, value = .mk (.genericPath p args member) s
        case neg =>
          by_cases product : ∃ s, value = .mk (.tuple []) s
          · obtain ⟨s,rfl⟩ := product
            cases j with
            | zero => rw [BodyLimits.Failure.visit] at seen; contradiction
            | succ j => exact emptyProduct (q := home q key item) visit pairs source read seen
          have input := assignmentInput (Γ := Γ) (mark := mark) visit region pairs read
          exact ih k (by omega) (.value (.assignment visit route state owner found assigned cached scan
            regular other (fun p args m s eq => generic ⟨p,args,m,s,eq⟩)
            (fun _ => noLeaf visit seen nonBool nonNumber) spent) input seen)
        obtain ⟨p,args,member,s,rfl⟩ := generic
        obtain ⟨d,raw,z,_,trace⟩ := traceExpr visit.run
        have body := trace.body
        cases d with
        | zero => rw [Check.exprBodyAt] at body; contradiction
        | succ d =>
          cases member with
          | none =>
            rw [Check.exprBodyAt.eq_def] at body
            dsimp only [_root_.Surface.Expr.k] at body
            obtain ⟨_,_,_,rest⟩ := bindRun body
            contradiction
          | some m =>
            cases j with
            | zero => rw [BodyLimits.Failure.visit] at seen; contradiction
            | succ j =>
              obtain ⟨_,_,hit,bound,empty,rows⟩ := genericRead (q := home q key item)
                visit selected assigned caller state (owner.trans name) rfl trace seen
              rw [← state] at rows
              exact nullaryReady (q := home q key item) .member trace source read seen
                hit bound empty rows
      cases j with
      | zero => rw [BodyLimits.Failure.visit] at seen; contradiction
      | succ j =>
        cases path with
        | local_ _ visible _ =>
          change (none : Option (Check.Ty × Check.Opaque)) = some _ at visible
          contradiction
        | ctor pick decl empty note =>
          exact ctorReady (q := home q key item) visit selected assigned caller state
            (owner.trans name) rfl trace pick decl empty note source read seen
        | atom _ labels entry ty _ note =>
          obtain ⟨_,_,row⟩ := AtomTable.finalRow visit selected labels entry
          exact atomReady (q := home q key item) visit selected assigned caller state
            (owner.trans name) rfl trace ty note source read seen row
        | const _ _ _ note lookup =>
          refine ready (q := home q key item) visit selected assigned caller state (owner.trans name) rfl
            trace note lookup source read seen ?_
          intro i m row x u next other less free hit body _ lay actual pass
          have smaller : m < fuel := by omega
          have link := Route.alias visit route found assigned trace note lookup free smaller
          rw [← ConstantCache.atAlias visit other trace lookup] at link
          change Front.lay q.st Front.layDepth _ = _ at actual
          rw [state] at actual
          exact ih m smaller (.destination other link state owner hit body actual lay pass)

end ConstantPath
/-- Start recursive replay with the type from the body lookup. Only
a terminal visit reached through this assignment can require work. -/
theorem BodyUse.constantAssignment {q : BodyLimits.ScanCx} {key item mark t j fuel value pos i pathSpan}
    (here : BodyUse rs d b x w v z result out n Φ Γ c τ)
    (same : q.toCx = c) (found : c.st.consts.get? key = some item)
    (assigned : item.value = some value)
    (write : (Check.noteRes pathSpan (.const key)).run b = .ok ((),a))
    (look : (Check.constTyAt i key pos).run a = .ok (v.ty,z))
    (raw : Front.lay st Front.layDepth v.ty = some τ)
    (layout : Front.lay c.st Front.layDepth t = some τ)
    (scan : BodyLimits.Failure.destination j (BodyLayout.PathVisit.home q key item)
      fuel t value = .ok ())
    (work : ∀ {g model} {h : History g model st} {phase : Phases h},
      ConstantPath.Remaining st phase.declared q key v.ty fuel Φ) :
    ∃ tm, trDest fuel Φ Γ (BodyStmt.Picks.constantCx {c with met := mark} key item.valueUnit)
      t τ value = .ok tm := by
  obtain ⟨_,_,h,phase,visit,_,_,caller,state,name,typed⟩ :=
    here.constantVisit same found assigned
  have cached := ConstantCache.atUse visit look fun ty hit =>
    (ConstantCache.step key ty i).constTyAt key pos
      (ConstantCache.Safe.noteRes _ _
        (ConstantCache.atPath phase here.selected here.path hit) write) look
  subst c
  exact ConstantPath.replay here.selected caller name typed (work (phase := phase))
    (.destination visit (by rw [cached]; exact .root) state rfl found assigned
      (by rw [cached]; exact raw) layout scan)

/-- A marked path owes the inner translation with the conversion
already paid. An ordinary path keeps the original marker and fuel. -/
def ConstantResult (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (p : _root_.Surface.Path) (s : Span) : Prop :=
  match c.wantAtRec c.unit s with
  | none => ∃ t, tr (n+1) Φ Γ c (.mk (.path p) s) = .ok ⟨τ,t⟩
  | some _ => ∃ t, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.path p) s) = .ok ⟨τ,t⟩

theorem BodyUse.constantTerm {key pos depth}
    (here : BodyUse rs d b (.mk (.path p) s) w v z result out (n+1) Φ Γ c τ)
    (trace : ScanTrace rs c) (read : RecordedLayout c s τ)
    (note : (Check.noteRes p.span (.const key)).run b = .ok ((),a))
    (lookup : (Check.constTyAt depth key pos).run a = .ok (v.ty,z))
    (child : ConstantDestination Φ Γ c s key τ (n+1 - BodyLimits.Failure.charge c s - 2)
      (if (c.wantAtRec c.unit s).isSome then some (c.unit,s.lo,s.hi) else c.met)) :
    ConstantResult n Φ Γ c τ p s := by
  obtain ⟨_,seen⟩ := trace.pathValue .simple here.path
  have room := (PathForm.paid .simple seen).1
  have hit := here.constantRead trace note lookup
  unfold ConstantResult
  cases want : c.wantAtRec c.unit s with
  | none =>
    simp [BodyLimits.Failure.charge,want] at room child
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    simp only [Nat.add_sub_cancel] at child
    rw [tr,want]
    exact constantAtPath (mark := c.met) seen (by simp [BodyLimits.Failure.charge,want]) hit read child
  | some dst =>
    simp [BodyLimits.Failure.charge,want] at room child
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [PathForm.marked .simple want]
    exact constantAtPath seen (by simp [BodyLimits.Failure.charge,want]) hit read child

/-- Resolve the local at its path span, preserving local shadowing of
self when the enclosing expression has a conversion marker. -/
theorem BodyUse.markedLocal
    (here : BodyUse rs (d+1) b (.mk (.path p) s) w v z result out (n+1) Φ Γ c τ)
    (trace : ScanTrace rs c) (want : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned j c (n+1) (.value (.mk (.path p) s)))
    (localPath : BodyRecords.LocalPath b p) :
    ∃ a, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk (.path p) s) = .ok ⟨τ,a⟩ := by
  obtain ⟨x,t,info,seg,visible⟩ := localPath
  have checked := here.finish.body
  have raw := checked
  rw [Check.exprBodyAt.eq_def] at raw
  simp only [_root_.Surface.Expr.k] at raw
  obtain ⟨ty,note⟩ := BodyRecords.localPathRun seg visible raw
  have writes : PathRecording rs c := pathRecorded here.selected here.finalState trace
  have res := (writes (.simple (p := p)) here.path checked).read
    (here.path.bodyRecording here.selected checked) note
  obtain ⟨name,σ,read,layout,bound⟩ := here.scope.visible _ _ _ visible
  rw [here.finalState,← ty,(here.finish.layout st Front.layDepth).symm.trans here.layout] at layout
  cases layout
  have room := (PathForm.paid .simple scan).1
  simp [BodyLimits.Failure.charge,want] at room
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  rw [PathForm.marked .simple want]
  let marked := {c with met := some (c.unit,s.lo,s.hi)}
  change marked.resAtRec marked.unit p.span = some (.local_ x.text) at res
  change ∃ a, trPath (k+1) Φ Γ marked p.span s = .ok ⟨_,a⟩
  rw [trPath]
  simp only [Cx.res,res,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rcases read with found | ⟨miss,eq,self⟩
  · change marked.locals.lookup x.text = some name at found
    rw [found]
    exact boundTerm bound
  change marked.locals.lookup x.text = none at miss
  change marked.self = some name at self
  rw [miss]
  simp only [Cx.receiverFor,eq,beq_self_eq_true,↓reduceIte,self]
  exact boundTerm bound

/-- Re-enter a nullary constructor at the remaining path budget.
Ordinary and generic members use the same payload lookup. -/
theorem BodyUse.markedCtor {a u cs i}
    (here : BodyUse rs d b (.mk kind s) w v z result out (n+1) Φ Γ c τ)
    (trace : ScanTrace rs c) (want : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned j c (n+1) (.value (.mk kind s))) (form : PathForm p kind)
    (decl : (Check.variantCtors v.ty).run a = .ok (cs,u))
    (index : (kind = .path p ∧
      (Check.resolveCtorAt (d-2) p w).run b = .ok (some (v.ty,i),a)) ∨ i < (cs.getD []).length)
    (empty : (cs.getD [])[i]!.fields.isEmpty = true)
    (write : (Check.noteRes p.span (.ctor v.ty i)).run u = .ok ((),z)) :
    ∃ t, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk kind s) = .ok ⟨τ,t⟩ := by
  have room := (form.paid scan).1
  simp [BodyLimits.Failure.charge,want] at room
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  have layout := (here.finish.layout st Front.layDepth).symm.trans here.layout
  rw [← here.finalState] at layout
  rw [form.marked want]
  exact ctorAtPath _ here.selected form (pathRecorded here.selected here.finalState trace)
    (ctorPayload here.selected here.finalState) here.finalState here.path here.finish.body
    layout decl index empty write

/-- Only a checked constant continues past its name resolution.
Keep its actual type lookup separate from the non-path cases. -/
theorem BodyUse.markedPaths
    (here : BodyUse rs (d+1) b (.mk kind s) w v z result out (n+1) Φ Γ c τ)
    (trace : ScanTrace rs c) (want : c.wantAtRec c.unit s = some dst)
    (scan : BodyLimits.Scanned j c (n+1) (.value (.mk kind s)))
    (rest : ((∀ p, ¬ PathForm p kind) ∨
      ∃ p key a pos, kind = .path p ∧
        (Check.noteRes p.span (.const key)).run b = .ok ((),a) ∧
        (Check.constTyAt (d-1) key pos).run a = .ok (v.ty,z)) →
      ∃ t, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk kind s) = .ok ⟨τ,t⟩) :
    ∃ t, tr n Φ Γ {c with met := some (c.unit,s.lo,s.hi)} (.mk kind s) = .ok ⟨τ,t⟩ := by
  by_cases path : ∃ p, PathForm p kind
  · obtain ⟨p,form⟩ := path
    have checked := here.finish.body
    cases form with
    | simple =>
      cases d with
      | zero =>
        rw [Check.exprBodyAt.eq_def] at checked
        simp only [_root_.Surface.Expr.k,Check.pathExprAt.eq_def] at checked
        contradiction
      | succ d =>
        cases pathRun checked with
        | local_ single visible _ =>
          exact here.markedLocal trace want scan ⟨_,_,_,single,visible⟩
        | const _ _ _ write look =>
          exact rest (.inr ⟨p,_,_,_,rfl,write,look⟩)
        | atom _ _ _ _ ctx _ =>
          rw [here.path.noModelConst] at ctx
          contradiction
        | ctor pick decl empty write =>
          exact here.markedCtor trace want scan .simple decl (.inl ⟨rfl,pick⟩) empty write
    | member =>
      obtain ⟨_,_,_,_,_,_,_,_,decl,hit,empty,write⟩ := genericRun checked
      have bound := (List.findIdx?_eq_some_iff_findIdx_eq.mp hit).1
      exact here.markedCtor trace want scan .member decl (.inr bound) empty write
  exact rest (.inl (fun p form => path ⟨p,form⟩))
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
