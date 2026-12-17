import Pipeline.Surface.Tr.Whole.Records.BodyStmtResolution
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAnnotation
import Pipeline.Surface.Tr.Whole.Records.BodyStmtMode
import Pipeline.Surface.Tr.Whole.Records.BodyStmtHead
import Pipeline.Surface.Tr.Whole.Records.BodyStmtOccurrence
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCalls
import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted
import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection

/-! F0019, #440. Read the annotation compared by the round 11 scan.
Keep the check at declaration scope separate from the raw RHS type,
which can precede narrowing. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots AtDeclaration PlainReplay ActionKeyAt)

variable {st : St} {rs : RequestRoots st} {b m : St} {c : Cx} {Γ : TyEnv}
  {n d : Nat} {e tail : SExpr} {p : Pattern} {te : TypeExpr} {s : Span}
  {xs : List SStmt} {t : Check.Ty}

/-- The scanner and ordinary let translator both give precedence to
the recorded struct owner of a bare Self. All other cases use annTy. -/
theorem replayRead (h : PlainReplay (scanCx c) te e t) :
    c.letAnnotation te e.sp = .ok t := by
  change (do
    if !false then
      if let .mk (.path ⟨[x], _⟩ []) _ := te then
        if x.text == "Self" then
          if let some (.def_ i) := c.tyAtRec c.unit e.sp then
            if let some {kind := .struct _, ..} := c.st.types[i]? then return .def_ i
    return (← ((Check.ty te).run { c.st with cur := c.unit }).toOption).1
    : Option Check.Ty) = some t at h
  have regular {u : TypeExpr} (ok : (do
      return (← ((Check.ty u).run { c.st with cur := c.unit }).toOption).1
      : Option Check.Ty) = some t) : c.annTy u = .ok t := by
    unfold Cx.annTy
    split
    · rename_i eq; rw [eq] at ok; cases ok; rfl
    · rename_i eq; rw [eq] at ok; contradiction
  unfold Cx.letAnnotation
  simp only [Bool.not_false,↓reduceIte] at h
  repeat' first
    | exact regular h
    | solve | cases h; rfl
    | split at h <;> try simp_all only [Bool.false_eq_true,↓reduceIte]

theorem StmtReached.notChoice (selected : BodyLimits.roots st = .ok rs) {ann : Ann}
    (here : StmtReached rs true d b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) :
    ∀ path fn a arg, e.k = .call (.mk (.path path) fn) [.mk a arg] →
      Check.pathText path ≠ "one_of" := by
  intro path fn a arg eq key
  obtain ⟨one,pos,rfl,name⟩ := oneOfPath key
  obtain ⟨_,sp⟩ := e
  cases eq
  have simple := ((here.path.scanned selected here.scan).oneOf key).1
  refine plain ⟨?_,one,pos,fn,a,arg,sp,rfl,name⟩
  unfold BodyLimits.simple at simple
  split at simple
  · exact ⟨_,_,_,rfl⟩
  · contradiction

theorem StmtReached.predicateRead (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs false d b (.let_ p (some te) e s :: xs) tail n Γ c) :
    ∃ ty, AtDeclaration (scanCx c) te ty ∧ Replay c (some te) e (some ty) := by
  obtain ⟨ty,decl,h⟩ := (here.path.scanned selected here.scan).predicateAnnotation
  refine ⟨ty,decl,?_⟩
  simp [Replay,Option.mapM,replayRead h]; rfl

theorem StmtReached.actionRead (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b (.let_ p (some te) e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) :
    (ActionKeyAt (scanCx c) e none ∧
      ∃ ty, AtDeclaration (scanCx c) te ty ∧ Replay c (some te) e (some ty)) ∨
    (∃ key, ActionKeyAt (scanCx c) e (some key) ∧ c.annNoNat (some te) = .ok ()) := by
  have seen := here.path.scanned selected here.scan
  rcases seen.actionAnnotation (here.notChoice selected plain) with
    ⟨negative,ty,decl,h⟩ | ⟨key,positive,ok⟩
  · refine .inl ⟨negative,ty,decl,?_⟩
    simp [Replay,Option.mapM,replayRead h]; rfl
  · exact .inr ⟨key,positive,ok⟩

theorem StmtReached.matchRead (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b (.requireLet p e s :: xs) tail n Γ c) :
    BodyLimits.Scanned 1000 (scanCx c) n (.value e) ∧
    ∃ raw, c.checkTy e.sp = .ok raw ∧ BodyLimits.pattern (scanCx c) false n raw p = .ok () := by
  obtain ⟨scan,t,read,pat⟩ := (here.path.scanned selected here.scan).matchGuard
  change c.tyAtRec c.unit e.sp = some t at read
  exact ⟨scan,t,by rw [Cx.checkTy,read]; rfl,pat⟩

variable {step : Bool} {ann : Ann} {z : St} {w : Option Check.Ty} {j : Nat}

/-- The action probe sits between annotation and value. An ordinary
predicate let starts its RHS immediately after the annotation. -/
def BeforeRhs {p : Pattern} (step : Bool) (d : Nat) (b : St) (ann : Ann) (e : SExpr)
    (w : Option Check.Ty) (z : St) : Prop :=
  if step then ¬ Draw p e ∧ Probe d b ann e w none z
  else (ann.mapM (Check.tyAt d)).run b = .ok (w,z)

open BodyHistory

/-- Carry the unit and recording flag through each RHS, including
the post-state of a negative action probe. Only the variable scope
comes from the child. -/
theorem annotationEffect {a}
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a)) : Pass.Effect true b a := by
  exact BodyBindings.annotationPass read

theorem probeEffect {call} (probe : Probe d b ann e w call z) : Pass.Effect true b z := by
  obtain ⟨_,read,hit⟩ := probe
  exact (annotationEffect read).trans (((Pass.step d).actionCallAt e).run hit)

theorem probeOwner {call} (probe : Probe d b ann e w call z) : z.within = b.within := by
  obtain ⟨_,read,hit⟩ := probe
  exact (actionCallOwner hit).trans (annotationOwner read)

theorem BeforeRhs.owner (start : BeforeRhs (p := p) step d b ann e w z) :
    z.within = b.within := by
  cases step
  · exact annotationOwner (ann := ann) (d := d) (w := w) start
  · exact probeOwner start.2

theorem BeforeRhs.effect (start : BeforeRhs (p := p) step d b ann e w z) :
    Pass.Effect true b z := by
  cases step
  · exact annotationEffect (ann := ann) (d := d) (w := w) start
  · exact probeEffect start.2

namespace Calls

private theorem afterHead {ss stmt start finish state}
    (prev : Before d start ss b (stmt :: xs))
    (run : (steps d state ss tail).run start = .ok ((),finish)) :
    ∃ a, (Check.stepStmtAt d stmt).run b = .ok ((),a) ∧ Link a finish := by
  have rest {u ys} (h : Before d start ss u ys) :
      (steps d state ys tail).run u = .ok ((),finish) := by
    induction h with
    | here => exact run
    | next _ head ih =>
      obtain ⟨_,hit,next⟩ := stepsCons ih
      rw [head] at hit; cases hit; exact next
  obtain ⟨a,head,last⟩ := stepsCons (rest prev)
  refine ⟨a,head,?_⟩
  clear prev head
  induction xs generalizing a with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at last
    exact .ofEffect (((Pass.step d).stepAt _ _).run last)
  | cons _ _ ih =>
    obtain ⟨_,one,more⟩ := stepsCons last
    exact Link.trans (.ofEffect (((Pass.step d).stepStmtAt _).run one)) (ih _ more)

theorem writesLink (ws : List BodyBindings.Write) (b : St) :
    Link b (ws.foldl BodyBindings.push b) := by
  induction ws generalizing b with
  | nil => exact .same rfl rfl rfl
  | cons w _ ih =>
    refine Link.trans ?_ (ih (BodyBindings.push b w))
    exact .same rfl rfl rfl

end Calls

/-- Moving through bindings changes only locals and temporary depth.
The effective read and its owner still come from the picked caller. -/
theorem TypeWrite.Survives.ofCaller {root : Cx} (same : caller c = caller root)
    (keep : TypeWrite.Survives root z s) : TypeWrite.Survives c z s := by
  change TypeWrite.Survives (caller c) z s
  rw [same]
  exact keep

/-- Recover the RHS after a negative probe in this head. A choice
can bind without probing at all, so the negative probe alone would
not identify this occurrence. -/
theorem StmtReached.valueWrites
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m))
    (plain : ¬ Draw p e) (source : Probe d b ann e w none z) :
    ∃ v u, (Check.exprAt d e w).run z = .ok (v,u) ∧
      m = (BodyBindings.writes d p v.ty v.plain).foldl BodyBindings.push u := by
  obtain ⟨a,read,probe⟩ := source
  cases actionHead (here.plain selected) head with
  | step check intro post =>
    rw [read] at check
    cases check
    cases intro with
    | value neg rhs _ =>
      rw [probe] at neg
      cases neg
      exact ⟨_,_,rhs,post⟩
    | choice draw one _ _ _ =>
      obtain ⟨_,eq⟩ := draw
      exact False.elim (here.notChoice selected plain _ _ _ _ eq one)
    | action hit _ _ | destruct hit _ _ _ _ =>
      rw [probe] at hit
      cases hit

/-- Recover the step edge and ordered writes for the very call seen
by the probe. A draw cannot enter this branch. -/
theorem StmtReached.boundWrites {call}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m))
    (plain : ¬ Draw p e) (source : Probe d b ann e w (some call) z) :
    ∃ a u ws, (ann.mapM (Check.tyAt d)).run b = .ok (w,a) ∧
      (Check.addStep call.key).run z = .ok ((),u) ∧
      BodyBindings.Introduced d p e w a true u ws ∧ m = ws.foldl BodyBindings.push u := by
  obtain ⟨a,read,probe⟩ := source
  cases actionHead (here.plain selected) head with
  | step check intro post =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (check.symm.trans read))
    cases intro with
    | value neg _ _ =>
      rw [probe] at neg
      cases neg
    | choice draw one _ _ _ =>
      obtain ⟨_,eq⟩ := draw
      exact False.elim (here.notChoice selected plain _ _ _ _ eq one)
    | action found edge eq =>
      rw [probe] at found
      cases found
      exact ⟨_,_,_,read,edge,.action probe edge eq,post⟩
    | destruct found edge miss tuple order =>
      rw [probe] at found
      cases found
      exact ⟨_,_,_,read,edge,.destruct probe edge miss tuple order,post⟩

/-- A signature obtained inside the reached head survives its remaining
checks and the rest of this committed action. -/
theorem StmtReached.headSignature {stmt}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b (stmt :: xs) tail n Γ c) :
    ∃ m, (Check.stepStmtAt d stmt).run b = .ok ((),m) ∧
      ∀ {a : St}, Calls.Link b a → Calls.Link a m → ∀ {k sig},
        signature (a.callables.get? k) = some sig →
        signature (c.st.callables.get? k) = some sig := by
  obtain ⟨g,model,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨rfl,i,q,ss,site,start,atBlock,action,body,entered,prev⟩ :=
    here.path.actionOccurrence history selected rfl
  obtain ⟨finish,block,same⟩ := Calls.blockSignature selected atBlock action
  rw [body,Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at block
  obtain ⟨_,_,entry,run,leave⟩ := scopeRun block
  rw [entered] at entry; cases entry
  obtain ⟨m,head,after⟩ := Calls.afterHead prev run
  refine ⟨m,head,?_⟩
  intro a left right k sig hit
  rw [here.finalState]
  have before := Calls.Link.ofEffect ((Pass.Safe.enter.run entered).trans prev.progress.toEffect)
  exact same (before.trans left)
    (right.trans (after.trans (.ofEffect (Pass.Safe.leave.run leave)))) hit

/-- A negative probe need not see a function installed during RHS
checking. Retain the post-RHS signature across the pattern writes,
remaining statements and all later visits. -/
theorem StmtReached.valueSignature
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z) :
    ∃ v u, (Check.exprAt d e w).run z = .ok (v,u) ∧
      ∀ {k ps t}, u.callables.get? k = some (.fn ps t) →
        c.st.callables.get? k = some (.fn ps t) := by
  obtain ⟨m,head,retain⟩ := here.headSignature selected
  obtain ⟨v,u,expr,post⟩ := here.valueWrites selected head plain probe
  refine ⟨v,u,expr,?_⟩
  intro k ps t hit
  have first := Calls.Link.ofEffect ((probeEffect probe).trans (((Pass.step d).exprAt e w).run expr))
  have last := Calls.writesLink (BodyBindings.writes d p v.ty v.plain) u
  rw [← post] at last
  have final := retain first last (k := k) (sig := ⟨ps,false,t⟩) (by rw [hit]; rfl)
  cases h : c.st.callables.get? k with
  | none => rw [h] at final; contradiction
  | some item =>
    rw [h] at final
    cases item <;> cases final
    rfl

/-- The action probe can allocate before the signature read and again
inside the arguments. Use both intervals at the actual read, including
the step edge and ordered writes that follow the probe. -/
theorem StmtReached.boundSignature {call}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w (some call) z) :
    c.st.callables.get? call.key = some (.action call.params call.state) := by
  obtain ⟨m,head,retain⟩ := here.headSignature selected
  obtain ⟨_,u,ws,_,edge,_,post⟩ := here.boundWrites selected head plain probe
  obtain ⟨_,read,run⟩ := probe
  obtain ⟨_,_,_,a,_,_,pre,after,hit,_⟩ := Calls.probeWrite run
  have first := (Calls.Link.ofEffect (annotationEffect read)).trans pre
  have last := after.trans ((Calls.Link.ofEffect ((Pass.Safe.addStep _).run edge)).trans
    (Calls.writesLink ws u))
  rw [← post] at last
  have final := retain first last (k := call.key) (sig := ⟨call.params,true,call.state⟩)
    (by rw [hit]; rfl)
  cases h : c.st.callables.get? call.key with
  | none => rw [h] at final; contradiction
  | some item =>
    rw [h] at final
    cases item <;> cases final
    rfl

/-- These are occurrence lookup laws. The declaration law is needed
only for lookup-dependent annotations, and the action law only at a call.
They contain no statement translations. -/
structure LetLookups (rs : RequestRoots st) : Prop where
  declaration : ∀ {step d b p te e s xs tail n Γ c w z t},
    StmtReached rs step (if step then d+1 else d) b (.let_ p (some te) e s :: xs) tail n Γ c →
    BeforeRhs (p := p) step d b (some te) e w z →
    Annotation.NeedsLookup te → AtDeclaration (scanCx c) te t → w = some t
  /-- Only a resolution without a matching local function still needs
  an origin argument. The positive case follows from valueSignature. -/
  valueCall : ∀ {d b p ann e s xs tail n Γ c w z sp recv args k v u},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c →
    ¬ Draw p e → Probe d b ann e w none z → Calls.CallSite e sp recv args →
    (Check.exprAt d e w).run z = .ok (v,u) → c.resAtRec c.unit sp = some (.fn k) →
    (¬ ∃ ps t, u.callables.get? k = some (.fn ps t)) →
    ∃ ps t, c.st.callables.get? k = some (.fn ps t)

/-- Recover the annotation read before the RHS or its action probe.
Structural annotations replay independently of the caller's state. -/
theorem LetLookups.annotation (laws : LetLookups rs)
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p (some te) e s :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) step d b (some te) e w z)
    (decl : AtDeclaration (scanCx c) te t) : w = some t := by
  by_cases need : Annotation.NeedsLookup te
  · exact laws.declaration (d := d) here start need decl
  have read : ∃ a, ((some te).mapM (Check.tyAt d)).run b = .ok (w,a) := by
    cases step with
    | false => exact ⟨z,start⟩
    | true =>
      obtain ⟨_,a,h,_⟩ := start
      exact ⟨a,h⟩
  obtain ⟨_,run⟩ := read
  rw [Option.mapM_some,← bind_pure_comp] at run
  obtain ⟨_,_,ty,ret⟩ := bindRun run
  cases ret
  obtain ⟨_,_,_,checked⟩ := decl
  exact congrArg some (Annotation.same (f := checkDepth) need ty checked)

/-- The negative action probe belongs to the committed prefix. A choice
or a successful probe has no ordinary expression check at this site. -/
theorem StmtReached.rhsSlot {v u} (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) step d b ann e w z)
    (expr : (Check.exprAt d e w).run z = .ok (v,u)) :
    TypeWrite.Survives c u e.sp := by
  apply here.survives selected
  cases step with
  | false => exact .value start expr
  | true =>
    obtain ⟨plain,_,ann,probe⟩ := start
    exact .step (here.notChoice selected plain) ann probe expr

theorem StmtReached.rawCompatible {v u raw} (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) step d b ann e w z)
    (expr : (Check.exprAt d e w).run z = .ok (v,u))
    (read : c.checkTy e.sp = .ok raw) :
    Check.compatible raw v.ty = true := by
  exact (TypeWrite.read expr (start.effect.record.trans here.frame.recording)
    (here.rhsSlot selected start expr) read).1

theorem NonCall.noKey (h : NonCall e) (c : Cx) : ActionKeyAt c e none := by
  obtain ⟨k,_⟩ := e
  cases k <;> first | rfl | exact False.elim h

theorem LetLookups.noCall (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z) :
    ActionKeyAt (scanCx c) e none ∧ calledAction c e = none := by
  by_cases site : ∃ sp recv args, Calls.CallSite e sp recv args
  · obtain ⟨sp,recv,args,site⟩ := site
    obtain ⟨k,hit⟩ := Calls.scannedKey (here.path.scanned selected here.scan)
      (here.notChoice selected plain)
    obtain ⟨v,u,expr,keep⟩ := here.valueSignature selected plain probe
    have pureCall : ∀ key, c.resAtRec c.unit sp = some (.fn key) →
        ∃ ps t, c.st.callables.get? key = some (.fn ps t) := by
      intro key found
      by_cases hit : ∃ ps t, u.callables.get? key = some (.fn ps t)
      · obtain ⟨ps,t,localFn⟩ := hit
        exact ⟨ps,t,keep localFn⟩
      · exact laws.valueCall here plain probe site expr found hit
    obtain ⟨pureKey,miss⟩ := site.value here.checked selected here.finalState pureCall
    have eq := (Calls.keyRead site hit).1.trans pureKey
    subst k
    exact ⟨hit,miss⟩
  · exact Calls.noSite site _ _

theorem StmtReached.positive {call} (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w (some call) z) :
    ActionKeyAt (scanCx c) e (some call.key) ∧ c.st.fxOps.lookup call.key = none ∧
    c.st.callables.get? call.key = some (.action call.params call.state) ∧
    ∃ recv args f home, calledAction c e = some (call.key,recv,args) ∧
      c.st.fnDefs.get? call.key = some (f,home) := by
  have ⟨_,_,run⟩ := probe
  obtain ⟨sp,recv,args,_,_,site,_,_,_,note⟩ := Calls.probeWrite run
  obtain ⟨m,head,kept⟩ := Log.atHead selected here
  obtain ⟨_,u,ws,_,edge,_,post⟩ := here.boundWrites selected head plain probe
  rw [post] at kept
  have keep := kept.before (((Log.Safe.addStep _).run edge).trans (Log.writes ws u))
  have fx : c.st.fxOps.lookup call.key = none := by
    obtain ⟨_,_,ok⟩ := here.checked
    obtain ⟨history⟩ := checkedHistory ok
    rw [here.finalState,Log.noOperations history]; rfl
  have sig := here.boundSignature selected plain probe
  obtain ⟨k,hit⟩ := Calls.scannedKey (here.path.scanned selected here.scan)
    (here.notChoice selected plain)
  obtain ⟨key,clear⟩ := Calls.keyRead site hit
  have eff := probeEffect probe
  have localWrite := Calls.written note (eff.record.trans here.frame.recording)
    (eff.cur.trans here.frame.unit) (fun _ => (probeOwner probe).trans here.frame.owner)
  obtain ⟨action,item⟩ := site.bound here.checked selected here.finalState
    (keep.resolve localWrite clear) sig
  rw [key.trans action] at hit
  exact ⟨hit,fx,sig,recv,args,item⟩

theorem LetLookups.ordinary (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs)
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs)
      tail (if step then j+2 else j+1) Γ c)
    (start : BeforeRhs (p := p) step d b ann e w z) :
    Replay c ann e w ∧ BodyLimits.RhsScan (scanCx c) j e w ∧
    (¬ Simple p → ∃ raw, c.checkTy e.sp = .ok raw ∧
      BodyLimits.pattern (scanCx c) true (j+1) raw p = .ok ()) := by
  have seen := here.path.scanned selected here.scan
  obtain ⟨a,read,rhs,pat⟩ := seen.ordinary (j := j)
    (by rintro rfl; exact here.notChoice selected start.1)
    (by rintro rfl; exact (laws.noCall selected here start.1 start.2).1)
  have same : w = a ∧ Replay c ann e a := by
    cases read with
    | none =>
      refine ⟨?_,rfl⟩
      cases step
      · change (Option.mapM (Check.tyAt d) (none : Ann)).run b = .ok (w,z) at start
        cases start; rfl
      · obtain ⟨_,_,check,_⟩ := start
        cases check; rfl
    | some h =>
      refine ⟨laws.annotation (d := d) here start h.1,?_⟩
      simp [Replay,Option.mapM,replayRead h.2]; rfl
  obtain ⟨rfl,replay⟩ := same
  refine ⟨replay,rhs,?_⟩
  intro complex
  have notName : BodyLimits.simple p = none := by
    unfold BodyLimits.simple
    split
    · exact False.elim (complex ⟨_,_,_,rfl⟩)
    · rfl
  obtain ⟨raw,read,matched⟩ := pat notName
  change c.tyAtRec c.unit e.sp = some raw at read
  exact ⟨raw,by rw [Cx.checkTy,read]; rfl,matched⟩

theorem LetLookups.stepReads (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c) :
    StepReads d b m c p ann e := by
  refine ⟨here.choiceRead selected,?_,?_⟩
  · rintro plain w t ⟨z,v,u,probe,expr,rfl,_⟩
    obtain ⟨j,rfl,_⟩ := here.letRoom selected plain
    have start : BeforeRhs (p := p) true d b ann e w z := ⟨plain,probe⟩
    obtain ⟨read,_,pat⟩ := laws.ordinary (d := d) (j := j) selected here start
    refine ⟨(laws.noCall selected here plain probe).2,read,?_⟩
    intro complex
    obtain ⟨raw,lookup,_⟩ := pat complex
    exact ⟨raw,lookup,BodyExpr.compatibleLayout (here.rawCompatible (d := d) selected start expr lookup)⟩
  · intro plain w call z probe
    obtain ⟨j,rfl,_⟩ := here.letRoom selected plain
    obtain ⟨key,fx,sig,recv,args,f,home,found,item⟩ := here.positive selected plain probe
    have seen := (here.path.scanned selected here.scan).bound
      (here.notChoice selected plain) key sig
    refine ⟨seen.1,fx,recv,args,f,home,found,?_⟩
    simp only [actionOf,item,sig]; rfl

theorem LetLookups.valueReads {want v after τ} (selected : BodyLimits.roots st = .ok rs)
    (laws : LetLookups rs)
    (here : ValueReached rs d want b (.let_ p ann e s :: xs) tail v after n Γ c τ)
    (source : Rhs d b m p ann e w t)
    (result : ¬ Simple p → ∃ raw, c.tyAtRec c.unit tail.sp = some raw ∧
      Front.lay st Front.layDepth raw = Front.lay st Front.layDepth v.ty) :
    ValueReads c p ann e tail w t τ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.zero_lt_of_lt here.site.budget))
  obtain ⟨z,a,u,start,expr,rfl,_⟩ := source.checked
  obtain ⟨read,_,pat⟩ :=
    laws.ordinary (d := d) (j := j) (w := w) (z := z) selected here.site start
  refine ⟨read,?_⟩
  intro complex
  obtain ⟨raw,lookup,_⟩ := pat complex
  refine ⟨⟨raw,lookup,BodyExpr.compatibleLayout
    (here.site.rawCompatible (d := d) (w := w) selected start expr lookup)⟩,?_⟩
  obtain ⟨_,found,layout⟩ := result complex
  simp only [Cx.tyAt,Cx.checkTy,found,Bind.bind,Except.bind,pure,Except.pure,
    Cx.lay,here.site.finalState,layout,here.result]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
