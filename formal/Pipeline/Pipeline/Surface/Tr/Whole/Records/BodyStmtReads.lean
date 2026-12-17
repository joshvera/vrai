import Pipeline.Surface.Tr.Whole.Records.BodyStmtSites
import Pipeline.Surface.Tr.Whole.Records.BodyStmtValue
import Pipeline.Surface.Tr.Whole.Records.BodyStmtResolution
import Pipeline.Surface.Tr.Whole.Records.BodyStmtSubst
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

private theorem headLog {stmt}
    (head : (if step then Check.stepStmtAt d stmt else binding d stmt).run b = .ok ((),m)) :
    Log.Progress true b m := by
  cases step with
  | true => exact ((Log.step d).stepStmtAt _).run head
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at head
    cases stmt with
    | require | requireLet => contradiction
    | let_ =>
      obtain ⟨_,_,⟨_,_,_,read,expr,_,pat⟩⟩ := rhsRun head
      have safe := Log.step d
      exact ((Log.optMap (fun x => safe.tyAt x true b) (.refl b) read).trans
        ((safe.exprAt _ _).run expr)).trans ((safe.letPatternAt _ _ _).run pat)

/-- Prefixes in both kinds of block keep the type environment of the
committed visit. The caller key comes from the actual binder moves. -/
theorem StmtPath.typeScope (path : StmtPath rs tail step d b xs n Γ c) :
    ∃ entry, BodyEntry.entryAt c.st c.key = .ok entry ∧
      b.tySubst = entry.tySubst ∧ b.selfTy? = entry.selfTy? := by
  induction path with
  | root entry _ =>
    obtain ⟨a,_,commit,_,_,_,_,entered,_⟩ := entry.block
    obtain ⟨final,_,key,_⟩ := BodySound.requestedContext entry.requested
    have keep := Log.Safe.enter.run entered
    exact ⟨a,by rw [final,key]; exact commit.atEntry,keep.subst,keep.self⟩
  | suffix _ head move ih =>
    obtain ⟨a,atEntry,sub,self⟩ := ih
    have keep := headLog head
    have eq := moveCaller move
    refine ⟨a,?_,keep.subst.trans sub,keep.self.trans self⟩
    have stEq := congrArg Cx.st eq
    have keyEq := congrArg Cx.key eq
    simp only [caller] at stEq keyEq
    rw [stEq,keyEq]; exact atEntry

/-- The selected source visit is the one whose block was checked.
All registration precedes it, and both queues preserve the indexes. -/
theorem StmtPath.indexes {g model} (w : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (path : StmtPath rs tail step d b xs n Γ c) :
    Log.indexes true st = Log.indexes true b ∧ b.staticOnly = false ∧
    ∃ finish, Annotation.Caches finish st ∧
      (if step then (steps d rs.state xs tail).run b = .ok ((),finish)
       else ∃ v, (values d (some .bool) xs tail).run b = .ok (v,finish)) := by
  induction path with
  | root entry body =>
    obtain ⟨_,_,committed,_,_,_,_,entered,_⟩ := entry.block
    obtain ⟨_,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage w selected hit
    have found := (BodySound.dispatch pos).1
    rw [key] at found
    have replay := recordingStartOfStable (w := w) (resolvedInputStability w)
    obtain ⟨_,q,visit,keyEq,atStart⟩ := BodyEntry.committedOfSource w replay found
    rw [BodyEntry.entryUnique committed atStart] at entered
    obtain ⟨_,run,last,post⟩ := Log.afterBlock visit
    have keep := (show Log.Safe (checkBlock q.sig q.item) by unfold checkBlock; check_log).run run
    have modes := Pass.modesAt visit
    rw [replay] at modes
    have ordinary : q.start.staticOnly = false := congrArg (fun f => f.2.1) modes
    refine ⟨(last.tables.trans keep.tables).trans (Log.Safe.enter.run entered).tables.symm,
      (Pass.Safe.enter.run (b := true) entered).staticOnly.trans ordinary,?_⟩
    have retained := declarationPreservation selected visit
    rw [keyEq] at retained
    have item := (Prod.mk.inj (Option.some.inj (retained.item.symm.trans entry.installed))).1
    have call := retained.callable
    rw [checkBlock,item,body] at run
    cases step with
    | true =>
      have sig : q.sig.action = true ∧ q.sig.result = rs.state := by
        rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
        · rw [init] at call
          rw [← Option.some.inj call]; exact ⟨rfl,rfl⟩
        · rw [next] at call
          rw [← Option.some.inj call]; exact ⟨rfl,rfl⟩
      rw [ite_eq_left sig.1,sig.2,Check.stepBlock,
        show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at run
      obtain ⟨_,_,hit,core,leave⟩ := scopeRun run
      rw [entered] at hit; cases hit
      exact ⟨_,(Annotation.Caches.checked Pass.Safe.leave Log.Safe.leave leave).trans ⟨post,last.instances⟩,core⟩
    | false =>
      obtain ⟨⟨_,test,_,eq⟩,_⟩ := entry.requested
      have prop := test.property
      unfold BodyLimits.BooleanAt at prop
      rw [eq,prop] at call
      have sig : q.sig = ⟨[rs.state],false,.bool⟩ := (Option.some.inj call).symm
      rw [sig] at run
      simp only [Bool.false_eq_true,↓reduceIte,Check.fnBlock] at run
      rw [Check.block,show checkDepth = (checkDepth-1)+1 from rfl,blockRun] at run
      obtain ⟨_,_,block,ret⟩ := bindRun run
      cases ret
      obtain ⟨_,_,hit,core,leave⟩ := scopeRun block
      rw [entered] at hit; cases hit
      obtain ⟨_,_,value,ret⟩ := bindRun core
      cases ret
      exact ⟨_,(Annotation.Caches.checked Pass.Safe.leave Log.Safe.leave leave).trans ⟨post,last.instances⟩,_,value⟩
  | suffix _ head _ ih =>
    obtain ⟨tables,mode,finish,post,run⟩ := ih
    refine ⟨tables.trans (headLog head).tables.symm,(headEffect head).staticOnly.trans mode,
      finish,post,?_⟩
    cases step with
    | true =>
      obtain ⟨_,hit,rest⟩ := stepsCons run
      simp only [↓reduceIte] at head
      rw [head] at hit; cases hit
      exact rest
    | false =>
      obtain ⟨v,run⟩ := run
      obtain ⟨_,hit,rest⟩ := valuesCons run
      simp only [Bool.false_eq_true,↓reduceIte] at head
      rw [head] at hit; cases hit
      exact ⟨v,rest⟩

private theorem suffixTables {finish state}
    (run : (if step then (steps d state xs tail).run b = .ok ((),finish)
       else ∃ v, (values d (some .bool) xs tail).run b = .ok (v,finish))) :
    Annotation.Caches b finish := by
  have h := Pass.step d
  have log := Log.step d
  cases step with
  | true =>
    induction xs generalizing b with
    | nil =>
      simp only [↓reduceIte,steps,List.forIn_nil,pure_bind] at run
      exact Annotation.Caches.checked (h.stepAt _ _) (log.stepAt _ _) run
    | cons _ _ ih =>
      obtain ⟨_,head,rest⟩ := stepsCons run
      exact (Annotation.Caches.checked (h.stepStmtAt _) (log.stepStmtAt _) head).trans (ih rest)
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨v,run⟩ := run
    induction xs generalizing b with
    | nil =>
      simp only [values,List.forIn_nil,pure_bind] at run
      exact Annotation.Caches.checked (h.exprAt _ _) (log.exprAt _ _) run
    | cons stmt _ ih =>
      obtain ⟨_,head,rest⟩ := valuesCons run
      cases stmt with
      | require | requireLet => contradiction
      | let_ =>
        obtain ⟨_,_,⟨_,_,_,read,expr,_,pat⟩⟩ := rhsRun head
        have ann := Annotation.Caches.mk
          ((Pass.optMap (fun x => h.tyAt x true b) (.refl b) read).tables rfl)
          (Log.optMap (fun x => log.tyAt x true b) (.refl b) read).instances
        exact ann.trans ((Annotation.Caches.checked (h.exprAt _ _) (log.exprAt _ _) expr).trans
          ((Annotation.Caches.checked (h.letPatternAt _ _ _) (log.letPatternAt _ _ _) pat).trans (ih rest)))

/-- Follow the actual RHS, pattern bindings, remaining statements and
callable exit. The action probe can itself fill a cache before the RHS. -/
theorem StmtReached.annotationTables {a}
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := p) step d b ann e w z)
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a)) : Annotation.Caches a st := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨_,_,finish,post,run⟩ := here.path.indexes history selected
  have h := Pass.step d
  have log := Log.step d
  cases step with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨v,run⟩ := run
    obtain ⟨_,head,rest⟩ := valuesCons run
    obtain ⟨_,_,⟨_,_,_,first,expr,_,pat⟩⟩ := rhsRun head
    rw [read] at first; cases first
    have suffix := suffixTables (step := false) (state := rs.state) (d := d)
      (b := _) (xs := xs) (tail := tail) (finish := finish) ⟨v,rest⟩
    have rhs := Annotation.Caches.checked (h.exprAt _ _) (log.exprAt _ _) expr
    have bind := Annotation.Caches.checked (h.letPatternAt _ _ _) (log.letPatternAt _ _ _) pat
    exact rhs.trans (bind.trans (suffix.trans post))
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨_,head,rest⟩ := stepsCons run
    obtain ⟨_,u,expr,eq⟩ := here.valueWrites selected head start.1 start.2
    obtain ⟨_,first,probe⟩ := start.2
    rw [read] at first; cases first
    rw [eq] at rest
    have suffix := suffixTables (step := true) (state := rs.state) (d := d+1)
      (b := _) (xs := xs) (tail := tail) (finish := finish) rest
    have writes (ws : List BodyBindings.Write) (u : St) :
        Annotation.Caches u (ws.foldl BodyBindings.push u) := by
      induction ws generalizing u with
      | nil => exact ⟨.refl _,fun _ _ h => h⟩
      | cons x _ ih =>
        exact Annotation.Caches.trans (t := BodyBindings.push u x)
          ⟨.same rfl rfl rfl rfl rfl rfl rfl,fun _ _ h => h⟩ (ih (BodyBindings.push u x))
    have probeCache := Annotation.Caches.checked (h.actionCallAt _) (log.actionCallAt _) probe
    have rhs := Annotation.Caches.checked (h.exprAt _ _) (log.exprAt _ _) expr
    exact probeCache.trans (rhs.trans ((writes _ u).trans (suffix.trans post)))

theorem StmtReached.declaration (here : StmtReached rs step d b xs tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (decl : AtDeclaration (scanCx c) te t) :
    ∃ source finish : St, Annotation.context source = Annotation.context b ∧ Annotation.Caches st source ∧
      (Check.ty te).run source = .ok (t,finish) := by
  obtain ⟨entry,atEntry,sub,self⟩ := here.path.typeScope
  obtain ⟨_,_,checked⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory checked
  have tables := (here.path.indexes history selected).1
  obtain ⟨source,finish,src,run⟩ := decl
  change (do
    let start ← (BodyEntry.entryAt c.st c.key).toOption
    guard (start.cur == c.unit && start.within == some c.key)
    return { c.st with tySubst := start.tySubst, selfTy? := start.selfTy?,
                       within := start.within, inMono := start.inMono, synthetic := start.synthetic }
    : Option St) = some source at src
  rw [atEntry] at src
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some] at src
  generalize guardEq : (guard (entry.cur == c.unit && entry.within == some c.key) : Option Unit) = test at src
  refine ⟨{ source with cur := (scanCx c).unit },finish,?_⟩
  cases test <;> cases src
  refine ⟨?_,by rw [← here.finalState]; exact ⟨.same rfl rfl rfl rfl rfl rfl rfl,fun _ _ h => h⟩,run⟩
  apply Annotation.contextEq
  · change Log.indexes true c.st = _
    rw [here.finalState]
    exact tables
  · exact here.frame.unit.symm
  · exact sub.symm
  · exact self.symm

/-- For every branch that records a dispatch, the final function target
must be the one read before the arguments. Constructor writes cannot
produce this target, even through instance fallback. -/
theorem StmtReached.valueDispatch {sp recv args k}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z)
    (site : Calls.CallSite e sp recv args) (regular : ¬ Calls.MaySkip d z w e)
    (clear : Calls.Clear c sp) (found : c.resAtRec c.unit sp = some (.fn k)) :
    ∃ ps t, c.st.callables.get? k = some (.fn ps t) := by
  obtain ⟨m,head,retain⟩ := here.headSignature selected
  obtain ⟨m',head',keep⟩ := Log.atHead selected here
  rw [head] at head'; cases head'
  obtain ⟨v,u,expr,post⟩ := here.valueWrites selected head plain probe
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨witness⟩ := checkedHistory hc
  have mode := (probeEffect probe).staticOnly.trans (here.path.indexes witness selected).2.1
  obtain ⟨i,raw,a,body,⟨_,tag,note,read⟩,after,history⟩ := Calls.callWrite mode site regular expr
  rw [post] at keep
  have live := keep.before (history.trans (Log.writes _ u))
  have effect := (probeEffect probe).trans (((Pass.step i).exprBodyAt _ _).run body)
  have owner := (exprBodyOwner body).trans ((probeOwner probe).trans here.frame.owner)
  have write := Calls.written note (effect.record.trans here.frame.recording)
    (effect.cur.trans here.frame.unit) (fun _ => owner)
  have target := live.dispatch write clear
  rw [found] at target
  have eq : tag = .fn k := by
    cases tag <;> try contradiction
    cases target; rfl
  obtain ⟨mid,ps,t,first,last,hit⟩ := read k eq
  have before := Calls.Link.ofEffect ((probeEffect probe).trans first)
  have rest := (Calls.Link.ofEffect (last.trans after)).trans
    (Calls.writesLink (BodyBindings.writes d p v.ty v.plain) u)
  rw [← post] at rest
  have final := retain before rest (k := k) (sig := ⟨ps,false,t⟩) (by rw [hit]; rfl)
  refine ⟨ps,t,?_⟩
  cases h : c.st.callables.get? k with
  | none => rw [h] at final; contradiction
  | some item =>
    rw [h] at final
    cases item <;> cases final
    rfl

/-- Locate the chosen call in the source item of this very visit. The
preceding checker steps identify the prefix even for repeated lets. -/
theorem StmtReached.callSites {sp recv args}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (site : Calls.CallSite e sp recv args) :
    Sites.InSource st c.unit p ann e s xs tail sp recv args := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨witness⟩ := checkedHistory hc
  obtain ⟨_,i,q,ss,loc,start,visit,_,body,entered,before⟩ :=
    here.path.actionOccurrence witness selected rfl
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  obtain ⟨phases⟩ := phases witness
  have mem := List.mem_of_getElem? pos
  have row := Slots.lines phases (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have unit : c.unit = Slots.home v.job :=
    here.frame.unit.symm.trans (before.progress.cur.trans
      ((Pass.Safe.enter.run (b := true) entered).cur.trans
        ((Log.visitLog (witness.completed v mem)).block _ hit).1))
  have src := row.source
  rw [← (row.block _ hit).2.1] at src
  have bound := Sites.source (k := Sites.resolution sp)
    (BodyLimits.roots_spanInjective selected) row.unit src
  have cut {ys u} (steps : Before (checkDepth-1) start ss u ys) : ∃ pre, ss = pre ++ ys := by
    induction steps with
    | here => exact ⟨[],rfl⟩
    | @next _ _ x _ _ _ ih =>
      obtain ⟨pre,rfl⟩ := ih
      exact ⟨pre ++ [x],by simp⟩
  obtain ⟨pre,rfl⟩ := cut before
  rw [unit]
  refine ⟨q.item,src,pre,loc,body,Sites.separate (p := p) (s := s) site ?_⟩
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites] at bound
  exact bound

/-- The remaining lookup obligation concerns inherited dispatch. -/
structure LetLookups (rs : RequestRoots st) : Prop where
  /-- A call that may omit its write still needs an origin argument
  if the scanner permits the read and there is no local signature. -/
  valueCall : ∀ {d b p ann e s xs tail n Γ c w z sp recv args k v u},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c →
    ¬ Draw p e → Probe d b ann e w none z → Calls.CallSite e sp recv args →
    (Check.exprAt d e w).run z = .ok (v,u) →
    Log.Origin b (.let_ p ann e s :: xs) tail c sp k →
    Sites.InSource st c.unit p ann e s xs tail sp recv args →
    Calls.MaySkip d z w e → ¬ Calls.Veto e → (¬ ∃ ps t, u.callables.get? k = some (.fn ps t)) →
    ∃ ps t, c.st.callables.get? k = some (.fn ps t)

/-- Recover the annotation read before the RHS or its action probe.
Use the committed substitution and receiver for local names. -/
theorem StmtReached.annotation
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p (some te) e s :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) step d b (some te) e w z)
    (decl : AtDeclaration (scanCx c) te t) : w = some t := by
  have read : ∃ a, ((some te).mapM (Check.tyAt d)).run b = .ok (w,a) := by
    cases step with
    | false => exact ⟨z,start⟩
    | true =>
      obtain ⟨_,a,h,_⟩ := start
      exact ⟨a,h⟩
  obtain ⟨_,run⟩ := read
  have later := here.annotationTables (d := d) selected start run
  rw [Option.mapM_some,← bind_pure_comp] at run
  obtain ⟨_,_,ty,ret⟩ := bindRun run
  cases ret
  obtain ⟨src,_,scope,replay,checked⟩ := here.declaration selected decl
  exact congrArg some ((Annotation.checked ty).agree (f := checkDepth) (s := b) (t := src) rfl scope ty checked (later.trans replay))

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
    obtain ⟨k,hitScan⟩ := Calls.scannedKey (here.path.scanned selected here.scan)
      (here.notChoice selected plain)
    obtain ⟨v,u,expr,keep⟩ := here.valueSignature selected plain probe
    have pureCall : ∀ key, c.resAtRec c.unit sp = some (.fn key) →
        ∃ ps t, c.st.callables.get? key = some (.fn ps t) := by
      intro key found
      by_cases hit : ∃ ps t, u.callables.get? key = some (.fn ps t)
      · obtain ⟨ps,t,localFn⟩ := hit
        exact ⟨ps,t,keep localFn⟩
      · by_cases skip : Calls.MaySkip d z w e
        · exact laws.valueCall here plain probe site expr
            (Log.origin selected here found) (here.callSites selected site)
            skip (Calls.notVeto site hitScan found) hit
        · exact here.valueDispatch selected plain probe site skip (Calls.keyRead site hitScan).2 found
    obtain ⟨pureKey,miss⟩ := site.value here.checked selected here.finalState pureCall
    have eq := (Calls.keyRead site hitScan).1.trans pureKey
    subst k
    exact ⟨hitScan,miss⟩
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
      refine ⟨here.annotation (d := d) selected start h.1,?_⟩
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
