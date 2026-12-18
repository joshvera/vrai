import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartIf
import Pipeline.Surface.Tr.Whole.Records.BodyStmtSilent
import Pipeline.Surface.Tr.Whole.Records.BodyStmtReady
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

/-- The two expression wrappers only write type and coercion information. -/
theorem wrapperTables {raw v u}
    (trace : BodyExpr.Trace d b e w raw m v u) :
    u.resAt = m.resAt ∧ u.monoRes = m.monoRes := by
  obtain ⟨a,inner,expected,_⟩ := trace.continuation
  have first : a.resAt = m.resAt ∧ a.monoRes = m.monoRes := by
    exact Apart.innerTables trace.body inner
  rw [← first.1,← first.2]
  exact Apart.expectedTables expected

theorem valueChildren {sp recv args v u} (site : CallSite e sp recv args)
    (skip : MaySkip d z w e) (allowed : ¬ Veto e)
    (probe : Probe d b ann e w none z) (expr : (Check.exprAt d e w).run z = .ok (v,u)) :
    ∃ a m, (ann.mapM (Check.tyAt d)).run b = .ok (w,a) ∧
      Children recv args a m ∧ u.resAt = m.resAt ∧ u.monoRes = m.monoRes := by
  obtain ⟨a,read,neg⟩ := probe
  obtain ⟨i,raw,m,rfl,trace⟩ := BodyExpr.traceExpr expr
  refine ⟨a,m,read,(probeChildren site skip neg).trans ?_,wrapperTables trace⟩
  have body := trace.body
  cases i with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    cases i with
    | zero =>
      cases site <;> rw [Check.exprBodyAt.eq_def] at body <;> cases body
    | succ i =>
      apply builtinChildren site skip _ body
      rintro _ _ _ rfl
      exact allowed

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

/-- The committed part of a caller after a given state. Preserve type
declarations and the selected resolution history across the same suffix. -/
structure RhsSuffix (c : Cx) (u : St) : Prop where
  tables : Pass.Tables u c.st
  retained : Log.Retained c u

theorem RhsSuffix.before {a u : St} (post : RhsSuffix c u)
    (tables : Pass.Tables a u) (log : Log.Progress true a u) : RhsSuffix c a :=
  ⟨tables.trans post.tables,post.retained.before log⟩

private theorem RhsSuffix.checked {α} {f : Check.M α} {a u : St} {y}
    (post : RhsSuffix c u) (tables : Pass.Safe f) (log : Log.Safe f)
    (run : f.run a = .ok (y,u)) : RhsSuffix c a :=
  post.before (tables.tables run) (log.run run)

private theorem RhsSuffix.callerEq {other : Cx} {u} (post : RhsSuffix c u)
    (eq : caller other = caller c) : RhsSuffix other u := by
  have stEq := congrArg Cx.st eq
  have keyEq := congrArg Cx.key eq
  simp only [caller] at stEq keyEq
  refine ⟨by rw [stEq]; exact post.tables,⟨by rw [stEq]; exact post.retained.toHistory,?_⟩⟩
  rw [stEq,keyEq]
  exact post.retained.fallback

/-- The selected source visit is the one whose block was checked.
All registration precedes it, and both queues preserve the indexes. -/
theorem StmtPath.indexes {g model} (w : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (path : StmtPath rs tail step d b xs n Γ c) :
    Log.indexes true st = Log.indexes true b ∧ b.staticOnly = false ∧
    ∃ finish, RhsSuffix c finish ∧
      (if step then (steps d rs.state xs tail).run b = .ok ((),finish)
       else ∃ v, (values d (some .bool) xs tail).run b = .ok (v,finish)) := by
  induction path with
  | @root _ _ cx _ _ _ entry body =>
    obtain ⟨_,_,committed,_,_,_,_,entered,_⟩ := entry.block
    obtain ⟨_,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage w selected hit
    have found := (BodySound.dispatch pos).1
    rw [key] at found
    have replay := recordingStartOfStable (w := w) (resolvedInputStability w)
    obtain ⟨_,q,visit,keyEq,atStart⟩ := BodyEntry.committedOfSource w replay found
    rw [BodyEntry.entryUnique committed atStart] at entered
    obtain ⟨exit,run,last,post⟩ := Log.afterBlock visit
    have keep := (show Log.Safe (checkBlock q.sig q.item) by unfold checkBlock; check_log).run run
    have after : RhsSuffix cx exit := by
      obtain ⟨final,_,key,_⟩ := BodySound.requestedContext entry.requested
      refine ⟨by rw [final]; exact post,⟨by rw [final]; exact last,?_⟩⟩
      intro off address
      rw [final,key,← keyEq]
      exact Log.noShadow selected visit (keep.mode.symm.trans off) address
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
      exact ⟨_,after.checked Pass.Safe.leave Log.Safe.leave leave,core⟩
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
      exact ⟨_,after.checked Pass.Safe.leave Log.Safe.leave leave,_,value⟩
  | suffix _ head move ih =>
    obtain ⟨tables,mode,finish,post,run⟩ := ih
    refine ⟨tables.trans (headLog head).tables.symm,(headEffect head).staticOnly.trans mode,
      finish,post.callerEq (moveCaller move),?_⟩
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
       else ∃ v, (values d (some .bool) xs tail).run b = .ok (v,finish)))
    (post : RhsSuffix c finish) : RhsSuffix c b := by
  have h := Pass.step d
  have log := Log.step d
  cases step with
  | true =>
    induction xs generalizing b with
    | nil =>
      simp only [↓reduceIte,steps,List.forIn_nil,pure_bind] at run
      exact post.checked (h.stepAt _ _) (log.stepAt _ _) run
    | cons _ _ ih =>
      obtain ⟨_,head,rest⟩ := stepsCons run
      exact (ih rest).checked (h.stepStmtAt _) (log.stepStmtAt _) head
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨v,run⟩ := run
    induction xs generalizing b with
    | nil =>
      simp only [values,List.forIn_nil,pure_bind] at run
      exact post.checked (h.exprAt _ _) (log.exprAt _ _) run
    | cons stmt _ ih =>
      obtain ⟨_,head,rest⟩ := valuesCons run
      have progress := headLog (step := false) (d := d) (stmt := stmt) head
      cases stmt with
      | require | requireLet => contradiction
      | let_ =>
        obtain ⟨_,_,⟨_,_,_,read,expr,_,pat⟩⟩ := rhsRun head
        have ann := (Pass.optMap (fun x => h.tyAt x true b) (.refl b) read).tables rfl
        have check := (h.exprAt _ _).tables expr
        have bind := (h.letPatternAt _ _ _).tables pat
        exact (ih rest).before (ann.trans (check.trans bind)) progress

/-- Cut the committed suffix immediately after the initializer check.
In an action, the negative probe starts the actual expression visit. -/
theorem StmtReached.rhsCaches
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := p) step d b ann e w z)
    : ∃ v u, (Check.exprAt d e w).run z = .ok (v,u) ∧ RhsSuffix c u := by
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
    change (ann.mapM (Check.tyAt d)).run b = .ok (w,z) at start
    rw [start] at first; cases first
    have suffix := suffixTables (step := false) (state := rs.state) (d := d)
      (b := _) (xs := xs) (tail := tail) (finish := finish) ⟨v,rest⟩ post
    have bind := suffix.checked (h.letPatternAt _ _ _) (log.letPatternAt _ _ _) pat
    exact ⟨_,_,expr,bind⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨_,head,rest⟩ := stepsCons run
    obtain ⟨_,u,expr,eq⟩ := here.valueWrites selected head start.1 start.2
    rw [eq] at rest
    have suffix := suffixTables (step := true) (state := rs.state) (d := d+1)
      (b := _) (xs := xs) (tail := tail) (finish := finish) rest post
    have writes (ws : List BodyBindings.Write) (u : St) :
        Pass.Tables u (ws.foldl BodyBindings.push u) := by
      induction ws generalizing u with
      | nil => exact .refl _
      | cons x _ ih =>
        exact Pass.Tables.trans (t := BodyBindings.push u x)
          (.same rfl rfl rfl rfl rfl rfl rfl) (ih (BodyBindings.push u x))
    exact ⟨_,_,expr,suffix.before (writes _ u) (Log.writes _ u)⟩

/-- Follow the actual RHS, pattern bindings, remaining statements and
callable exit. The action probe can itself fill a cache before the RHS. -/
theorem StmtReached.annotationTables {a}
    (here : StmtReached rs step (if step then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (start : BeforeRhs (p := p) step d b ann e w z)
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (w,a)) : Annotation.Caches a st := by
  obtain ⟨_,_,expr,post⟩ := here.rhsCaches selected start
  have after : Annotation.Caches _ c.st := ⟨post.tables,post.retained.instances⟩
  rw [here.finalState] at after
  have rhs := (Annotation.Caches.checked ((Pass.step d).exprAt _ _)
    ((Log.step d).exprAt _ _) expr).trans after
  cases step with
  | false =>
    change (ann.mapM (Check.tyAt d)).run b = .ok (w,z) at start
    rw [read] at start
    cases start
    exact rhs
  | true =>
    obtain ⟨_,first,probe⟩ := start.2
    rw [read] at first
    cases first
    exact (Annotation.Caches.checked ((Pass.step d).actionCallAt _)
      ((Log.step d).actionCallAt _) probe).trans rhs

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

def Sites.Placement {g model st} (witness : History g model st) (i : Nat)
    (b : St) (c : Cx) (p : Pattern) (ann : Option TypeExpr) (e : SExpr) (s : Span)
    (xs : List SStmt) (tail : SExpr) (sp : Span) (recv : Option SExpr) (args : List Arg) : Prop :=
    ∃ q pre loc start, At witness i q ∧ q.sig.action = true ∧ q.start.cur = c.unit ∧
      q.item ∈ Slots.sourceFns st c.unit ∧
      q.item.body = .mk (pre ++ .let_ p ann e s :: xs) tail loc ∧
      Check.enter.run q.start = .ok ((),start) ∧
      Before (checkDepth-1) start (pre ++ .let_ p ann e s :: xs) b (.let_ p ann e s :: xs) ∧
      (∀ item ∈ st.units[c.unit]!.file.items, Sites.Outside (Sites.resolution sp) q.item item) ∧
      Sites.Separate sp (checkDepth-1) pre ann recv args xs tail

/-- The source reservation, checker prefix, and span separation all
belong to the same committed visit. -/
theorem StmtReached.placed {sp recv args g model} (witness : History g model st)
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (site : Calls.CallSite e sp recv args) :
    ∃ i, Sites.Placement witness i b c p ann e s xs tail sp recv args := by
  obtain ⟨_,i,q,ss,loc,start,visit,action,body,entered,before⟩ :=
    here.path.actionOccurrence witness selected rfl
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  obtain ⟨phases⟩ := phases witness
  have mem := List.mem_of_getElem? pos
  have row := Slots.lines phases (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have current := (Pass.Safe.enter.run (b := true) entered).cur.symm.trans
    (before.progress.cur.symm.trans here.frame.unit)
  have unit : c.unit = Slots.home v.job :=
    current.symm.trans ((Log.visitLog (witness.completed v mem)).block _ hit).1
  have src := row.source
  rw [← (row.block _ hit).2.1] at src
  have bound := Sites.source (k := Sites.resolution sp)
    (BodyLimits.roots_spanInjective selected) row.unit src
  obtain ⟨pre,rfl⟩ := Sites.preceding before
  unfold Sites.Placement
  rw [unit]
  have paid := Sites.reservedBody site body
  have outside := Sites.outside (BodyLimits.roots_spanInjective selected) row.unit src paid
  refine ⟨i,q,pre,loc,start,visit,action,current.trans unit,src,body,entered,before,outside,
    Sites.separate (p := p) (s := s) site ?_⟩
  rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites] at bound
  exact bound

/-- Locate the chosen call in the source item of this very visit. The
preceding checker steps identify the prefix even for repeated lets. -/
theorem StmtReached.callSites {sp recv args}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (site : Calls.CallSite e sp recv args) :
    Sites.InSource st c.unit p ann e s xs tail sp recv args := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨witness⟩ := checkedHistory hc
  obtain ⟨_,q,pre,loc,_,_,_,_,src,body,_,_,outside,sep⟩ := here.placed witness selected site
  exact ⟨q.item,src,pre,loc,body,outside,sep⟩

namespace Sites
open BodyLimits.Occurrence

/-- A successful value check changed the selected slot despite its
resolution key being absent from the checked expression. -/
def Change (sp : Span) (P : St → Prop) :=
  ∃ x d w a v b, Apart.Clear sp (.expr x) ∧
    (Check.exprAt d x w).run a = .ok (v,b) ∧ ¬ P a ∧ P b

variable {sp : Span} {recv : Option SExpr} {args : List Arg} {pre : List SStmt}

def Hit (c : Cx) (sp : Span) (k : String) (a : St) :=
  a.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = some (.fn k)

theorem children {k} (sep : Separate sp n pre ann recv args xs tail)
    (path : Calls.Children recv args b m)
    (before : ¬ Hit c sp k b) (after : Hit c sp k m) : Change sp (Hit c sp k) := by
  induction path with
  | refl => contradiction
  | receiver loc run => exact ⟨_,_,_,_,_,_,⟨_,sep.receiver _ loc⟩,run,before,after⟩
  | argument arg run => exact ⟨_,_,_,_,_,_,⟨_,sep.arguments _ arg⟩,run,before,after⟩
  | ensure run =>
    unfold Hit at after
    rw [Calls.Setup.ensure _ _ run] at after
    exact (before after).elim
  | @trans a u z _ _ left right =>
    by_cases middle : Hit c sp k u
    · exact left before middle
    · exact right middle after

private theorem valuesOfNoChange {k limit} (no : ¬ Change sp (Hit c sp k)) :
    Apart.Values ⟨c.key,c.unit,sp,k⟩ limit := by
  rintro depth _ x want ⟨fuel,room⟩ u v a run late
  apply Classical.byContradiction
  intro early
  exact no ⟨x,depth,want,u,a,v,⟨fuel,room⟩,run,early,late⟩

theorem statementChange {k x}
    (room : AtMost (resolution sp) (Slots.statements n x) 0)
    (run : (Check.stepStmtAt d x).run b = .ok ((),m))
    (before : ¬ Hit c sp k b) (after : Hit c sp k m) : Change sp (Hit c sp k) := by
  apply Classical.byContradiction
  intro no
  exact before (Apart.statement (valuesOfNoChange no) room run after)

theorem earlier {ss start k} (path : Before d start ss b xs) :
    ∃ pre, ss = pre ++ xs ∧ (¬ Hit c sp k start → Hit c sp k b →
      ∀ n, (∀ x ∈ pre, AtMost (resolution sp) (Slots.statements n x) 0) → Change sp (Hit c sp k)) := by
  induction path with
  | here => exact ⟨[],rfl,fun before after => (before after).elim⟩
  | @next a u x ys _ run ih =>
    obtain ⟨pre,rfl,left⟩ := ih
    refine ⟨pre ++ [x],by simp,?_⟩
    intro before after i apart
    by_cases mid : Hit c sp k a
    · exact left before mid i fun y h => apart y (List.mem_append_left _ h)
    · exact statementChange (apart x (by simp)) run mid after

theorem later {state k} (room : AtMost (resolution sp) (suffix n xs tail) 0)
    (run : (steps d state xs tail).run b = .ok ((),m))
    (before : ¬ Hit c sp k b) (after : Hit c sp k m) : Change sp (Hit c sp k) := by
  induction xs generalizing b with
  | nil =>
    simp only [steps,List.forIn_nil,pure_bind] at run
    apply Classical.byContradiction
    intro no
    exact before ((Apart.tail d (valuesOfNoChange no)).1 tail state ⟨n,room⟩ run after)
  | cons x xs ih =>
    obtain ⟨a,head,rest⟩ := stepsCons run
    obtain ⟨first,last⟩ := room.suffixCons
    by_cases mid : Hit c sp k a
    · exact statementChange first head before mid
    · exact ih last rest mid

private theorem pushed (ws : List BodyBindings.Write) (a : St) :
    (ws.foldl BodyBindings.push a).monoRes = a.monoRes := by
  induction ws generalizing a with
  | nil => rfl
  | cons x _ ih => exact ih (BodyBindings.push a x)

private theorem ordinaryBindings (ws : List BodyBindings.Write) (a : St) :
    (ws.foldl BodyBindings.push a).resAt = a.resAt := by
  induction ws generalizing a with
  | nil => rfl
  | cons x _ ih => exact ih (BodyBindings.push a x)

theorem Installs.head {a k j}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail j Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z)
    (site : Calls.CallSite e sp recv args) (skip : Calls.MaySkip d z w e)
    (allowed : ¬ Calls.Veto e) (sep : Separate sp n pre ann recv args xs tail)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m))
    (before : Flow a b) (change : Installs c.unit sp k b m) : LocalWrite a c.unit sp k := by
  obtain ⟨v,u,expr,post⟩ := here.valueWrites selected head plain probe
  obtain ⟨start,y,read,path,same,_⟩ := Calls.valueChildren site skip allowed probe expr
  obtain ⟨miss,hit⟩ := change
  rw [post,ordinaryBindings,same] at hit
  cases ann with
  | none =>
    cases read
    exact Installs.children sep path before ⟨miss,hit⟩
  | some te =>
    rw [Option.mapM_some,← bind_pure_comp] at read
    obtain ⟨_,_,check,ret⟩ := bindRun read
    cases ret
    by_cases mid : start.resAt.get? (c.unit,sp.lo,sp.hi) = some (.fn k)
    · exact .annotation before (sep.annotation _ rfl) check ⟨miss,mid⟩
    · exact Installs.children sep path (before.trans ⟨((Log.step d).tyAt _).run check,
        ((Pass.step d).tyAt _).progress check,
        Ordinary.carry check fun _ => (Ordinary.step d).tyAt _ Ordinary.mutedTy⟩) ⟨mid,hit⟩

theorem headChange {k}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail j Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z)
    (site : Calls.CallSite e sp recv args) (skip : Calls.MaySkip d z w e)
    (allowed : ¬ Calls.Veto e) (sep : Separate sp n pre ann recv args xs tail)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e s)).run b = .ok ((),m))
    (before : ¬ Hit c sp k b) (after : Hit c sp k m) : Change sp (Hit c sp k) := by
  obtain ⟨v,u,expr,post⟩ := here.valueWrites selected head plain probe
  obtain ⟨a,y,read,path,_,same⟩ := Calls.valueChildren site skip allowed probe expr
  unfold Hit at after
  rw [post,pushed,same] at after
  by_cases mid : Hit c sp k a
  · cases ann with
    | none => cases read; contradiction
    | some ty =>
      rw [Option.mapM_some,← bind_pure_comp] at read
      obtain ⟨_,_,h,ret⟩ := bindRun read
      cases ret
      apply Classical.byContradiction
      intro no
      exact before (Apart.ty (valuesOfNoChange no) (sep.annotation _ rfl) h mid)
  · exact children sep path mid after

/-- Induction on checker fuel provides both the full expression check
and the uncoerced probes used in binary chains. -/
theorem noChange {k} : ¬ Change sp (Hit c sp k) := by
  intro change
  let r : Apart.Slot := ⟨c.key,c.unit,sp,k⟩
  have step : ∀ d, Apart.Bodies r d := by
    intro d
    induction d with
    | zero => intro j lt; omega
    | succ d ih =>
      intro j lt
      by_cases smaller : j < d
      · exact ih j smaller
      have eq : j = d := by omega
      subst j
      have values : Apart.Values r d := by
        intro depth le x w clear s t v run hit
        obtain ⟨i,raw,u,rfl,trace⟩ := BodyExpr.traceExpr run
        apply ih i (by omega) x w clear trace.body
        unfold Apart.Slot.hit at hit
        rw [(Calls.wrapperTables trace).2] at hit
        exact hit
      intro x w clear
      cases d with
      | zero => rw [Check.exprBodyAt.eq_def]; exact Apart.failure
      | succ d => exact Apart.dispatch values.prev ih.prev clear
  obtain ⟨x,d,w,a,v,b,clear,run,early,late⟩ := change
  obtain ⟨i,raw,u,rfl,trace⟩ := BodyExpr.traceExpr run
  apply early
  apply step (i+1) i (Nat.lt_succ_self _) x w clear trace.body
  unfold Hit at late
  rw [(Calls.wrapperTables trace).2] at late
  exact late

def Inherited (c : Cx) (sp : Span) (k : String) : Prop :=
  c.st.monoRes.get? (c.key,c.unit,sp.lo,sp.hi) = none ∧
    c.st.resAt.get? (c.unit,sp.lo,sp.hi) = some (.fn k)

end Sites

/-- An inherited specialization would require a write by an operation
whose resolution sites are disjoint from the callee. -/
theorem StmtReached.inherited {sp recv args k}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z)
    (site : Calls.CallSite e sp recv args) (skip : Calls.MaySkip d z w e)
    (allowed : ¬ Calls.Veto e)
    (origin : Log.Origin b (.let_ p ann e s :: xs) tail c sp k) :
    Sites.Inherited c sp k := by
  cases origin with
  | ordinary miss hit => exact ⟨miss,hit⟩
  | @specialized g model final history i q ss loc start finish same atBlock key action
      body entered prev block _ empty hit _ =>
    exfalso
    apply Sites.noChange (sp := sp) (c := c) (k := k)
    have eq := same.symm.trans here.finalState
    clear same
    subst final
    have depth := (here.path.actionOccurrence history selected rfl).1
    obtain ⟨v,pos,atQ⟩ := Option.bind_eq_some_iff.mp atBlock.position
    obtain ⟨ph⟩ := phases history
    have row := Slots.lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
      (List.mem_of_getElem? pos)
    have src := row.source
    rw [← (row.block _ atQ).2.1] at src
    have bound := Sites.source (k := Sites.resolution sp)
      (BodyLimits.roots_spanInjective selected) row.unit src
    rw [Slots.bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,Slots.blockSites] at bound
    obtain ⟨pre,cut,left⟩ := Sites.earlier (sp := sp) (c := c) (k := k) prev
    rw [cut] at bound
    have apart := Sites.separate (p := p) (s := s) (pre := pre) site bound
    rw [key] at empty hit
    by_cases first : Sites.Hit c sp k b
    · apply left _ first _ apart.earlier
      cases entered
      unfold Sites.Hit
      change q.start.monoRes.get? _ ≠ _
      rw [empty]
      intro bad; cases bad
    rw [checkBlock,ite_eq_left action,body,Check.stepBlock,
      show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at block
    obtain ⟨_,last,entry,run,leave⟩ := scopeRun block
    rw [entered] at entry; cases entry
    obtain ⟨a,head,rest⟩ := stepsCons (prev.rest run)
    by_cases mid : Sites.Hit c sp k a
    · rw [← depth] at head
      exact Sites.headChange selected here plain probe site skip allowed apart head first mid
    · apply Sites.later apart.later rest mid
      cases leave
      exact hit

/-- An inherited target requires an actual change to the ordinary
table in this run, classified relative to this exact action. -/
theorem StmtReached.ordinaryWriter {sp recv args k g model}
    {history : History g model st} (ph : Phases history)
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (site : Calls.CallSite e sp recv args) (found : Sites.Inherited c sp k) :
    ∃ i, Sites.Placement history i b c p ann e s xs tail sp recv args ∧
      Sites.Writer ph i c.unit sp k := by
  obtain ⟨i,placed⟩ := here.placed history selected site
  refine ⟨i,placed,?_⟩
  obtain ⟨q,pre,loc,start,atQ,_,unit,_,body,_⟩ := placed
  have hit := found.2
  rw [here.finalState] at hit
  exact Sites.writer selected ph atQ site body unit hit

/-- A skipped dispatch cannot itself introduce an ordinary target.
Locate the change in a disjoint child, a sibling or a declaration
check, retaining the path from this block's actual entry. -/
theorem StmtReached.localWrite {sp recv args k g model i q finish}
    {history : History g model st}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z)
    (site : Calls.CallSite e sp recv args) (skip : Calls.MaySkip d z w e)
    (allowed : ¬ Calls.Veto e)
    (placed : Sites.Placement history i b c p ann e s xs tail sp recv args)
    (atQ : At history i q)
    (block : (checkBlock q.sig q.item).run q.start = .ok ((),finish))
    (change : Sites.Installs c.unit sp k q.start finish) :
    Sites.LocalWrite q.start c.unit sp k := by
  obtain ⟨r,pre,loc,start,atR,action,_,_,body,entered,prev,_,sep⟩ := placed
  cases Option.some.inj (atQ.position.symm.trans atR.position)
  have depth := (here.path.actionOccurrence history selected rfl).1
  rw [checkBlock,ite_eq_left action,body,Check.stepBlock,
    show checkDepth = (checkDepth-1)+1 from rfl,stepBlockRun] at block
  obtain ⟨_,last,entry,run,leave⟩ := scopeRun block
  rw [entered] at entry; cases entry
  have beginFlow : Sites.Flow q.start start :=
    ⟨Log.Safe.enter.run entered,Pass.Safe.enter.progress entered,
      Ordinary.carry entered fun _ => Ordinary.Safe.enter⟩
  by_cases first : b.resAt.get? (c.unit,sp.lo,sp.hi) = some (.fn k)
  · apply Sites.Installs.earlier prev rfl sep.earlier beginFlow
    cases entered; exact ⟨change.1,first⟩
  have before := beginFlow.trans (.prefix prev)
  obtain ⟨a,head,rest⟩ := stepsCons (prev.rest run)
  by_cases mid : a.resAt.get? (c.unit,sp.lo,sp.hi) = some (.fn k)
  · rw [← depth] at head
    exact Sites.Installs.head selected here plain probe site skip allowed sep head before ⟨first,mid⟩
  · apply Sites.Installs.later sep.later rest (before.trans
      ⟨((Log.step _).stepStmtAt _).run head,((Pass.step _).stepStmtAt _).progress head,
        Ordinary.carry head fun _ => (Ordinary.step _).stepStmtAt _ Ordinary.mutedStmt⟩)
    cases leave
    exact ⟨mid,change.2⟩

/-- Classify an inherited fallback at the exact checker inputs that
can supply it. No external declaration index or impl origin is assumed. -/
theorem StmtReached.ordinaryWrite {sp recv args k g model}
    {history : History g model st} (ph : Phases history)
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z)
    (site : Calls.CallSite e sp recv args) (skip : Calls.MaySkip d z w e)
    (allowed : ¬ Calls.Veto e) (found : Sites.Inherited c sp k) :
    Sites.OrdinaryWrite ph c.unit sp k := by
  obtain ⟨i,placed,writer⟩ := here.ordinaryWriter ph selected site found
  cases writer with
  | setup change => exact .setup change
  | model change => exact .model (.model ph) change
  | selected pos change =>
    apply Sites.OrdinaryWrite.visit (List.mem_of_getElem? pos) change
    intro q t hit ready block write
    have prior := placed
    obtain ⟨r,_,_,_,atR,_⟩ := prior
    have eq := atR.position
    rw [pos] at eq
    cases Option.some.inj (hit.symm.trans eq)
    exact .selected ready (here.localWrite selected plain probe site skip allowed placed atR block write)
  | other mem apart change =>
    apply Sites.OrdinaryWrite.visit mem change
    intro q t hit ready block write
    have line := Slots.lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    exact .other ready (apart.apart (history.completed _ mem) line hit) block write

/-- The lookup equation for inherited dispatch. -/
structure LetLookups (rs : RequestRoots st) : Prop where
  /-- A call that may omit its write still needs an origin argument
  if the scanner permits the read and there is no local signature. -/
  valueCall : ∀ {d b p ann e s xs tail n Γ c w z sp recv args k v u},
    StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c →
    ¬ Draw p e → Probe d b ann e w none z → Calls.CallSite e sp recv args →
    (Check.exprAt d e w).run z = .ok (v,u) →
    Sites.Inherited c sp k →
    Sites.InSource st c.unit p ann e s xs tail sp recv args →
    Calls.MaySkip d z w e → ¬ Calls.Veto e → (¬ ∃ ps t, u.callables.get? k = some (.fn ps t)) →
    ∃ ps t, c.st.callables.get? k = some (.fn ps t)

/-- Isolate the selected visit by its reserved resolution slot. The
local proof handles writes in that visit, including its nested checks. -/
theorem Sites.noOrdinary {g model} {history : History g model st} {i q unitId sp k}
    (selected : BodyLimits.roots st = .ok rs) (ph : Phases history)
    (atQ : At history i q) (action : q.sig.action = true) (unit : q.start.cur = unitId)
    (paid : Sites.AtLeast (Sites.resolution sp) (Slots.bodySites q.item) 1)
    (outside : ∀ item ∈ st.units[unitId]!.file.items,
      Sites.Outside (Sites.resolution sp) q.item item)
    (absent : ∀ {mode finish},
      Ordinary.State ⟨⟨unitId,sp,k,true⟩,mode,false⟩ q.start →
      (checkBlock q.sig q.item).run q.start = .ok ((),finish) →
      Ordinary.Address.stored ⟨unitId,sp,k,true⟩ finish) :
    st.resAt.get? (unitId,sp.lo,sp.hi) ≠ some (.fn k) := by
  let r : Ordinary.Address := ⟨unitId,sp,k,true⟩
  have kind := (declarationPreservation selected atQ).kind
  rw [ite_eq_left action] at kind
  have input : Ordinary.Rest r (BodyEntry.recordingStart st) := by
    have src := history.input
    rw [recordingStartOfStable (w := history) (resolvedInputStability history)] at src
    apply Ordinary.start (k := Ordinary.quiet r) src
    intro j _ x mem
    apply Ordinary.itemOK kind
    intro on
    have same : j = unitId := on.2.1
    subst j
    exact outside x mem
  have steps : Sites.Surrounds ph (Ordinary.Rest r) := by
    refine ⟨?_,fun h => (Ordinary.Safe.declarations (Ordinary.quiet r) h ph.setup).1,
      fun h => (Ordinary.Safe.model (Ordinary.quiet r) h ph.model).1,?_⟩
    all_goals intro _ _ h; exact h.plain rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have last : Ordinary.Rest r st := by
    refine Sites.through selected ph atQ paid steps input ?_ ?_
    · intro v _ hit _ done before
      apply Ordinary.transfer before done
      intro q' block entry finish run
      cases Option.some.inj (block.symm.trans hit)
      apply Ordinary.selectedBlock (q := q) entry run
      exact absent entry run
    · intro a v pos atA _ line done other before
      have eq := ((Log.visitLog (history.completed a (List.mem_of_getElem? pos))).block _ atA).1
      rw [← eq,unit] at other
      apply Ordinary.transfer before done
      intro q' hit entry finish run
      apply (Ordinary.Safe.checkedBlock (q := q') _ entry run).1
      apply Ordinary.child.block (d := checkDepth)
      intro live
      exact other.apart done line hit
        ((congrArg Slots.Mode.owner entry.mode).trans live.2.2) (entry.cur.trans live.2.1)
  exact last.stored rfl

/-- An omitted dispatch cannot inherit a function through the ordinary
table. Watch the key from resolution through both drains, including
declarations reached while the caller records under an instance. -/
theorem StmtReached.noInherited {sp recv args k}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true (d+1) b (.let_ p ann e s :: xs) tail n Γ c)
    (plain : ¬ Draw p e) (probe : Probe d b ann e w none z)
    (site : Calls.CallSite e sp recv args) (skip : Calls.MaySkip d z w e)
    (allowed : ¬ Calls.Veto e) : ¬ Sites.Inherited c sp k := by
  intro found
  obtain ⟨_,_,ok⟩ := here.checked
  obtain ⟨history⟩ := checkedHistory ok
  obtain ⟨ph⟩ := phases history
  obtain ⟨i,placed⟩ := here.placed history selected site
  have copy := placed
  obtain ⟨q,pre,loc,start,atQ,action,unit,_,body,_,_,outside,_⟩ := copy
  have absent : st.resAt.get? (c.unit,sp.lo,sp.hi) ≠ some (.fn k) := by
    refine Sites.noOrdinary selected ph atQ action unit (Sites.reservedBody site body) outside ?_
    intro mode finish entry run watch target
    have write := here.localWrite selected plain probe site skip allowed placed atQ run
      ⟨entry.stored watch,target⟩
    exact write.excluded entry.toTables
  have hit := found.2
  rw [here.finalState] at hit
  exact absent hit

/-- Discharge dispatch lookup at every reached let in the selected run. -/
theorem letLookups (selected : BodyLimits.roots st = .ok rs) : LetLookups rs := by
  constructor
  intro d b p ann e s xs tail n Γ c w z sp recv args k v u here plain probe site _ found _ skip allowed _
  exact (here.noInherited selected plain probe site skip allowed found).elim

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
        · have allowed := Calls.notVeto site hitScan found
          have inherited := here.inherited selected plain probe site skip allowed
            (Log.origin selected here found)
          exact laws.valueCall here plain probe site expr inherited
            (here.callSites selected site) skip allowed hit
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
