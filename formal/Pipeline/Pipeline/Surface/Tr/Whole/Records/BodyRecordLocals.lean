import Pipeline.Surface.Tr.Whole.Records.BodyStmtChildren
import Pipeline.Surface.Tr.Whole.Records.BodySlotCommitted
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoots
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScope

/-! F0019, #440. A shorthand missing from the checker must not
accidentally select a translator local with the same spelling. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyStmt (StmtReached StmtPath)
open BodyBindings (visible)

variable {st b z : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {act : Bool} {Γ : TyEnv} {d n : Nat} {tail : SExpr} {ss : List SStmt}

def ReflectsLocals (b : St) (c : Cx) : Prop :=
  ∀ name, visible b name = none → c.locals.lookup name = none

theorem ReflectsLocals.restore (prev : ReflectsLocals b c) (same : z.body = b.body) :
    ReflectsLocals z c := by
  intro name absent
  unfold visible at absent
  rw [same] at absent
  exact prev name absent

theorem ReflectsLocals.sameRead {next : Cx} {os : List BindingOrigin}
    (prev : ReflectsLocals b c) (reads : ∀ name, BodyBindings.SameRead b z c next os name) :
    ReflectsLocals z next := by
  intro name absent
  have h := reads name
  unfold BodyBindings.SameRead at h
  split at h
  · rw [h.2]
    exact prev _ (h.1.symm.trans absent)
  obtain ⟨_,_,_,_,seen,_⟩ := h
  rw [absent] at seen
  contradiction

theorem ReflectsLocals.root {root : BodyLimits.Root} {g : Graph} {model : String}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs act root b c) : ReflectsLocals b c := by
  obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨w,i,q,atQ,_,item,_,same,_,_,entered⟩ := committedVisit hc selected entry hit
  have scopes := atQ.installed.locals
  rw [same,item] at scopes
  have call : c.locals = [] ∨ (sig.params = [rs.state] ∧
      c = (Cx.forCall st root.unit root.key root.fn.name.text).bindState root.fn) := by
    cases act with
    | true =>
      rcases entry.requested with ⟨_,_,rfl⟩ | ⟨_,next,ctx⟩
      · exact .inl rfl
      rw [next] at hit
      cases hit
      exact .inr ⟨rfl,ctx⟩
    | false =>
      obtain ⟨⟨_,test,_,eq⟩,ctx⟩ := entry.requested
      have found := test.property
      unfold BodyLimits.BooleanAt at found
      rw [eq,found] at hit
      cases hit
      exact .inr ⟨rfl,ctx⟩
  cases entered
  intro name absent
  change (([] :: q.start.body.scopes).findSome? fun sc => sc.lookup name) = none at absent
  rw [scopes] at absent
  rcases call with empty | ⟨one,rfl⟩
  · rw [empty]; rfl
  rw [Cx.bindState]
  split
  · rename_i x ty sp recv params
    simp [BodyHistory.parameterScope,BodyHistory.paramEntry,recv,params,one] at absent
    simp [Cx.bindVar,absent]
  rfl

private theorem annotationBody {ann : BodyStmt.Ann} {w}
    (run : (ann.mapM (Check.tyAt d)).run b = .ok (w,z)) : z.body = b.body := by
  cases ann with
  | none => cases run; rfl
  | some te =>
    rw [Option.mapM_some,← bind_pure_comp] at run
    obtain ⟨_,_,ty,ret⟩ := BodyHistory.bindRun run
    cases ret
    exact (((BodyExpr.Lexical.step d).tyAt te).run ty).1

theorem ReflectsLocals.annotation {ann : BodyStmt.Ann} {w}
    (prev : ReflectsLocals b c) (run : (ann.mapM (Check.tyAt d)).run b = .ok (w,z)) :
    ReflectsLocals z c := prev.restore (annotationBody run)

private theorem afterName {x : Ident} {path pat t o}
    (prev : ReflectsLocals b c)
    (run : (Check.letPatternAt d (.mk (.path ⟨[x],path⟩) pat) t o).run b = .ok ((),z))
    (plain : b.structLets = false) : ReflectsLocals z (c.bind x.text) := by
  intro name absent
  rw [BodyBindings.patternVisible plain run] at absent
  cases d with
  | zero => rw [Check.letPatternAt] at run; contradiction
  | succ =>
    by_cases eq : name = x.text
    · simp [BodyBindings.writes,BindingOrigin.name,Check.pathText,eq] at absent
    simp [BodyBindings.writes,BindingOrigin.name,Check.pathText,Ne.symm eq] at absent
    simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
    exact prev _ absent

theorem ReflectsLocals.valueMove {stmt : SStmt} {cost Δ next}
    (prev : ReflectsLocals b c) (plain : b.structLets = false)
    (head : (BodyStmt.binding d stmt).run b = .ok ((),z))
    (move : BodyStmt.Move Γ c n z false stmt cost Δ next) : ReflectsLocals z next := by
  cases move with
  | name | pattern =>
    obtain ⟨_,_,⟨_,_,_,ann,rhs,_,pat⟩⟩ := BodyStmt.rhsRun head
    have start := (prev.annotation ann).restore (BodyExpr.exprPreserves rhs).1
    have mode := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) rhs).structLets.trans
      ((BodyBindings.annotationPass ann).structLets.trans plain)
    first
    | exact afterName start pat mode
    | exact ReflectsLocals.sameRead (c := c.deeper) start (BodyBindings.valueReads mode pat (by assumption))

theorem predicateLocals (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs false d b ss tail n Γ c) : ReflectsLocals b c := by
  obtain ⟨g,model,hc⟩ := site.checked
  have path := site.path
  clear site
  generalize eq : false = step at path
  suffices b.structLets = false ∧ ReflectsLocals b c from this.2
  induction path with
  | root entry _ =>
    refine ⟨?_,ReflectsLocals.root hc selected entry⟩
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,_,_,_,_,_,_,entered⟩ := committedVisit hc selected entry hit
    cases entered
    exact BodyStmt.plainAt atQ
  | suffix _ head move ih =>
    subst step
    obtain ⟨plain,prev⟩ := ih
    exact ⟨(BodyStmt.headEffect head).structLets.trans plain,prev.valueMove plain head move⟩

private theorem elementBody {pre : List (SExpr × Option Check.Ty)} {vs}
    (earlier : (pre.mapM fun x => Check.exprAt d x.1 x.2).run b = .ok (vs,z)) :
    z.body = b.body := by
  have safe : BodyExpr.Lexical.Safe (pre.mapM fun x => Check.exprAt d x.1 x.2) :=
    fun mode ref => BodyExpr.Lexical.listMap fun x _ =>
      (BodyExpr.Lexical.step d).exprAt x.1 x.2 mode ref
  exact (safe.run earlier).1

/-- Recover both scopes at the enclosing statement, including through
a computed override where the target environment itself has changed. -/
theorem ValuePath.localSource {e w} (path : ValuePath rs Γ c d b e w n) :
    ∃ act i a xs ret k Δ next, StmtReached rs act i a xs ret k Δ next ∧
      b.body = a.body ∧ c.locals = next.locals := by
  induction path with
  | predicate site | guard site => exact ⟨_,_,_,_,_,_,_,_,site,rfl,rfl⟩
  | returned site _ probe => exact ⟨_,_,_,_,_,_,_,_,site,(BodyExpr.probePreserves probe).1,rfl⟩
  | rhs site ann => exact ⟨_,_,_,_,_,_,_,_,site,annotationBody ann,rfl⟩
  | spread _ _ last ih =>
    obtain ⟨_,_,_,_,_,_,_,_,site,body,locals⟩ := ih
    cases last with
    | atEnd _ _ start _ rows _ =>
      exact ⟨_,_,_,_,_,_,_,_,site,
        (rows.scope (fieldScopes _ _)).1.trans (start.scope.1.trans body),locals⟩
  | written _ _ field ih | computed _ _ field _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,site,body,locals⟩ := ih
    cases field with
    | atEntry _ _ route _ earlier _ _ _ =>
      exact ⟨_,_,_,_,_,_,_,_,site,
        (earlier.scope (fieldScopes _ _)).1.trans (route.before.2.1.trans body),locals⟩
  | element _ _ _ earlier ih =>
    obtain ⟨_,_,_,_,_,_,_,_,site,body,locals⟩ := ih
    exact ⟨_,_,_,_,_,_,_,_,site,(elementBody earlier).trans body,locals⟩
  | _ => assumption

theorem ValuePath.localAgreement {e w} (path : ValuePath rs Γ c d b e w n)
    (selected : BodyLimits.roots st = .ok rs)
    (actions : ∀ {i a xs ret k Δ next}, StmtReached rs true i a xs ret k Δ next →
      b.body = a.body → c.locals = next.locals → ReflectsLocals a next) :
    ReflectsLocals b c := by
  obtain ⟨act,_,_,_,_,_,_,_,site,body,locals⟩ := path.localSource
  unfold ReflectsLocals
  rw [locals]
  cases act with
  | false => exact (predicateLocals selected site).restore body
  | true => exact (actions site body locals).restore body

open BodyBindings (Write push origin origins planOrigins Introduced)

private theorem absentWrites {ws : List Write} {name : String}
    (absent : visible (ws.foldl push b) name = none) :
    visible b name = none ∧ ∀ o ∈ ws.map Write.origin, o.name ≠ name := by
  induction ws generalizing b with
  | nil => exact ⟨absent,by simp⟩
  | cons w ws ih =>
    obtain ⟨prior,miss⟩ := ih (b := push b w) absent
    rw [BodyBindings.visiblePush] at prior
    split at prior
    · contradiction
    rename_i ne
    exact ⟨prior,List.forall_mem_cons.mpr ⟨Ne.symm ne,miss⟩⟩

private theorem absentPlan {Φ : FnTyEnv} {r : PRes Φ} {bound x p t τ name}
    (matched : matchBinding n c bound x p t τ = .ok r)
    (miss : ∀ o ∈ planOrigins bound p, o.name ≠ name) :
    r.cx.locals.lookup name = c.locals.lookup name := by
  obtain ⟨ws,order,ctx,lets⟩ := BodyBindings.planRun matched
  rw [← order] at miss
  rw [ctx]
  suffices ∀ ls : List (String × Var),
      (ws.foldl (fun acc w => w.localEntry :: acc) ls).lookup name = ls.lookup name from
    this _
  clear ctx order lets
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp miss
    intro ls
    rw [List.foldl_cons,ih rest]
    have key : w.localEntry.1 = (origin w).name := by cases w <;> rfl
    have pair : w.localEntry = ((origin w).name,w.localEntry.2) := by rw [← key]
    rw [pair,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)]

private theorem introducedBody {p e w bound ws}
    (run : Introduced d p e w b bound z ws) : z.body = b.body := by
  cases run with
  | choice _ _ rhs _ _ => exact (BodyExpr.exprPreserves rhs).1
  | value probe rhs _ =>
    exact (BodyExpr.exprPreserves rhs).1.trans (BodyExpr.probePreserves probe).1
  | action probe edge _ | destruct probe edge _ _ _ =>
    exact ((BodyExpr.Lexical.Safe.addStep _).run edge).1.trans (BodyExpr.probePreserves probe).1

private theorem noSource {p : Pattern} {name bound}
    (miss : ∀ o ∈ planOrigins bound p, o.name ≠ name) :
    ∀ o ∈ origins p, o.name ≠ name := by
  unfold planOrigins at miss
  split at miss
  · exact miss
  · exact List.forall_mem_cons.mp miss |>.2
  · exact miss

private theorem simpleLookup {x : Ident} {path pat name}
    (miss : ∀ o ∈ origins (.mk (.path ⟨[x],path⟩) pat), o.name ≠ name) :
    (c.bind x.text).locals.lookup name = c.locals.lookup name := by
  have ne : x.text ≠ name := by simpa [origins,BindingOrigin.name,Check.pathText] using miss
  simp only [Cx.bind,Cx.bindVar,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)]

/-- A choice never installs an action alias, even if a separate call
lookup for the spelling of the choice operator would find an action. -/
theorem choiceLocal {x : Ident} {path pat ann e sp name}
    (draw : BodyStmt.Draw (.mk (.path ⟨[x],path⟩) pat) e)
    (head : (Check.stepStmtAt (d+1)
      (.let_ (.mk (.path ⟨[x],path⟩) pat) ann e sp)).run b = .ok ((),z))
    (absent : visible z name = none) :
    visible b name = none ∧ (c.bind x.text).locals.lookup name = c.locals.lookup name := by
  obtain ⟨_,_,_,_,_,_,_,rfl,one⟩ := draw
  obtain ⟨_,_,_,_,u,t,read,rhs,_,bind⟩ := BodyStmt.choiceRun one head
  cases bind
  change visible (push u ⟨.source x.text,t,.none⟩) name = none at absent
  rw [BodyBindings.visiblePush] at absent
  split at absent
  · contradiction
  rename_i ne
  unfold visible at absent
  rw [(BodyExpr.exprPreserves rhs).1,annotationBody read] at absent
  exact ⟨absent,by simp only [Cx.bind,Cx.bindVar,List.lookup_cons,
    beq_eq_false_iff_ne.mpr (show name ≠ x.text from ne)]⟩

/-- The only possible extra action-let local is the step alias when
the target selected an action but the checker probe returned none. -/
theorem actionLetLocal {p ann e sp cost Δ next name}
    (plain : b.structLets = false)
    (head : (Check.stepStmtAt (d+1) (.let_ p ann e sp)).run b = .ok ((),z))
    (move : BodyStmt.Move Γ c n z true (.let_ p ann e sp) cost Δ next)
    (absent : visible z name = none) :
    visible b name = none ∧ (next.locals.lookup name = c.locals.lookup name ∨
      (name = "(step)" ∧ calledAction c e ≠ none ∧ ∃ w u a,
        (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
        (Check.actionCallAt d e).run u = .ok (none,a))) := by
  obtain ⟨w,u,bound,a,ws,read,introRun,post⟩ := BodyBindings.stepRun plain head
  rw [post] at absent
  obtain ⟨old,miss⟩ := absentWrites absent
  rw [BodyBindings.introducedOrigins introRun] at miss
  have body := (introducedBody introRun).trans (annotationBody read)
  unfold visible at old
  rw [body] at old
  refine ⟨old,?_⟩
  cases move with
  | name | choice => exact .inl (simpleLookup (noSource miss))
  | pattern _ _ _ _ matched _ => exact .inl (absentPlan (c := c.deeper) matched (noSource miss))
  | bound _ called _ _ matched _ _ =>
    cases bound with
    | true => exact .inl (absentPlan (c := c.deeper) matched miss)
    | false =>
      by_cases alias : name = "(step)"
      · cases introRun with
        | choice _ _ _ _ pat =>
          subst p
          exact .inl (absentPlan (c := c.deeper) (bound := true) matched miss)
        | value probe _ _ =>
          exact .inr ⟨alias,by rw [called]; simp,_,_,_,read,probe⟩
      left
      apply absentPlan (c := c.deeper) matched
      unfold planOrigins
      split
      · exact miss
      · exact List.forall_mem_cons.mpr ⟨Ne.symm alias,miss⟩
      · exact miss

/-- A first disagreement is witnessed by a real action head, the
translator's move at that head and the exact statement prefix. -/
def LocalConflict (rs : BodyLimits.RequestRoots st) (name : String) : Prop :=
  ∃ tail d b stmt ss n cost Γ c z Δ next,
    StmtPath rs tail true (d+1) b (stmt :: ss) (n+cost) Γ c ∧
    (Check.stepStmtAt (d+1) stmt).run b = .ok ((),z) ∧
    BodyStmt.Move Γ c n z true stmt cost Δ next ∧
    (visible b name = none → c.locals.lookup name = none) ∧
    visible z name = none ∧ next.locals.lookup name ≠ none ∧
    match stmt with
    | .requireLet .. => True
    | .require .. => False
    | .let_ _ ann e _ => name = "(step)" ∧ calledAction c e ≠ none ∧ ∃ w u a,
        (ann.mapM (Check.tyAt d)).run b = .ok (w,u) ∧
        (Check.actionCallAt d e).run u = .ok (none,a)

private theorem actionAbsence {g model name}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : StmtPath rs tail true d b ss n Γ c) (ok : ¬ LocalConflict rs name) :
    b.structLets = false ∧ (visible b name = none → c.locals.lookup name = none) := by
  induction path with
  | root entry _ =>
    refine ⟨?_,ReflectsLocals.root hc selected entry name⟩
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,_,_,_,_,_,_,entered⟩ := committedVisit hc selected entry hit
    cases entered
    exact BodyStmt.plainAt atQ
  | @suffix d b z stmt rest j cost Γ c Δ next parent head move ih =>
    refine ⟨(BodyStmt.headEffect head).structLets.trans ih.1,?_⟩
    intro absent
    change (Check.stepStmtAt d stmt).run b = .ok ((),z) at head
    cases d with
    | zero => rw [Check.stepStmtAt] at head; contradiction
    | succ d =>
      by_cases hit : next.locals.lookup name = none
      · exact hit
      apply False.elim
      apply ok
      refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent,head,move,ih.2,absent,hit,?_⟩
      cases stmt with
      | requireLet => trivial
      | require =>
        cases move
        obtain ⟨_,run⟩ := BodyStmt.guardRun head
        unfold visible at absent
        rw [(BodyExpr.exprPreserves run).1] at absent
        exact hit (ih.2 absent)
      | let_ =>
        obtain ⟨old,same | alias⟩ := actionLetLocal ih.1 head move absent
        · exact (hit (same.trans (ih.2 old))).elim
        exact alias

theorem ValuePath.localConflict {e w name} (path : ValuePath rs Γ c d b e w n)
    (selected : BodyLimits.roots st = .ok rs)
    (absent : visible b name = none) (hit : c.locals.lookup name ≠ none) :
    LocalConflict rs name := by
  obtain ⟨act,_,_,_,_,_,_,_,site,body,locals⟩ := path.localSource
  unfold visible at absent
  rw [body] at absent
  rw [locals] at hit
  cases act with
  | false => exact (hit (predicateLocals selected site name absent)).elim
  | true =>
    obtain ⟨_,_,hc⟩ := site.checked
    exact Classical.byContradiction fun ok =>
      hit ((actionAbsence hc selected site.path ok).2 absent)

/-- Earlier guards on the path have no stored frame. Their committed
slot and caller still determine the exact uncoerced scrutinee type. -/
theorem guardPrefixRead {g model p e sp v u t}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (path : StmtPath rs tail true (d+1) b (.requireLet p e sp :: ss) n Γ c)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (read : c.checkTy e.sp = .ok t) : t = v.ty := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨_,_,_,_,req,pick,atBlock,occ,ctx⟩ := path.slot w selected (.matching expr)
  have keep := (BodyHistory.committedExpressionSlot w selected scan req pick atBlock occ).2
  have slot : BodyStmt.TypeWrite.Survives c u e.sp := by
    change BodyStmt.TypeWrite.Survives (BodyStmt.caller c) u e.sp
    rw [ctx]
    exact keep
  exact (BodyStmt.TypeWrite.read expr (path.recording hc) slot read).2 rfl

private theorem pathContext (path : StmtPath rs tail act d b ss n Γ c) :
    c.st = st ∧ b.cur = c.unit := by
  induction path with
  | root entry _ =>
    obtain ⟨state,unit,_⟩ := BodySound.requestedContext entry.requested
    obtain ⟨_,_,_,cur,_,_,_,entered,_⟩ := entry.block
    cases entered
    exact ⟨state,cur.trans unit.symm⟩
  | suffix _ head move ih =>
    have same := BodyStmt.moveCaller move
    exact ⟨(congrArg Cx.st same).trans ih.1,
      (BodyStmt.headEffect head).cur.trans (ih.2.trans (congrArg Cx.unit same).symm)⟩

theorem guardPrefixLookups {g model p e sp v u pat}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (path : StmtPath rs tail true (d+1) b (.requireLet p e sp :: ss) n Γ c)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (checked : (Check.patternAt d p v.ty none).run u = .ok (pat,z)) :
    BodyStmt.Guard.Lookups (BodyStmt.scanCx c) d u p v.ty ∧
    BodyLimits.pattern (BodyStmt.scanCx c) false n v.ty p = .ok () := by
  obtain ⟨_,t,read,seen⟩ := (path.scanned selected scan).matchGuard
  change c.tyAtRec c.unit e.sp = some t at read
  have eq := guardPrefixRead hc selected scan path expr (t := t) (by rw [Cx.checkTy,read]; rfl)
  rw [eq] at seen
  refine ⟨?_,seen⟩
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨depth,_,q,_,_,_,atQ,act,body,enter,prev⟩ := path.actionOccurrence w selected rfl
  have same : d = checkDepth-2 := Nat.succ.inj depth
  subst d
  obtain ⟨state,unit⟩ := pathContext path
  have caller : (BodyStmt.scanCx c).unit = q.start.cur := by
    have cur := prev.progress.cur
    cases enter
    exact unit.symm.trans cur
  obtain ⟨home,clear,facts⟩ := BodyHistory.committedConstructorTables
    (a := BodyStmt.scanCx c) w selected atQ act body enter prev expr checked state caller
  apply facts.lookups _ _ (Nat.lt_of_succ_lt_succ path.guardDepth) seen
  · change c.unit < c.st.units.size
    rw [state]; exact home
  · change c.st.opaqueTys = []
    rw [state]; exact clear

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
