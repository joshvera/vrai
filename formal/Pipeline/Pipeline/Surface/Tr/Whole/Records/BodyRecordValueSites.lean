import Pipeline.Surface.Tr.Whole.Records.BodyRecordReplay
import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdered

/-! F0019, #440. Locate the constructor table for a value pattern
between the preceding rows in inference order and the final model. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V IPat)
open BodyHistory
open BodyHistory.Index (extent Extent Good Bound)
open Front (CTy)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {st b q a m z : St} {rs : BodyLimits.RequestRoots st}
  {Γ : TyEnv} {c : Cx} {d n k i : Nat} {xs : Arms} {order : List Nat}
  {rows : ArmRows} {t : CTy} {want w : Option CTy}
  {e body : SExpr} {p : Pattern} {s sp : Span} {pat : IPat}

/-- The first inferred row sets the sibling expectation. Each later
row inherits it at the larger allocation and recording extent. -/
private theorem beforeIndex (before : BeforeRow d xs t i q w b want order)
    (valid : Index.State (extent b) b) (arg : Good (extent b) t)
    (expected : Good (extent b) want) :
    Index.State (extent q) q ∧ Good (extent q) t ∧ Good (extent q) w ∧ q.cur = b.cur := by
  induction before with
  | here => exact ⟨valid,arg,expected,rfl⟩
  | @next b target j p body sp a pat m v y u rest source enter pattern child leave later ih =>
    obtain ⟨l₁,start,_⟩ := Index.Safe.enter (Extent.refl _) valid enter
    obtain ⟨l₂,mid,_⟩ := (Index.step d).patternAt _ _ _ (Bound.more l₁ arg)
      Good.none (Extent.refl _) start pattern
    obtain ⟨l₃,finish,val⟩ := (Index.step d).exprAt _ _
      (Bound.more (Extent.trans l₁ l₂) expected) (Extent.refl _) mid child
    obtain ⟨l₄,ok,_⟩ := Index.Safe.leave (Extent.refl _) finish leave
    have le := Extent.trans (Extent.trans l₁ l₂) (Extent.trans l₃ l₄)
    have nextTy : Good (extent u) (target.orElse fun _ => some (Check.siblingTy v.ty)) := by
      cases target with
      | none => exact Good.some (Good.siblingTy (Good.val (Bound.more l₄ val)))
      | some x => exact Bound.more le expected
    have progress := (Pass.Safe.enter.progress (b := true) enter).trans
      ((((Pass.step d).patternAt _ _ _).progress pattern).trans
        ((((Pass.step d).exprAt _ _).progress child).trans (Pass.Safe.leave.progress leave)))
    obtain ⟨state,ty,goal,unit⟩ := ih ok (Bound.more le arg) nextTy
    exact ⟨state,ty,goal,unit.trans progress.cur⟩

private theorem rowTables (runs : ValueRuns d xs t b want order rows z) : Pass.Tables b z := by
  induction runs with
  | done => exact .refl _
  | cons _ enter pattern child leave later ih =>
    exact (Pass.Safe.enter.tables enter).trans ((((Pass.step d).patternAt _ _ _).tables pattern).trans
      ((((Pass.step d).exprAt _ _).tables child).trans ((Pass.Safe.leave.tables leave).trans ih)))

/-- Both traces follow the same indices. Match the actual checked
head at each step before discarding the prefix. -/
private theorem afterPattern (before : BeforeRow d xs t i q w b want order)
    (runs : ValueRuns d xs t b want order rows z)
    (pos : xs[i]? = some (.mk p body sp))
    (entry : Check.enter.run q = .ok ((),a))
    (check : (Check.patternAt d p t none).run a = .ok (pat,m)) : Pass.Tables m z := by
  induction before generalizing rows with
  | here =>
    cases runs with
    | cons hit enter pattern child leave later =>
      rw [pos] at hit
      cases hit
      rw [entry] at enter
      cases enter
      rw [check] at pattern
      cases pattern
      exact ((Pass.step d).exprAt _ _).tables child |>.trans
        ((Pass.Safe.leave.tables leave).trans (rowTables later))
  | next source enter pattern child leave later ih =>
    cases runs with
    | cons index entry' check' expr exit tail =>
      rw [source] at index
      cases index
      rw [enter] at entry'
      cases entry'
      rw [pattern] at check'
      cases check'
      rw [child] at expr
      cases expr
      rw [leave] at exit
      cases exit
      exact ih tail

private theorem statementRoom {step tail ss} {g : Graph} {model : String}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail step d b ss n Γ c) :
    c.unit < st.units.size ∧ 3*n+8 < d := by
  induction path with
  | root entry _ =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,_,atQ,_,_,cur,_⟩ := committedVisit hc selected entry hit
    have unit := Pass.unitAt atQ
    rw [cur] at unit
    have req := entry.requested
    constructor
    · unfold BodyEntry.Requested at req
      split at req
      · rcases req with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
        · exact unit
        · unfold Cx.bindState; split <;> exact unit
      rw [req.2]
      unfold Cx.bindState; split <;> exact unit
    · cases step <;> decide
  | suffix _ _ move ih =>
    have unit := congrArg Cx.unit (BodyStmt.moveCaller move)
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq unit) ih.1,by omega⟩

/-- The recording wrappers spend two extra checker calls. Even a
scrutinee edge that spends one translator call leaves room to resolve
a bare name at every visited arm. -/
theorem ValuePath.room {g : Graph} {model : String}
    (hc : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (path : ValuePath rs Γ c d b e want n) :
    c.unit < st.units.size ∧ 3*n+5 < d := by
  induction path with
  | predicate site =>
    obtain ⟨unit,depth⟩ := statementRoom hc selected site.path
    exact ⟨unit,by omega⟩
  | returned site _ _ =>
    obtain ⟨unit,depth⟩ := statementRoom hc selected site.path
    exact ⟨unit,by omega⟩
  | rhs site _ =>
    obtain ⟨unit,depth⟩ := statementRoom hc selected site.path
    exact ⟨unit,by omega⟩
  | guard site =>
    obtain ⟨unit,depth⟩ := statementRoom hc selected site.path
    exact ⟨unit,by omega⟩
  | scrutinee _ _ ih | field _ _ _ ih | component _ _ ih | firstField _ _ _ _ _ ih
  | element _ _ _ _ ih => exact ⟨ih.1,by omega⟩

/-- Constructor agreement for the original source pattern. The
allocation and final-table bounds refer to the enclosing expression.
Both cuts through the arm loop are derived here. -/
theorem valueArmLookups {raw result : V} {after : St} {τ : Ty}
    (selected : BodyLimits.roots st = .ok rs)
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ)
    (valid : Index.State (extent b) b) (expected : Good (extent b) want)
    (post : Pass.Tables z c.st)
    (pos : xs[i]? = some (.mk p body sp))
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t) :
    ∃ v u start order q a pat m w r y,
      (Check.exprAt d e none).run b = .ok (v,u) ∧ v.ty = t ∧
      InferenceOrder xs want u start order ∧
      BeforeRow d xs t i q w start want order ∧ Check.enter.run q = .ok ((),a) ∧
      (Check.patternAt d p t none).run a = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (r,y) ∧ Front.lay st Front.layDepth r.ty = some τ ∧
      ArmContext c a m t ∧ ArmScan c d a p t n := by
  obtain ⟨v,u,start,order,rows,finish,q,a,pat,m,w,r,y,expr,picked,runs,cover,row,
    prior,enter,pattern,child,lay⟩ := valueArmLayout visit pos
  have same := recorded expr
  subst t
  obtain ⟨g,model,hc⟩ := visit.checked
  obtain ⟨history⟩ := checkedHistory hc
  obtain ⟨home,depth⟩ := visit.path.room hc selected
  have reg := BodyStmt.Guard.registered history selected
  have clear := Pass.noOpaque history
  rw [← visit.finalState] at home reg clear
  obtain ⟨l₁,ok,val⟩ := (Index.step d).exprAt _ none Good.none (Extent.refl _) valid expr
  obtain ⟨l₂,first,cur⟩ := picked.bounds ok
  obtain ⟨atQ,arg,_,unit⟩ := beforeIndex prior first (Bound.more l₂ (Good.val val))
    (Bound.more (Extent.trans l₁ l₂) expected)
  obtain ⟨le,atA,_⟩ := Index.Safe.enter (Extent.refl _) atQ enter
  have base := (((Pass.step d).exprAt _ _).progress (b := true) expr).cur.trans visit.frame.unit
  have caller := (Pass.Safe.enter.progress (b := true) enter).cur.trans
    (unit.trans (cur.trans base))
  have last := (afterPattern prior runs pos enter pattern).trans
    (((Pass.Safe.exhaustive _ _ _).tables cover).trans post)
  have site : ArmContext c a m v.ty := ⟨reg,home,clear,atA,Bound.more le arg,caller,last⟩
  exact ⟨v,u,start,order,q,a,pat,m,w,r,y,expr,rfl,picked,prior,enter,pattern,child,lay,
    site,site.scan pattern (by omega)⟩

private theorem nameFacts (path : ValuePath rs Γ c d b e want n) :
    BodyStmt.Separate c ∧ BodyStmt.Spare c := by
  induction path with
  | predicate site | returned site _ _ | rhs site _ | guard site =>
    exact ⟨site.path.separate,site.path.spare⟩
  | scrutinee _ _ ih | field _ _ _ ih | component _ _ ih | firstField _ _ _ _ _ ih
  | element _ _ _ _ ih => exact ih

private theorem scopeFrame (enter : Check.enter.run q = .ok ((),a))
    (frame : BodyStmt.Frame q Γ c) : BodyStmt.Frame a Γ c := by
  cases enter
  exact ⟨frame.unit,frame.owner,frame.active,frame.recording,
    ⟨frame.scope.receiver,frame.scope.visible⟩⟩

private theorem protectedScrutinee (c : Cx) :
    BodyStmt.Guard.Protected c.deeper (c.temp "ms") := by
  refine ⟨fun x => Cx.temp_ne_name c c.deeper "ms" x,?_⟩
  intro i _ eq
  have first := congrArg (fun v : String => v.toList[1]?) eq
  simp only [Cx.temp,BodyStmt.slot,generated,String.toList_append] at first
  cases first

/-- Keep the checker entry before the fresh arm scope, the actual
pattern result, and the layout for the body checked at that result.
The input frame has the scrutinee temporary, without the pattern lets. -/
theorem valueArmPlan {Φ : FnTyEnv} {raw result : V} {after : St} {τ σ : Ty}
    (selected : BodyLimits.roots st = .ok rs)
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after n Γ c τ)
    (valid : Index.State (extent b) b) (expected : Good (extent b) want)
    (post : Pass.Tables z c.st)
    (pos : xs[i]? = some (.mk p body sp))
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (layout : Front.lay c.st Front.layDepth t = some σ)
    (fuel : k ≤ n) (scan : BodyLimits.pattern c false k t p = .ok ()) :
    ∃ v u start order q a pat m w val y, ∃ r : PRes Φ,
      (Check.exprAt d e none).run b = .ok (v,u) ∧ v.ty = t ∧
      InferenceOrder xs want u start order ∧ BeforeRow d xs t i q w start want order ∧
      Check.enter.run q = .ok ((),a) ∧ (Check.patternAt d p t none).run a = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (val,y) ∧ Front.lay st Front.layDepth val.ty = some τ ∧
      matchPat .testing k c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok r ∧
      BodyStmt.Ready r.lets (Γ.extend (c.temp "ms") σ) ∧
      (∃ test, r.cond (Γ.extend (c.temp "ms") σ) = .ok test) ∧
      (BodyStmt.Frame q (Γ.extend (c.temp "ms") σ) c.deeper →
        BodyStmt.Post st m (BodyStmt.letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx ∧
        BodyStmt.Separate r.cx ∧ BodyStmt.Spare r.cx) := by
  obtain ⟨v,u,start,order,q,a,pat,m,w,val,y,expr,same,picked,prior,enter,pattern,child,ty,_,sites⟩ :=
    valueArmLookups selected visit valid expected post pos recorded
  obtain ⟨r,hit,ok⟩ := BodyStmt.Guard.checked c d pattern (sites.lookups fuel scan) (Φ := Φ) (c := c.deeper)
    rfl rfl layout (protectedScrutinee c) BodyStmt.Guard.variableRead scan
  have bound : Γ.extend (c.temp "ms") σ (c.temp "ms") = some σ := by simp [TyEnv.extend]
  refine ⟨v,u,start,order,q,a,pat,m,w,val,y,r,expr,same,picked,prior,enter,pattern,child,ty,
    hit,ok.ready bound,ok.test bound,?_⟩
  intro frame
  obtain ⟨sep,space⟩ := nameFacts visit.path
  obtain ⟨out,fresh,spare⟩ := ok.post (scopeFrame enter frame) sep space.deeper
  exact ⟨⟨ok.state.trans visit.finalState,out⟩,fresh,spare⟩

/-- The queue spends one unit to expand an alternative. The checker
spends one level to check each of its children. Keep those decreases
together even when the queue also skipped earlier tests. -/
theorem QueueAt.lookups {Φ : FnTyEnv} {σ τ : Ty} {raw result : V} {after : St}
    {cx : Cx} {input : Open Φ σ} {queue : Arms}
    (selected : BodyLimits.roots st = .ok rs)
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after (n+1) Γ c τ)
    (valid : Index.State (extent b) b) (expected : Good (extent b) want)
    (post : Pass.Tables z c.st)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (path : QueueAt cx t input n xs k queue) :
    ∀ {p body pos}, _root_.Surface.Arm.mk p body pos ∈ queue →
      ∃ j a pat m bd, k < j ∧ j ≤ d ∧ top a = [] ∧
        (Check.patternAt j p t bd).run a = .ok (pat,m) ∧ ArmContext c a m t := by
  induction path with
  | start =>
    intro p body pos mem
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,_,_,_,_,a,pat,m,_,_,_,_,_,_,_,enter,check,_,_,ctx,_⟩ :=
      valueArmLookups selected visit valid expected post index recorded
    obtain ⟨_,_,hc⟩ := visit.checked
    have depth := (visit.path.room hc selected).2
    exact ⟨d,a,pat,m,none,by omega,Nat.le_refl _,by cases enter; rfl,check,ctx⟩
  | expand prior ih =>
    intro p body pos mem
    rcases List.mem_append.mp mem with first | tail
    · obtain ⟨q,member,eq⟩ := List.mem_map.mp first
      cases eq
      obtain ⟨j,a,r,u,bd,room,le,fresh,check,site⟩ := ih (.head _)
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨entry,pat,m,bd,empty,run,ctx⟩ := site.expand fresh check member
        exact ⟨j,entry,pat,m,bd,by omega,by omega,empty,run,ctx⟩
    obtain ⟨j,a,r,u,bd,room,rest⟩ := ih (List.mem_cons_of_mem _ tail)
    exact ⟨j,a,r,u,bd,by omega,rest⟩
  | next prior single hit conditional ih =>
    intro p body pos mem
    obtain ⟨j,a,r,u,bd,room,rest⟩ := ih (List.mem_cons_of_mem _ mem)
    exact ⟨j,a,r,u,bd,by omega,rest⟩

/-- The matched test and the bindings come from the head actually
reached, including a later alternative with an export constraint. -/
theorem queuePlan {Φ : FnTyEnv} {raw result : V} {after : St} {τ σ : Ty}
    {rest : Arms}
    (selected : BodyLimits.roots st = .ok rs)
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after (n+1) Γ c τ)
    (valid : Index.State (extent b) b) (expected : Good (extent b) want)
    (post : Pass.Tables z c.st)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (layout : Front.lay c.st Front.layDepth t = some σ)
    (path : QueueAt c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
      n xs (k+1) (.mk p body sp :: rest))
    (scan : BodyLimits.pattern c false k t p = .ok ()) :
    Matched (Γ.extend (c.temp "ms") σ) c.deeper k p t
      (fun _ => varAt (Φ := Φ) (c.temp "ms") σ) := by
  obtain ⟨j,a,pat,m,bd,room,_,_,run,ctx⟩ :=
    path.lookups selected visit valid expected post recorded (.head _)
  have lookups := (ctx.scan run room).lookups (Nat.le_succ k) scan
  obtain ⟨r,hit,ok⟩ := BodyStmt.Guard.checked c j (replayPattern run) lookups
    (Φ := Φ) (c := c.deeper) rfl rfl layout (protectedScrutinee c) BodyStmt.Guard.variableRead scan
  have bound : Γ.extend (c.temp "ms") σ (c.temp "ms") = some σ := by simp [TyEnv.extend]
  exact ⟨r,hit,ok.ready bound,ok.test bound⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
