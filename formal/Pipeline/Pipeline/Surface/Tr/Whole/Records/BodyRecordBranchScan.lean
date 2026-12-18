import Pipeline.Surface.Tr.Whole.Records.BodyRecordQueueScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordLocalScan

/-! F0019, #440. Both match strategies use the original checked
arm body, including after expansion of a nested alternative. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (ScanCx)
open BodyLimits.Failure (expected immediate)
open Front (lay layDepth)

variable {st b : St} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {d depth k : Nat}
  {e body : SExpr} {xs : Arms} {want : Option Check.Ty} {t : Check.Ty}
  {τ : Ty} {p : Pattern} {pos : Span} {a : ScanCx}

private theorem Visit.armPlan {raw result v : V} {mid after u : St} {fuel}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) pos) want raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (expr : (Check.exprAt d e none).run b = .ok (v,u)) :
    ∃ j m, ∃ sc : ScanCx, sc.toCx = ValueScan.scanCx c ∧
      (BodyLayout.ArmPlan.plan sc e.sp false v.ty (m+1) xs).run j sc false v.ty = .ok () := by
  obtain ⟨depth,n,_,scan⟩ := here.path.scanned selected
    (by simp only [immediate,_root_.Surface.Expr.k]; split <;> first | contradiction | rfl) rfl
  obtain ⟨k,fee,mark,rfl,entry⟩ := scannedEntry scan
  obtain ⟨j,m,rfl,rfl,_⟩ := entry.matchStart scan
  obtain ⟨a,same,_,plan⟩ := entry.matchScan scan (valueScrutineeRead selected here expr)
  exact ⟨j,m,a,same,plan⟩

/-- The selected value visit supplies the replay result even if a
destination consumed a scan step or a flat probe skipped the leaf. -/
theorem Visit.replayLeaf {raw result v : V} {mid after u : St} {fuel}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) pos) want raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    {loc} (leaf : ArmLeaf xs (.mk p body loc)) :
    ∃ j, j < checkDepth ∧ BodyLimits.replayPattern (ValueScan.scanCx c) (j+1) v.ty p = none := by
  obtain ⟨_,_,a,same,plan⟩ := here.armPlan selected expr
  rw [← same]
  exact leaf.replayed plan

/-- An indexed source arm starts after its actual inference prefix.
The body receives the post-state of that very pattern occurrence. -/
theorem Visit.patternAtIndex {raw result : V} {mid after : St} {fuel i loc}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) pos) want raw mid result after fuel Γ c τ)
    (selected : BodyLimits.roots st = .ok rs)
    (index : xs[i]? = some (.mk p body loc)) :
    ∃ v u start order q a pat m w r y,
      (Check.exprAt d e none).run b = .ok (v,u) ∧
      InferenceOrder xs want u start order ∧ BeforeRow d xs v.ty i q w start want order ∧
      Check.enter.run q = .ok ((),a) ∧ PatternPath rs d a p v.ty ∧
      (Check.patternAt d p v.ty none).run a = .ok (pat,m) ∧
      (Check.exprAt d body w).run m = .ok (r,y) ∧ lay st layDepth r.ty = some τ ∧
      BodyLimits.replayPattern (ValueScan.scanCx c) checkDepth v.ty p = none := by
  obtain ⟨v,u,start,order,_,_,q,a,pat,m,w,r,y,expr,picked,_,_,_,prior,enter,run,child,layout⟩ :=
    valueArmLayout here index
  refine ⟨v,u,start,order,q,a,pat,m,w,r,y,expr,picked,prior,enter,
    picked.patternPath here.path index expr prior enter,run,child,layout,?_⟩
  obtain ⟨_,_,sc,same,plan⟩ := here.armPlan selected expr
  have clear := scannedReplay plan
  unfold BodyLimits.replaySite at clear
  rw [← same]
  exact List.findSome?_eq_none_iff.mp clear _ (List.mem_of_getElem? index)

/-- A selected action supplies both the source branch and the replay
comparison at its checked scrutinee type. The arm loop starts in the
state returned by that same expression check. -/
theorem stepReplayLeaf {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {rs : BodyLimits.RequestRoots st} {z : St} {n loc}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) pos) z (n+2) Γ c alg out)
    (leaf : ArmLeaf xs (.mk p body loc)) :
    ∃ v u, (Check.exprAt d e none).run b = .ok (v,u) ∧
      Origin d v.ty rs.state u xs (.mk p body loc) ∧
      ∃ j, j < checkDepth ∧ BodyLimits.replayPattern (ValueScan.scanCx c) (j+1) v.ty p = none := by
  obtain ⟨v,u,expr,runs⟩ := stepMatch selected reached
  obtain ⟨sc,same,_,plan⟩ := stepMatchScan selected reached.site (stepScrutineeRead selected reached expr)
  refine ⟨v,u,expr,leaf.origin runs,?_⟩
  rw [← same]
  exact leaf.replayed plan

/-- The queue uses the checked scrutinee's layout. Each conditional
advance or expansion retains the source pattern result for the body. -/
theorem stepOrderedHead {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {rs : BodyLimits.RequestRoots st} {z u : St} {n} {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) pos) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (retry : ∀ {cs}, c.ctorInfo v.ty = .ok cs → flatNames c v.ty xs = true →
      ∃ pts msg, c.payloadTys v.ty = .ok pts ∧
        FirstRefusal (Γ.extend c.matchVar (Front.sumTy pts)) c alg out n xs pts cs msg) :
    ∃ σ, lay c.st layDepth v.ty = some σ ∧
      ∀ {k p body loc rest},
      QueueAt c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs (k+1) (.mk p body loc :: rest) →
      (∀ ps s, p ≠ Pattern.mk (.or ps) s) →
      Origin d v.ty rs.state u xs (.mk p body loc) ∧
      (∃ j, j < checkDepth ∧ BodyLimits.replayPattern (ValueScan.scanCx c) (j+1) v.ty p = none) ∧
      Matched (Γ.extend c.matchVar σ) c k p v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) ∧
      ∃ a : ScanCx, a.toCx = ValueScan.scanCx c ∧
        BodyLimits.Failure.visit 999 a k (.action body) = .ok () := by
  obtain ⟨a,same,test,plan⟩ := stepOrderedScan selected here expr retry
  obtain ⟨_,σ,layout⟩ := scannedSiteLayout same test (stepScrutineeRead selected here expr)
  refine ⟨σ,layout,?_⟩
  intro k p body loc rest path single
  obtain ⟨_,_,checked,origin,clear⟩ := stepReplayLeaf selected here (path.leaf _ (.head _))
  rw [expr] at checked
  cases checked
  exact ⟨origin,clear,stepQueuePlan selected here expr layout path
    (path.patternPassed same same single plan),a,same,(path.reaches same single).passes plan⟩

/-- A successful flat probe preserves the source leaf and uses the
full action budget even after earlier constructors selected bodies. -/
theorem stepFlatHead {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {rs : BodyLimits.RequestRoots st} {z u : St} {n} {v : V}
    {cs} {ctor : Families.Matching.Constructor} {i binds}
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) pos) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (names : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (path : ProbeAt (ctorProbe c n xs) cs.zipIdx (ctor,i))
    (hit : ctorProbe c n xs (ctor,i) = .ok (binds,body)) :
    (∃ p loc k, k ≤ n ∧ Origin d v.ty rs.state u xs (.mk p body loc) ∧
      (∀ ps s, p ≠ Pattern.mk (.or ps) s) ∧
      patBinds ctor.1 (ctor.2.map c.patternField) k p = some (.ok binds) ∧
      ∃ j, j < checkDepth ∧ BodyLimits.replayPattern (ValueScan.scanCx c) (j+1) v.ty p = none) ∧
    ∃ a : ScanCx, a.toCx = ValueScan.scanCx c ∧
      BodyLimits.Failure.visit 999 a n (.action body) = .ok () := by
  constructor
  · obtain ⟨p,loc,k,le,leaf,single,bind⟩ := selectedLeaf (name := ctor.1)
      (fields := ctor.2.map c.patternField) (fuel := n) (src := xs) hit
    obtain ⟨_,_,checked,origin,pass⟩ := stepReplayLeaf selected here leaf
    rw [expr] at checked
    cases checked
    exact ⟨p,loc,k,le,origin,single,bind,pass⟩
  obtain ⟨a,same,_,plan⟩ := stepMatchScan selected here.site (stepScrutineeRead selected here expr)
  have known : a.toCx.ctorInfo v.ty = .ok cs := by rw [same]; exact names
  have direct : flatNames a.toCx v.ty xs = true := by rw [scanFlatNames same,flat]
  have probe : ctorProbe a n xs = ctorProbe c n xs := by rw [same]; rfl
  refine ⟨a,same,?_⟩
  exact (ProbeAt.stepReaches (sc := a) (by rw [probe]; exact path) known direct
    (scannedReplay plan) (by rw [probe]; exact hit)).passes plan

/-- The induction starts at the original checked pattern. Replay
covers that whole pattern even when dispatch selected a nested leaf. -/
theorem ArmLeaf.stepSource {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
    {rs : BodyLimits.RequestRoots st} {z : St} {n loc}
    (leaf : ArmLeaf xs (.mk p body loc))
    (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) pos) z (n+2) Γ c alg out) :
    ∃ v u orig a pat m y, (Check.exprAt d e none).run b = .ok (v,u) ∧
      ArmLeaf [.mk orig body loc] (.mk p body loc) ∧
      PatternPath rs d a orig v.ty ∧
      (Check.patternAt d orig v.ty none).run a = .ok (pat,m) ∧
      (Check.stepBranchAt d body rs.state).run m = .ok ((),y) ∧
      BodyLimits.replayPattern (ValueScan.scanCx c) checkDepth v.ty orig = none := by
  obtain ⟨v,u,expr,runs⟩ := stepMatch selected here
  obtain ⟨pre,orig,rest,q,a,pat,m,y,split,child,prior,enter,run,branch⟩ :=
    (leaf.origin runs).sourceRun
  subst xs
  refine ⟨v,u,orig,a,pat,m,y,expr,child,.step here.site expr prior enter,run,branch,?_⟩
  obtain ⟨sc,same,_,plan⟩ := stepMatchScan selected here.site (stepScrutineeRead selected here expr)
  have clear := scannedReplay plan
  unfold BodyLimits.replaySite at clear
  rw [← same]
  exact List.findSome?_eq_none_iff.mp clear (.mk orig body loc)
    (List.mem_append_right pre (.head _))

/-- The checker prefix selects the occurrence, even if two components
have identical syntax. Replay uses one level for the tuple. -/
theorem PatternPath.tupleReplay {rs : BodyLimits.RequestRoots st} {ps ts s pat z}
    {pre rest : List (Pattern × Check.Ty)}
    (parent : PatternPath rs (d+1) b (.mk (.tuple ps) s) (.tuple ts))
    (checked : (Check.patternAt (d+1) (.mk (.tuple ps) s) (.tuple ts) none).run b = .ok (pat,z))
    (pass : BodyLimits.replayPattern c (k+1) (.tuple ts) (.mk (.tuple ps) s) = none)
    (position : ps.zip ts = pre ++ (p,t) :: rest) :
    ∃ prior a q m tail,
      (pre.mapM fun x => Check.patternAt d x.1 x.2 none).run b = .ok (prior,a) ∧
      PatternPath rs d a p t ∧
      (Check.patternAt d p t none).run a = .ok (q,m) ∧
      (rest.mapM fun x => Check.patternAt d x.1 x.2 none).run m = .ok (tail,z) ∧
      BodyLimits.replayPattern c k t p = none := by
  rw [Check.patternAt.eq_def] at checked
  simp only [Check.tupleTys?] at checked
  split at checked
  · contradiction
  obtain ⟨subs,_,checks,last⟩ := BodyHistory.bindRun checked
  cases last
  rw [position,List.mapM_append] at checks
  obtain ⟨_,_,before,more⟩ := BodyHistory.bindRun checks
  obtain ⟨_,_,after,done⟩ := BodyHistory.bindRun more
  cases done
  rw [List.mapM_cons] at after
  obtain ⟨_,_,child,later⟩ := BodyHistory.bindRun after
  obtain ⟨_,_,tail,finish⟩ := BodyHistory.bindRun later
  cases finish
  refine ⟨_,_,_,_,_,before,.tuple parent position before,child,tail,?_⟩
  exact replayField (bind := false) .tuple pass (by rw [position]; simp)

open BodyStmt.Guard (bare probeThen) in
/-- Recover the attempted observation at the actual checker state.
Insertion keeps any earlier recording at the same key. -/
theorem checkedPathObservation {p : _root_.Surface.Path} {bound pat z}
    (checked : (Check.patternAt (d+1) (.mk (.path p) pos) t bound).run b = .ok (pat,z)) :
    (∃ m, (bare d p t).run b = .ok (none,m) ∧ pat = .bind ∧
      z.patternRoles = m.observePattern pos t .binding) ∨
    ∃ i m cs w, (bare d p t).run b = .ok (some (t,i),m) ∧
      (Check.variantCtors t).run m = .ok (cs,w) ∧ pat = .ctor i [] ∧
      z.patternRoles = w.observePattern pos t (.ctor t i) := by
  have run := replayPattern checked
  rw [Check.patternAt.eq_def] at run
  obtain ⟨_,_,read,flow⟩ := BodyHistory.bindRun run
  dsimp only at flow
  rw [probeThen] at flow
  obtain ⟨opt,m,probe,rest⟩ := BodyHistory.bindRun flow
  have resolve : (bare d p t).run b = .ok (opt,m) := by
    rw [bare,StateT.run_bind,read]
    exact probe
  cases opt with
  | none =>
    obtain ⟨_,_,get,rest⟩ := BodyHistory.bindRun rest
    cases get
    split at rest
    · obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun rest; contradiction
    cases rest
    exact .inl ⟨m,resolve,rfl,rfl⟩
  | some pair =>
    obtain ⟨vt,i⟩ := pair
    obtain ⟨cs,w,table,after⟩ := BodyHistory.bindRun rest
    split at after
    · obtain ⟨_,_,_,bad⟩ := BodyHistory.bindRun after; contradiction
    rename_i good
    have eq : vt = t := Classical.byContradiction fun diff =>
      good (Bool.or_eq_true_iff.mpr (.inr (bne_iff_ne.mpr diff)))
    subst vt
    split at after
    · cases after
      exact .inr ⟨i,m,cs,w,resolve,table,rfl,rfl⟩
    contradiction

/-- The original pattern produced the checker state for this child.
Expansion retains the exact source index and checked expectation. -/
structure ArmSource (st : St) (d : Nat) (b : St) (e : SExpr) (xs : Arms)
    (want : Option Check.Ty) (t : Check.Ty) (τ : Ty) (p : Pattern) (body : SExpr) (pos : Span) where
  i : Nat
  original : Pattern
  index : xs[i]? = some (.mk original body pos)
  leaf : ArmLeaf [.mk original body pos] (.mk p body pos)
  before : St
  target : Option Check.Ty
  prior : ∃ scr u start order, (Check.exprAt d e none).run b = .ok (scr,u) ∧ scr.ty = t ∧
    InferenceOrder xs want u start order ∧ BeforeRow d xs t i before target start want order
  entry : St
  enter : Check.enter.run before = .ok ((),entry)
  pat : Check.IPat
  input : St
  pattern : (Check.patternAt d original t none).run entry = .ok (pat,input)
  result : V
  after : St
  child : (Check.exprAt d body target).run input = .ok (result,after)
  layout : lay st layDepth result.ty = some τ

theorem ValueBranch.sourceRun
    (branch : ValueBranch st d b e xs want t τ (.mk p body pos)) :
    Nonempty (ArmSource st d b e xs want t τ p body pos) := by
  generalize eq : _root_.Surface.Arm.mk p body pos = arm at branch
  induction branch generalizing p with
  | source index expr ty picked _ _ prior enter pattern child layout =>
    cases eq
    exact ⟨⟨_,_,index,.source (by simp),_,_,⟨_,_,_,_,expr,ty,picked,prior⟩,
      _,enter,_,_,pattern,_,_,child,layout⟩⟩
  | expand _ mem ih =>
    cases eq
    obtain ⟨src⟩ := ih rfl
    exact ⟨{src with leaf := .expand src.leaf mem}⟩

/-- The original source pattern supplies the entire checker input
to the value body. Its visit and replay survive alternative expansion. -/
theorem ArmLeaf.valueSource {rs : BodyLimits.RequestRoots st} {raw result : V}
    {mid after : St} {fuel loc}
    (leaf : ArmLeaf xs (.mk p body loc))
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs (d+1) b (.mk (.match_ e xs) pos) want raw mid result after fuel Γ c τ) :
    ∃ v u, (Check.exprAt d e none).run b = .ok (v,u) ∧
      ∃ src : ArmSource st d b e xs want v.ty τ p body loc,
        PatternPath rs d src.entry src.original v.ty ∧
        ∃ j, j < checkDepth ∧
          BodyLimits.replayPattern (ValueScan.scanCx c) (j+1) v.ty src.original = none := by
  obtain ⟨v,u,_,_,_,_,expr,_⟩ := valueMatch here
  have recorded : ∀ {w y}, (Check.exprAt d e none).run b = .ok (w,y) → w.ty = v.ty := by
    intro w y check
    rw [expr] at check
    cases check
    rfl
  obtain ⟨src⟩ := (leaf.valueBranch here recorded).sourceRun
  refine ⟨v,u,expr,src,?_,here.replayLeaf selected expr (.source (List.mem_of_getElem? src.index))⟩
  obtain ⟨_,_,_,_,check,_,picked,prior⟩ := src.prior
  rw [expr] at check
  cases check
  exact picked.patternPath here.path src.index expr prior src.enter

/-- Plain Boolean arms are covered by the shared rule below. The
other arms still need their translation in the actual branch context. -/
def PendingArm (Φ : FnTyEnv) (τ : Ty) (Γ : TyEnv) (c : Cx) (k : Nat) (body : SExpr) : Prop :=
  (∀ x s, body = .mk (.bool x) s → c.wantAtRec c.unit s ≠ none) →
    ArmAt Φ τ Γ c k body

theorem ValueBranch.atExpected
    (branch : ValueBranch st d b e xs want t τ (.mk p body pos))
    (passed : expected depth a k body = .ok ())
    (other : PendingArm Φ τ Γ c k body) :
    ∃ y, trAt k Φ Γ c τ body = .ok y := by
  by_cases plain : ∃ x s, body = .mk (.bool x) s ∧ c.wantAtRec c.unit s = none
  case neg => exact other fun x s eq unconverted => plain ⟨x,s,eq,unconverted⟩
  obtain ⟨x,s,rfl,unconverted⟩ := plain
  have regular : immediate a (.mk (.bool x) s) = false := by
    simp only [immediate,_root_.Surface.Expr.k]
    split <;> first | contradiction | rfl
  obtain ⟨_,i,_,rfl,_⟩ := expectedValueStart passed regular
  obtain ⟨source⟩ := branch.sourceRun
  obtain ⟨j,r,m,_,trace⟩ := BodyExpr.traceExpr source.child
  have layout := trace.intrinsicLayout.trans source.layout
  have check := trace.body
  cases j with
  | zero => rw [Check.exprBodyAt] at check; contradiction
  | succ j =>
    obtain ⟨_,ty,term⟩ := BodyExpr.checkedBool (Φ := Φ) (Γ := Γ) (k := i) check unconverted
    rw [ty] at layout
    cases layout
    exact ⟨_,BodyExpr.boolAt term⟩

variable {n : Nat}

theorem closePayloadArms
    (other : ValuePayloadChildren Φ Γ c st b d e xs want τ depth n (PendingArm Φ τ)) :
    ValuePayloadChildren Φ Γ c st b d e xs want τ depth n := by
  intro room v u expr sc same cs pts names types flat env ctor p rest binds body pat pos fuel ts
    path hit passed branch checked single bound chosen mapped target layouts
  exact branch.atExpected passed (other room expr same names types flat env ctor p rest binds body
    pat pos fuel ts path hit passed branch checked single bound chosen mapped target layouts)

theorem closeOrderedArms
    (other : OrderedValueChildren Φ Γ c st b d e xs want τ depth n (PendingArm Φ τ)) :
    OrderedValueChildren Φ Γ c st b d e xs want τ depth n := by
  intro v u σ expr layout sc same k p body pos rest r path le single passed branch scan hit ready
  exact branch.atExpected passed (other expr layout same path le single passed branch scan hit ready)

private theorem fieldCaller (binds : List (Nat × String)) (c : Cx) :
    BodyStmt.caller (binds.foldl (fun scope b => scope.bind b.2) c) = BodyStmt.caller c := by
  induction binds generalizing c with
  | nil => rfl
  | cons head rest ih => rw [List.foldl_cons,ih]; rfl

/-- No arm translations are inputs when all the source bodies are
unconverted Boolean literals. This covers both dispatch strategies. -/
theorem booleanArms
    (all : ∀ {i : Nat} {p body pos}, xs[i]? = some (.mk p body pos) →
      ∃ x s, body = .mk (.bool x) s ∧ c.wantAtRec c.unit s = none) :
    ValuePayloadChildren Φ Γ c st b d e xs want τ depth n ∧
    OrderedValueChildren Φ Γ c st b d e xs want τ depth n := by
  have solve : ∀ {p body pos t Δ cx k}, ValueBranch st d b e xs want t τ (.mk p body pos) →
      BodyStmt.caller cx = BodyStmt.caller c → PendingArm Φ τ Δ cx k body := by
    intro p body pos t Δ cx k branch same pending
    obtain ⟨source⟩ := branch.sourceRun
    obtain ⟨x,s,eq,plain⟩ := all source.index
    apply False.elim
    apply pending x s eq
    change (BodyStmt.caller cx).wantAtRec (BodyStmt.caller cx).unit _ = none
    rw [same]
    exact plain
  constructor
  · apply closePayloadArms
    intro room v u expr sc same cs pts names types flat env ctor p rest binds body pat pos fuel ts
      path hit passed branch checked single bound chosen mapped target layouts
    exact solve branch (fieldCaller binds c)
  · apply closeOrderedArms
    intro v u σ expr layout sc same k p body pos rest r path le single passed branch scan hit ready
    exact solve branch ((BodyStmt.patternCaller Φ k).1 c.deeper _ _ _ _ _ hit)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
