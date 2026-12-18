import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrdered

/-! F0019, #440. Discharging the additional export checks in a later
alternative preserves the exact pattern and checker state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (M St IPat)
open BodyHistory (bindRun)

set_option maxHeartbeats 350000
set_option maxRecDepth 4096

private structure Replay {α : Type} (test plain : M α) : Prop where
  run : ∀ {b v z}, test.run b = .ok (v,z) → plain.run b = .ok (v,z)

private theorem Replay.same {α : Type} (f : M α) : Replay f f := ⟨fun h => h⟩

private theorem Replay.bind {α β : Type} {m n : M α} {f g : α → M β}
    (first : Replay m n) (next : ∀ v, Replay (f v) (g v)) :
    Replay (m >>= f) (n >>= g) := by
  constructor
  intro b v z run
  obtain ⟨x,u,test,rest⟩ := bindRun run
  rw [StateT.run_bind,first.run test]
  exact (next x).run rest

private theorem Replay.list {α β : Type} {f g : α → M β} {xs : List α}
    (one : ∀ x, Replay (f x) (g x)) : Replay (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .same _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact .bind (one x) (fun _ => .bind ih (fun _ => .same _))

private theorem Replay.loop {α β : Type} {f g : α → β → M (ForInStep β)} {xs : List α} {init : β}
    (one : ∀ x y, Replay (f x y) (g x y)) :
    Replay (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact .same _
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply Replay.bind (one x init)
    intro step
    cases step with
    | done => exact .same _
    | yield => exact ih

private theorem Replay.err {α : Type} {s msg} {m : M α} : Replay (Check.err s msg) m := by
  constructor
  intro b v z run
  contradiction

private theorem unchecked (d : Nat) (p : Pattern) (t : Check.Ty) (bound : Option Exports) :
    Replay (Check.patternAt d p t bound) (Check.patternAt d p t none) := by
  induction d generalizing p t bound with
  | zero => rw [Check.patternAt.eq_def,Check.patternAt.eq_def]; exact .same _
  | succ d ih =>
    cases bound with
    | none => exact .same _
    | some names =>
      obtain ⟨kind,s⟩ := p
      rw [Check.patternAt.eq_def,Check.patternAt.eq_def]
      cases kind <;> dsimp only
      all_goals
        with_reducible repeat' first
          | exact Replay.same _
          | exact Replay.err
          | exact ih _ _ _
          | apply Replay.list; intro item; cases item
          | apply Replay.loop; intro item acc; cases item
          | refine Replay.bind ?_ (fun x => ?_)
          | split

theorem replayPattern {d : Nat} {p : Pattern} {t : Check.Ty} {bound : Option Exports}
    {b z : St} {pat : IPat}
    (run : (Check.patternAt d p t bound).run b = .ok (pat,z)) :
    (Check.patternAt d p t none).run b = .ok (pat,z) :=
  (unchecked d p t bound).run run

open BodyHistory
open BodyHistory.Index (extent Extent Good Bound)

variable {c : Cx} {d n : Nat} {b m z : St} {t : Check.Ty} {p : Pattern}
  {ps : List Pattern} {s : Span} {pat : IPat} {names : Exports} {results : List IPat}

/-- One source occurrence supplies the constructor reads on a successful
scan and excludes a missing recording on a failed one. -/
structure ArmScan (c : Cx) (d : Nat) (a : St) (p : Pattern) (t : Check.Ty) (budget : Nat) : Prop where
  known : BodyLayout.PatternKnown c p t
  lookups : ∀ {k}, k ≤ budget → BodyLimits.pattern c false k t p = .ok () →
    BodyStmt.Guard.Lookups c d a p t

theorem ArmScan.failure {a : St} {k : Nat} {problem : BodyLimits.Problem}
    (site : ArmScan c d a p t n)
    (bad : BodyLimits.pattern c false k t p = .error problem) :
    ∃ loc tag, BodyLayout.Located c loc problem ∧ problem.kind = .limit tag ∧
      BodyLayout.PatternIssue c false k t p loc (.limit tag) := by
  obtain ⟨loc,atSite,issue⟩ := BodyLayout.patternFailure bad
  rcases issue.kinds with missing | ⟨tag,eq⟩
  · exact False.elim (site.known issue missing)
  exact ⟨loc,tag,atSite,eq,eq ▸ issue⟩

/-- Keep the bounds on both sides of the specific pattern check.
Every expansion uses the state of that alternative, before scope exit. -/
structure ArmContext (c : Cx) (b z : St) (t : Check.Ty) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  home : c.unit < c.st.units.size
  clear : c.st.opaqueTys = []
  valid : Index.State (extent b) b
  arg : Good (extent b) t
  unit : b.cur = c.unit
  after : Pass.Tables z c.st

theorem ArmContext.scan {bound : Option Exports} (site : ArmContext c b z t)
    (run : (Check.patternAt d p t bound).run b = .ok (pat,z)) (room : n < d) :
    ArmScan c d b p t n := by
  have facts := BodyStmt.Guard.orderedFacts site.registry site.valid site.arg
    (replayPattern run) site.unit site.after
  exact ⟨facts.2 ⟨site.home,site.clear⟩,fun le ok =>
    BodyStmt.Guard.Prefixes.lookups site.home site.clear (by omega) ok facts.1⟩

private theorem alternativeTables (runs : AlternativeRuns d t names b ps results z) :
    Pass.Tables b z := by
  induction runs with
  | done => exact .refl _
  | cons enter check _ leave _ ih =>
    exact (Pass.Safe.enter.tables enter).trans
      ((((Pass.step d).patternAt _ _ _).tables check).trans ((Pass.Safe.leave.tables leave).trans ih))

private theorem afterCheck {bound : Option Exports}
    (site : ArmContext c b z t)
    (run : (Check.patternAt d p t bound).run b = .ok (pat,m)) : ArmContext c m z t := by
  obtain ⟨le,ok,_⟩ := (Index.step d).patternAt _ _ _ site.arg Good.none
    (Extent.refl _) site.valid (replayPattern run)
  have unit := (((Pass.step d).patternAt _ _ _).progress (b := true) run).cur
  exact ⟨site.registry,site.home,site.clear,ok,Bound.more le site.arg,unit.trans site.unit,site.after⟩

/-- Each later alternative starts in the fresh scope allocated after the
previous leave. Its output is still before its own leave and export test. -/
theorem AlternativeRuns.site (runs : AlternativeRuns d t names b ps results z)
    (site : ArmContext c b z t) (mem : p ∈ ps) :
    ∃ q a pat u next, Check.enter.run q = .ok ((),a) ∧
      (Check.patternAt d p t (some names)).run a = .ok (pat,u) ∧
      (∀ x ∈ names, (top u).countP (·.1 == x.1) = 1) ∧
      Check.leave.run u = .ok ((),next) ∧ ArmContext c a u t := by
  induction runs with
  | done => simp at mem
  | @cons b a u next z head result rest results enter check once leave later ih =>
    obtain ⟨le,ok,_⟩ := Index.Safe.enter (Extent.refl _) site.valid enter
    have unit := (Pass.Safe.enter.progress (b := true) enter).cur.trans site.unit
    have inside : ArmContext c a z t :=
      ⟨site.registry,site.home,site.clear,ok,Bound.more le site.arg,unit,site.after⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · have last := (Pass.Safe.leave.tables leave).trans ((alternativeTables later).trans site.after)
      exact ⟨b,a,result,u,next,enter,check,once,leave,
        site.registry,site.home,site.clear,ok,Bound.more le site.arg,unit,last⟩
    have done := afterCheck inside check
    obtain ⟨grow,valid,_⟩ := Index.Safe.leave (Extent.refl _) done.valid leave
    have caller := (Pass.Safe.leave.progress (b := true) leave).cur.trans done.unit
    exact ih ⟨site.registry,site.home,site.clear,valid,Bound.more grow done.arg,caller,site.after⟩ tail

/-- The first pattern retains the parent's export constraint. Only
the subsequent alternatives check against the newly exported names. -/
theorem ArmContext.expand {bound : Option Exports}
    (site : ArmContext c b z t) (fresh : top b = [])
    (run : (Check.patternAt (d+1) (.mk (.or ps) s) t bound).run b = .ok (pat,z))
    (mem : p ∈ ps) :
    ∃ a r u bd, top a = [] ∧ (Check.patternAt d p t bd).run a = .ok (r,u) ∧
      ArmContext c a u t := by
  obtain ⟨first,m,rows,_,one,_,later⟩ := checkedAlternatives run
  cases ps with
  | nil => simp at mem
  | cons q rest =>
    rcases List.mem_cons.mp mem with rfl | member
    · exact ⟨b,first,m,bound,fresh,one,site.registry,site.home,site.clear,
        site.valid,site.arg,site.unit,(alternativeTables later).trans site.after⟩
    obtain ⟨_,a,r,u,_,enter,check,_,_,child⟩ :=
      later.site (afterCheck site one) (p := p) member
    exact ⟨a,r,u,_,by cases enter; rfl,check,child⟩

/-- The queue spends one unit to expand an alternative. The checker
spends one level to check each of its children. Keep those decreases
together even when the queue also skipped earlier tests. -/
theorem QueueAt.sites {Φ : TypedTLA.FnTyEnv} {σ : TypedTLA.Ty} {xs queue : Arms}
    {k : Nat} {cx : Cx} {input : Open Φ σ}
    (path : QueueAt cx t input n xs k queue) (depth : n < d)
    (source : ∀ {p body pos}, _root_.Surface.Arm.mk p body pos ∈ xs →
      ∃ a pat m, top a = [] ∧ (Check.patternAt d p t none).run a = .ok (pat,m) ∧
        ArmContext c a m t) :
    ∀ {p body pos}, _root_.Surface.Arm.mk p body pos ∈ queue →
      ∃ j a pat m bd, k < j ∧ j ≤ d ∧ top a = [] ∧
        (Check.patternAt j p t bd).run a = .ok (pat,m) ∧ ArmContext c a m t := by
  induction path with
  | start =>
    intro p body pos mem
    obtain ⟨a,pat,m,fresh,check,ctx⟩ := source mem
    exact ⟨d,a,pat,m,none,depth,Nat.le_refl _,fresh,check,ctx⟩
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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
