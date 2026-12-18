import Pipeline.Surface.Tr.Whole.Records.BodyActionSlot

/-! F0019, #440. Open nested action scopes at their actual checker
depth. Each selected statement and the tail inherit the caller's
recording owner and the state after the preceding statements. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx roots)
open BodyStmt (Suffixes)
open StatementSlot
local notation "walk" => BodyLimits.Occurrence.visit

variable {c : ScanCx} {rs : BodyLimits.RequestRoots c.st} {xs : List Stmt}
  {b a z : St} {d : Nat} {e : Expr} {r : Check.Ty} {sp : Span}
  {block : _root_.Surface.Block} {stmt : Stmt}

def ActionBlock (c : ScanCx) (block : _root_.Surface.Block) : Prop :=
  ∃ d b r z, (Check.stepBlockAt d block r).run b = .ok ((),z) ∧
    ProbeScope c b ∧ Index.Good (Index.extent b) r ∧ Conditions.Region c b z (.block block)

theorem ActionSlot.nested (ok : ActionSlot c (.mk (.block block) sp)) : ActionBlock c block := by
  obtain ⟨d,b,r,z,run,scope,good,reg⟩ := ok
  rw [Check.stepAt.eq_def] at run
  dsimp only [Expr.k] at run
  exact ⟨_,_,_,_,run,scope,good,(Conditions.blockWindow reg.valid).region
    ⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,
      fun site => reg.keep ⟨site.later,site.cost,site.protect⟩ (by simp)⟩⟩

private theorem positive {v} (trace : Suffixes d r e z true v b xs) : 0 < d := by
  obtain ⟨_,_,last⟩ := TailSlot.prefixOf trace
  cases last with
  | action run =>
    cases d with
    | zero => rw [Check.stepAt] at run; contradiction
    | succ => exact Nat.zero_lt_succ _

theorem ActionBlock.interval (ok : ActionBlock c (.mk xs e sp)) :
    ∃ d b r z, Suffixes (d+1) r e z true none b xs ∧ ProbeScope c b ∧
      Index.Good (Index.extent b) r ∧ Conditions.Region c b z (.block (.mk xs e sp)) := by
  obtain ⟨d,b,r,z,run,scope,good,reg⟩ := ok
  cases d with
  | zero => rw [Check.stepBlockAt] at run; contradiction
  | succ d =>
    rw [BodyStmt.stepBlockRun] at run
    obtain ⟨a,u,enter,steps,leave⟩ := scopeRun run
    have start := scope.move (Pass.Safe.enter.run enter) (by cases enter; rfl)
    have trace := BodyStmt.actionSuffixes start.plain steps
    obtain ⟨_,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive trace))
    obtain ⟨win,ret⟩ := Conditions.pastScope reg.valid enter leave (Index.Good.some good) (.mk xs e sp)
    exact ⟨_,_,_,_,trace,start,Index.Good.unsome ret,win.region reg⟩

private theorem saved {x : Expr} {u : St} (reg : Conditions.Region c b z (.block (.mk xs e sp)))
    (later : Pass.During u z) (cost : ∀ n, Cost x.sp (suffixSites n xs e) 1)
    (protect : ∀ {mode n}, let k := focus mode x.sp
      State k b → b.record = true → Room x.sp (suffixSites n xs e) 1 →
      State (save k u) z ∧ Recorded k x u) : Saved c u x.sp := by
  refine reg.keep (y := x) ⟨later,?_,?_⟩
  · intro n
    cases n with
    | zero => intro _ _ h; contradiction
    | succ n =>
      simp only [Conditions.Part.node,blockSites]
      exact cost n
  intro mode n k h active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    simp only [Conditions.Part.node,blockSites] at room
    exact protect (n := n) h active room

theorem ActionBlock.statement {before after}
    (ok : ActionBlock c (.mk (before ++ stmt :: after) e sp)) :
    Checked c true stmt := by
  obtain ⟨d,b,r,z,trace,scope,good,reg⟩ := ok.interval
  obtain ⟨a,t,pre,head,actual,more⟩ := StatementSlot.splitAt trace
  obtain ⟨valid,_,home⟩ := pre.indices reg.valid good
  have prior := probesAt (rest := stmt :: after) pre .here
  have later := StatementSlot.during more
  refine ⟨reg.registry,reg.ready,d,a,t,head,actual,valid,home.trans reg.home,later.trans reg.tables,
    fun _ => scope.move prior.progress.toEffect (beforeOwner prior),?_⟩
  intro x u site afterSite
  exact saved (x := x) reg (afterSite.trans later) (fun _ => site.costSuffix)
    fun h active room => site.keep pre h active room trace

theorem ActionBlock.returned (ok : ActionBlock c (.mk xs e sp)) : ActionSlot c e := by
  obtain ⟨d,b,r,z,trace,scope,good,reg⟩ := ok.interval
  obtain ⟨a,pre,last⟩ := TailSlot.prefixOf trace
  obtain ⟨valid,ret,home⟩ := pre.indices reg.valid good
  have prior : Before (d+1) b xs a [] := by
    apply probesAt pre
    rw [List.append_nil]
    exact .here
  cases last with
  | action run =>
    refine ⟨_,_,_,_,run,scope.move prior.progress.toEffect (beforeOwner prior),ret,
      reg.registry,reg.ready,valid,home.trans reg.home,reg.tables,?_⟩
    intro x u site _
    have inside : TailSlot.Inside (d+1) r true a e x u := by
      refine ⟨site.cost,?_⟩
      intro mode n t out k h active room other
      cases other with
      | action one =>
        rw [run] at one
        cases one
        exact site.protect h active room
    exact saved (x := x) reg site.later (fun _ => inside.costSuffix)
      fun h active room => pre.keep inside h active room trace

theorem StatementSlot.Checked.noIssue {n req pos} (checked : Checked c true stmt)
    (selected : roots c.st = .ok rs) (plan : Requirements.StatementPlan c n true stmt req) :
    ¬ req.issue pos .missingRecord := by
  intro issue
  cases plan with
  | guard => exact False.elim issue
  | rejected => exact nomatch issue.2
  | tested =>
    obtain ⟨_,ty,hit,known⟩ := checked.matchingFacts
    rcases issue with why | ⟨_,_,why⟩
    · exact False.elim why
    unfold Requirements.observed at why
    rw [hit] at why
    exact known why rfl
  | let_ ready _ how =>
    obtain ⟨depth,_,_,_,actual,_⟩ := checked.head
    have known := stepKnown (d := depth) actual
    cases how with
    | draw => exact False.elim issue
    | maps => exact nomatch issue.2.choose_spec.1
    | action =>
      rcases issue with why | ⟨_,_,why⟩
      · exact known why
      exact False.elim why
    | plain ordinary =>
      obtain ⟨_,miss,_⟩ := Requirements.unpackMissing known issue
      have input := checked.stepLet selected ready (ordinary rfl)
      obtain ⟨_,hit⟩ := input.rootSlot.checkedValue.recorded
      rw [miss] at hit
      contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
