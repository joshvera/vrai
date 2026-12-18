import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleLine

/-! F0019, #440. Action dispatch can enter another block, iterate over
a choice, or visit every conditional and match arm before returning. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots BodyLimits.Occurrence

variable {c : Cx} {sp loc : Span} {k : Focus} {d : Nat} {ret : Check.Ty}

namespace LocalChecks

private theorem domain {e : SExpr} (checks : LocalChecks c sp k) (limit : d ≤ checkDepth)
    (good : Good ((site c sp).home k.mode.cur) e) :
    SiteWalk c sp k (Check.valueDomainAt d e none false) := by
  cases d with
  | zero => rw [Check.valueDomainAt.eq_def]; exact atSite (Walks.failure _)
  | succ d => exact Alias.valueDomain (checks.value (by omega) good _)

private theorem binders {bs : List SBinder} (checks : LocalChecks c sp k)
    (limit : d ≤ checkDepth) (good : Good ((site c sp).home k.mode.cur) bs) :
    SiteWalk c sp k (Check.bindersAt d bs false) := by
  cases d with
  | zero => rw [Check.bindersAt.eq_def]; exact atSite (Walks.failure _)
  | succ d =>
    apply Alias.binderSteps
    · intro p e pos mem
      exact checks.domain (by omega) (good _ mem).takeBinder_mk.2.takeDomain_in_
    · intro p t pos mem
      cases d with
      | zero => rw [Check.domainWantAt.eq_def]; exact atSite (Walks.failure _)
      | succ i => exact Alias.typedDomain (checks.ty (by omega) (good _ mem).takeBinder_mk.2.takeDomain_type)

private theorem stepReturn {e : SExpr} (checks : LocalChecks c sp k) (limit : d+2 ≤ checkDepth)
    (good : Good ((site c sp).home k.mode.cur) e) :
    SiteWalk c sp k (do
      if let some call ← Check.actionCallAt d e then
        Check.expectTy call.state ret e.sp
        Check.addStep call.key
        return
      let _ ← Check.exprAt d e (some ret)) := by
  apply SiteWalk.bind (checks.probe limit good)
  rintro (_|call)
  · exact (checks.value (by omega) good _).bind fun _ => SiteWalk.ret _
  · apply SiteWalk.bind (atSite (Walks.expectTy _ _ _))
    intro _
    exact (SiteWalk.addStep _).bind fun _ => SiteWalk.ret _

/-- Opening the expression support into just its kind would lose the
arm patterns. Split the source scan first, then enter each arm scope. -/
theorem stepMatch {x : SExpr} {arms : List _root_.Surface.Arm}
    (checks : LocalChecks c sp k) (limit : d ≤ checkDepth)
    (good : Good ((site c sp).home k.mode.cur) (_root_.Surface.Expr.mk (.match_ x arms) loc))
    (branch : ∀ e, Good ((site c sp).home k.mode.cur) e →
      SiteWalk c sp k (Check.stepBranchAt d e ret)) :
    SiteWalk c sp k (Check.stepAt (d+1) (.mk (.match_ x arms) loc) ret) := by
  obtain ⟨subject,values⟩ := good.ofMk.takeExprKind_match_
  rcases good with bad|sep
  · contradiction
  obtain ⟨n,sites⟩ := sep.childOf
  rw [BodyLimits.Occurrence.visit.eq_def] at sites
  dsimp only at sites
  have rest := (sites.split ByRole.growsAdd
    (ByRole.Grows.seq ByRole.growsVisit (ByRole.growsList fun _ => ByRole.growsVisit))).2
  have rows := (rest.split ByRole.growsVisit (ByRole.growsList fun _ => ByRole.growsVisit)).2
  rw [Check.stepAt.eq_def]
  apply SiteWalk.bind (checks.value limit subject _)
  intro sv
  apply SiteWalk.bind _ (fun _ => atSite (Walks.exhaustive _ _ _))
  apply SiteWalk.loop
  rintro ⟨p,e,pos⟩ mem _
  obtain ⟨i,row⟩ := (rows.each (fun _ => ByRole.growsVisit) _ mem).node.childOf
  rw [BodyLimits.Occurrence.visit.eq_def] at row
  have pat := (row.split ByRole.growsVisit ByRole.growsVisit).1
  apply SiteWalk.bind _ (fun _ => SiteWalk.ret _)
  apply Alias.scope
  apply SiteWalk.bind (checks.pattern limit pat sv.ty)
  intro pv
  exact (branch e (values _ mem).takeArm_mk).bind fun _ => SiteWalk.ret pv

private theorem stepIf {test : SExpr} {yes : _root_.Surface.Block} {other : Option SExpr}
    (checks : LocalChecks c sp k) (limit : d ≤ checkDepth)
    (good : Good ((site c sp).home k.mode.cur) (ExprKind.if_ test yes other))
    (block : ∀ b, Good ((site c sp).home k.mode.cur) b → SiteWalk c sp k (Check.stepBlockAt d b ret))
    (branch : ∀ e, Good ((site c sp).home k.mode.cur) e → SiteWalk c sp k (Check.stepBranchAt d e ret)) :
    SiteWalk c sp k (Check.stepAt (d+1) (.mk (.if_ test yes other) loc) ret) := by
  rintro s ⟨⟩ z run
  let f := (site c sp).home k.mode.cur
  refine BodyStmt.stepIfInduction
    (P := fun u e => Good f e.k → (BodyStmt.NonIf e → Good f e) →
      Carries (policy c sp) (Ready c k) u z) run ?_ ?_ good (fun h => False.elim h)
  · intro u e last check _ src
    exact branch e (src last) check
  · intro u t no b pos v m a check body ih src _
    obtain ⟨test,yes,tail⟩ := src.takeExprKind_if_
    have next := tail no rfl
    exact (checks.value limit test _ check).trans
      ((block b yes body).trans (ih next.ofExpr (fun _ => next)))

private structure Actions (c : Cx) (sp : Span) (k : Focus) (d : Nat) (ret : Check.Ty) : Prop where
  step : ∀ e, Good ((site c sp).home k.mode.cur) e → SiteWalk c sp k (Check.stepAt d e ret)
  block : ∀ b, Good ((site c sp).home k.mode.cur) b → SiteWalk c sp k (Check.stepBlockAt d b ret)
  branch : ∀ e, Good ((site c sp).home k.mode.cur) e → SiteWalk c sp k (Check.stepBranchAt d e ret)

private theorem dispatch {e : SExpr} (checks : LocalChecks c sp k) (limit : d+2 ≤ checkDepth)
    (prev : Actions c sp k d ret) (good : Good ((site c sp).home k.mode.cur) e) :
    SiteWalk c sp k (Check.stepAt (d+1) e ret) := by
  rintro s ⟨⟩ z run
  have full := run
  rw [Check.stepAt.eq_def] at run
  obtain ⟨kind,pos⟩ := e
  have children := good.ofMk
  dsimp only [_root_.Surface.Expr.k] at run
  split at run
  · rename_i x set outcome
    obtain ⟨a,b⟩ := children.takeExprKind_random
    apply SiteWalk.bind (checks.domain (by omega) a) _ run
    intro elem
    apply Alias.scope
    apply SiteWalk.bind (atSite (rolePassive.bindName _ _ _))
    intro _
    cases d with
    | zero => rw [Check.blockAt.eq_def]; exact atSite (Walks.failure _)
    | succ i => exact (checks.valueBlock (by omega) b _).bind fun _ => SiteWalk.ret _
  · rename_i bs body
    obtain ⟨a,b⟩ := children.takeExprKind_any
    apply Alias.scope _ run
    apply SiteWalk.bind (checks.binders (by omega) a)
    intro _
    cases body with
    | block t => exact prev.block t b.takeAnyBody_block
    | arms xs =>
      apply SiteWalk.bind _ (fun _ => SiteWalk.ret _)
      apply SiteWalk.loop
      intro e mem _
      exact (prev.branch e (b.takeAnyBody_arms _ mem)).bind fun _ => SiteWalk.ret _
  · contradiction
  · contradiction
  · exact checks.stepIf (by omega) children prev.block prev.branch full
  · exact checks.stepMatch (by omega) good prev.branch full
  · rename_i body
    exact prev.block body children.takeExprKind_block run
  · exact checks.stepReturn limit good run

private theorem actions (checks : LocalChecks c sp k) (limit : d < checkDepth) (ret) :
    Actions c sp k d ret := by
  induction d with
  | zero =>
    constructor
    · intro _ _; rw [Check.stepAt.eq_def]; exact atSite (Walks.failure _)
    · intro _ _; rw [Check.stepBlockAt.eq_def]; exact atSite (Walks.failure _)
    · intro _ _; rw [Check.stepBranchAt.eq_def]; exact atSite (Walks.failure _)
  | succ d ih =>
    have prev := ih (by omega)
    refine ⟨fun _ good => checks.dispatch limit prev good,
      fun _ good => checks.actionBlock (by omega) good prev.step,?_⟩
    intro e good
    rw [Check.stepBranchAt.eq_def]
    dsimp only
    split
    · rename_i b shape
      have form := good.ofExpr
      rw [shape] at form
      exact prev.block b form.takeExprKind_block
    · exact prev.step e good

theorem actionTail {e : SExpr} (checks : LocalChecks c sp k) (limit : d < checkDepth)
    (good : Good ((site c sp).home k.mode.cur) e) (ret) :
    SiteWalk c sp k (Check.stepAt d e ret) :=
  (checks.actions limit ret).step e good

theorem action {b : _root_.Surface.Block} (checks : LocalChecks c sp k)
    (good : Good ((site c sp).home k.mode.cur) b) (ret) :
    SiteWalk c sp k (Check.stepBlock b ret) :=
  checks.actionBlock (d := checkDepth-1) (by decide) good
    (checks.actions (d := checkDepth-1) (by decide) ret).step

end LocalChecks

variable {g : Graph} {m : String} {w : History g m c.st} {j : Visit} {r : BodyHistory.Block}

theorem ordinaryBlock {z : St} (support : Tables (site c sp) c.st)
    (mem : j ∈ w.visits) (other : Neighbor c.unit c.key sp j)
    (hit : blockAt j = some r) (plain : (localMode j.job r.key).owner = none)
    (run : (checkBlock r.sig r.item).run r.start = .ok ((),z)) :
    Interval c sp r.start z := by
  cases fn : r.sig.action with
  | false => exact ordinaryFunction support mem other hit plain fn run
  | true =>
    have checks : LocalChecks c sp (expressionFocus c r.start) := ⟨support,expressionOff c _⟩
    unfold checkBlock at run
    simp only [fn,↓reduceIte] at run
    exact (checks.action (other.ordinary mem hit plain) r.sig.result run
      ⟨expressionActive c _,backedOfReady ((Sites.Ready.visit mem).block hit)⟩).2

/-- The remaining jobs may reuse the selected syntax with another owner.
Only the callable key, not the source span, is necessarily distinct. -/
def Specialized (c : Cx) (sp : Span) {g m} (w : History g m c.st) : Prop :=
  ∀ j ∈ w.visits, ∀ r, blockAt j = some r → r.key ≠ c.key →
    (localMode j.job r.key).owner ≠ none → ∀ z,
    (checkBlock r.sig r.item).run r.start = .ok ((),z) → Interval c sp r.start z

theorem aroundOrdinary {rs : BodyLimits.RequestRoots c.st} {q : BodyHistory.Block} {v : Visit} {i}
    (ph : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (atQ : At w i q) (pos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (unit : c.unit = home v.job) (key : c.key = q.key)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .pattern)
    (setup : Interval c sp w.source ph.declared)
    (model : Interval c sp ph.defined ph.lowered)
    (support : Tables (site c sp) c.st) (special : Specialized c sp w) :
    Interval c sp (BodyEntry.recordingStart c.st) q.start ∧
      ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧ Interval c sp z c.st := by
  apply aroundBlock ph selected atQ pos hit unit key cost setup model support
  intro j mem other r found z run
  by_cases plain : (localMode j.job r.key).owner = none
  · exact ordinaryBlock support mem other found plain run
  · exact special j mem r found (other r found).1 plain z run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

