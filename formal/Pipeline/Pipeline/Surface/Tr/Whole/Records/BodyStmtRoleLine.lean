import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleFunction

/-! F0019, #440. Neighboring action lines visit the guard pattern or
the draw argument, or probe an action before checking a value RHS. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots BodyLimits.Occurrence

variable {c : Cx} {sp : Span} {k : Focus} {n d : Nat}

theorem SiteWalk.addStep (key) : SiteWalk c sp k (Check.addStep key) := by
  unfold Check.addStep
  apply SiteWalk.bind (Alias.addRef _)
  intro _
  apply SiteWalk.read
  intro _ _
  split
  · intro _ _ _ run active
    refine ⟨?_,unchanged run (by cases run; rfl)⟩
    cases run
    exact active.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact SiteWalk.ret _

namespace LocalChecks

theorem pattern {p : _root_.Surface.Pattern} (checks : LocalChecks c sp k)
    (depth : d ≤ checkDepth) (apart : child ((site c sp).home k.mode.cur) (visit n (.pat p))) (t) :
    SiteWalk c sp k (Check.patternAt d p t none) := by
  have bounds := Alias.supportedBounds (k := k) (d := d) checks.tables (by omega)
  have targets := bounds.targets checks.tables (by omega)
  intro b x z run input
  exact unitPattern ((targets.intervals checks.tables depth).resolve checks.tables depth)
    (fun same => apart ⟨same,rfl⟩) run input

theorem probe {e : SExpr} (checks : LocalChecks c sp k)
    (limit : d+2 ≤ checkDepth) (good : Good ((site c sp).home k.mode.cur) e) :
    SiteWalk c sp k (Check.actionCallAt d e) := by
  have work := Alias.supportedBounds (k := k) (d := d+2) checks.tables (by omega)
  apply Alias.probeSteps work checks.tables limit
  have actual : ∀ {xs : List _root_.Surface.Arg}, Good ((site c sp).home k.mode.cur) xs →
      Alias.Arguments (fun x hint => SiteWalk c sp k (Check.exprAt (d-2) x hint)) xs := by
    intro xs values label x mem t
    exact checks.value (by omega) (values _ mem).takeArg_mk _
  have form := good.ofExpr
  unfold Alias.ProbeInputs
  split
  · rename_i a m xs shape
    rw [shape] at form
    obtain ⟨base,_,values⟩ := form.takeExprKind_method
    exact ⟨checks.value (by omega) base _,actual values⟩
  · rename_i p pos xs shape
    rw [shape] at form
    exact actual form.takeExprKind_call.2
  · rename_i p ts member pos xs shape
    rw [shape] at form
    obtain ⟨fn,values⟩ := form.takeExprKind_call
    refine ⟨fun _ => work.instantiate checks.tables limit (by omega) ?_
      fn.ofMk.takeExprKind_genericPath.2,actual values⟩
    intro t _
    exact .source fun live => (checks.off live).elim
  · trivial

private theorem afterProbe {p : _root_.Surface.Pattern} {v : SExpr} {w : Option Check.Ty}
    (call : SiteWalk c sp k (Check.actionCallAt d v))
    (rhs : SiteWalk c sp k (Check.exprAt d v w)) :
    SiteWalk c sp k (do
      if let some call ← Check.actionCallAt d v then
        Check.addStep call.key
        if let .mk (.path name) _ := p then
          Check.bind (Check.pathText name) call.state ((← get).plainReturns.getD call.key .none)
          return
        if (Check.tupleTys? call.state).isNone then Check.err p.sp "a step binds a name"
        Check.bind "(step)" call.state
        Check.letPatternAt d p call.state ((← get).plainReturns.getD call.key .none)
        return
      let vv ← Check.exprAt d v w
      Check.letPatternAt d p vv.ty vv.plain) := by
  apply SiteWalk.bind call
  rintro (_|result)
  · exact rhs.bind fun _ => Alias.letNames _ _ _ _
  · apply SiteWalk.bind (SiteWalk.addStep _)
    intro _
    split
    · apply SiteWalk.bind (SiteWalk.read (fun _ _ => SiteWalk.ret _))
      intro _
      exact (atSite (rolePassive.bindName _ _ _)).bind fun _ => SiteWalk.ret _
    · split
      · exact atSite (Walks.failure _)
      · apply SiteWalk.bind (atSite (rolePassive.bindName _ _ _))
        intro _
        apply SiteWalk.bind (SiteWalk.read (fun _ _ => SiteWalk.ret _))
        intro _
        exact (Alias.letNames _ _ _ _).bind fun _ => SiteWalk.ret _

theorem actionLine {s : SStmt} (checks : LocalChecks c sp k) (limit : d+2 ≤ checkDepth)
    (apart : child ((site c sp).home k.mode.cur) (statements n s)) :
    SiteWalk c sp k (Check.stepStmtAt (d+1) s) := by
  have good := apart.stmt
  rw [Check.stepStmtAt.eq_def]
  cases s with
  | require e _ =>
    exact (checks.value (by omega) good.takeStmt_require _).bind fun _ => SiteWalk.ret _
  | requireLet p e _ =>
    rw [statements] at apart
    apply SiteWalk.bind (checks.value (by omega) good.takeStmt_requireLet _)
    intro sv
    apply SiteWalk.bind (checks.pattern (by omega)
      (apart.split ByRole.growsVisit ByRole.growsVisit).1 sv.ty)
    intro pv
    have missing : SiteWalk c sp k (Check.missing sv.ty [pv]) := by
      intro _ _ _ run
      obtain rfl := BodyStmt.missingState run
      exact .refl _
    apply SiteWalk.bind missing
    intro _
    split
    · exact atSite (Walks.failure _)
    · exact SiteWalk.ret _
  | let_ p ann e loc =>
    obtain ⟨a,v⟩ := good.takeStmt_let_
    apply SiteWalk.bind
    · cases ann with
      | none => exact SiteWalk.ret _
      | some t => exact (checks.ty (by omega) (a t rfl)).bind fun _ => SiteWalk.ret _
    intro w
    have rest := afterProbe (p := p) (checks.probe limit v) (checks.value (by omega) v w)
    dsimp only
    split
    · rename_i path fn args shape
      split
      · have call := v.ofExpr
        rw [shape] at call
        have values := call.takeExprKind_call.2
        apply SiteWalk.bind Alias.positional
        intro _
        split
        · rename_i label setE
          have input := (values _ (.head _)).takeArg_mk
          apply SiteWalk.bind (checks.value (by omega) input (w.map Check.Ty.set))
          intro sv
          split
          · split
            · exact (atSite (rolePassive.bindName _ _ _)).bind fun _ => SiteWalk.ret _
            · exact atSite (Walks.failure _)
          · intro _ _ _ run
            obtain ⟨_,_,_,bad⟩ := bindRun run
            contradiction
        · exact atSite (Walks.failure _)
      · exact rest
    · exact rest

/-- Keep the statement scan until the guard pattern has been accounted
for. Expression support alone forgets that part of a require-let. -/
theorem actionBlock {body : _root_.Surface.Block} {ret : Check.Ty}
    (checks : LocalChecks c sp k) (limit : d+1 ≤ checkDepth)
    (good : Good ((site c sp).home k.mode.cur) body)
    (step : ∀ e, Good ((site c sp).home k.mode.cur) e →
      SiteWalk c sp k (Check.stepAt d e ret)) :
    SiteWalk c sp k (Check.stepBlockAt (d+1) body ret) := by
  obtain ⟨ss,tail,loc⟩ := body
  have last := good.unwrapBlock.2
  obtain ⟨i,lines⟩ : ∃ i, ∀ s ∈ ss, child ((site c sp).home k.mode.cur) (statements i s) := by
    rcases good with apart|eq
    · obtain ⟨i,sites⟩ := apart.childOf
      rw [blockSites] at sites
      have lines := (sites.split (ByRole.growsList fun _ => ByRole.growsStmt) ByRole.growsVisit).1
      exact ⟨i,lines.each (fun _ => ByRole.growsStmt)⟩
    · cases eq
      exact ⟨0,by intro s h; contradiction⟩
  rw [BodyStmt.stepBlockRun]
  apply Alias.scope
  unfold BodyStmt.steps
  apply SiteWalk.bind _ (fun _ => step tail last)
  apply SiteWalk.loop
  intro s mem _
  have line : SiteWalk c sp k (Check.stepStmtAt d s) := by
    cases d with
    | zero => rw [Check.stepStmtAt.eq_def]; exact atSite (Walks.failure _)
    | succ d => exact checks.actionLine limit (lines s mem)
  exact line.bind fun _ => SiteWalk.ret _

end LocalChecks

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed

