import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleChoice

/-! F0019, #440. Run the model interval against the committed formula
registry. Model lowering may write unrelated pattern observations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat}

private theorem callable {e : SExpr} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) e) (key) :
    Walk c sp j (Check.callable e key) :=
  Walk.lift (Pass.Safe.callable _ _) ((modelChecks tables j).callable src key)

private theorem actions (e key init next ty) :
    Walk c sp j (Check.actionsOf e key init next ty) :=
  Walk.lift (Pass.Safe.actionsOf _ _ _ _ _) (SiteWalk.actionsOf _ _ _ _ _)

theorem predicates {settings : Slots.Entries} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) settings) (ty key states) :
    Walk c sp j (BodyRecords.predicateSettings settings ty key states) := by
  unfold BodyRecords.predicateSettings
  split
  · rename_i v hit
    apply Walk.bind
    · apply Walk.loop
      intro e mem _
      apply Walk.bind (callable tables (Good.listOf (Good.lookup src v hit) e mem) key)
      rintro ⟨_,_⟩
      repeat' first | exact Walk.ret _ | exact Walk.fail | split
    intro _; exact Walk.ret _
  exact Walk.ret _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The model and spec are read at the reached state. Each accepted
setting continues with the accumulated model information. A rejected
setting has no committed suffix. -/
theorem lowering (tables : Tables (site c sp) c.st) :
    Walk c sp 0 (Check.lowerModel false) := by
  refine ⟨Pass.Safe.lowerModel false,?_⟩
  intro s info t run nd reg live
  unfold Check.lowerModel at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨result,_,loop,rest⟩ := bindRun run
  clear run
  obtain ⟨rfl,model⟩ := entries tables live loop
  obtain ⟨choice,spec,after⟩ := selectSpec tables live rest
  clear rest loop
  refine Walk.steps ?_ after nd reg live
  clear after
  apply behaviorChoice tables model spec
  rintro ⟨init,next,ty⟩
  apply Walk.bind (stateType ty)
  intro _
  extract_lets hidden inputs collectPredicates fairTail terminal checks assumptions shape log enabled ioSettings
  have endChecks : ∀ i, Walk c sp 0 (terminal () i) := by
    intro i
    unfold terminal
    extract_lets props
    have formulas : ∀ x, Walk c sp 0 (props x) := by
      intro x
      unfold props fairTail
      exact suffix tables model spec _ ty _ _
    split
    · rename_i v hit
      dsimp only
      apply Walk.cond
      · intro _; exact Walk.fail
      intro _
      apply Walk.bind (callable tables (Good.lookup model v hit) "terminal")
      rintro ⟨_,_⟩
      repeat' first | exact formulas () | exact Walk.fail | split
    exact formulas ()
  have pred : ∀ key n, Walk c sp 0 (collectPredicates key n) :=
    fun key n => predicates tables model ty key n
  have validate : ∀ i, Walk c sp 0 (checks () i) := by
    intro i
    unfold checks
    iterate 5
      apply Walk.bind (pred _ _)
      intro _
    extract_lets deadlock symmetry
    have flag : Walk c sp 0 (deadlock ()) := by
      unfold deadlock
      repeat' first | exact endChecks _ | exact Walk.fail | split
    have atoms : Walk c sp 0 (symmetry ()) := by
      unfold symmetry
      split
      · apply Walk.bind
        · apply Walk.loop
          intro e _ _
          split
          · apply Walk.bind Walk.state
            intro _
            apply Walk.bind (Walk.qualify _)
            intro _
            split
            · apply Walk.bind
              · unfold Check.defOf
                apply Walk.bind Walk.state
                intro _; exact Walk.ret _
              intro _
              split
              · exact Walk.ret _
              exact Walk.fail
            exact Walk.fail
          exact Walk.fail
        intro _; exact flag
      exact flag
    split
    · rename_i v hit
      apply Walk.bind (callable tables (Good.lookup model v hit) "view")
      rintro ⟨_,_⟩
      repeat' first | exact atoms | exact Walk.fail | split
    exact atoms
  have assume : Walk c sp 0 (assumptions ()) := by
    unfold assumptions
    split
    · rename_i v hit
      apply Walk.bind _ validate
      apply Walk.loop
      intro e mem _
      apply Walk.bind (callable tables (Good.listOf (Good.lookup model v hit) e mem) _)
      rintro ⟨_,_⟩
      repeat' first | exact Walk.ret _ | exact Walk.fail | split
    exact validate _
  have logs : Walk c sp 0 (log ()) := by
    unfold log
    split
    · rename_i v hit
      split
      · apply Walk.bind (callable tables (Good.lookup model v hit) "log")
        rintro ⟨_,_⟩
        repeat' first | exact assume | exact Walk.fail | split
      exact Walk.fail
    exact assume
  have io : ∀ xs, Walk c sp 0 (ioSettings () xs) := by
    intro xs
    unfold ioSettings
    extract_lets env
    have environment : ∀ flag, Walk c sp 0 (env () flag) := by
      intro flag
      unfold env
      split
      · apply Walk.cond
        · intro _; exact Walk.fail
        intro _
        apply Walk.bind (actions _ _ _ _ _)
        intro _
        split
        · exact Walk.fail
        exact logs
      exact logs
    split
    · apply Walk.bind (actions _ _ _ _ _)
      intro _
      split
      · exact Walk.fail
      exact environment enabled
    exact environment inputs
  split
  · exact Walk.bind (actions _ _ _ _ _) io
  exact io hidden

/-- With model lowering accounted for, only the declaration setup
interval and its output tables remain outside the selected block. -/
def Setup (c : Cx) : Prop :=
  ∀ {sp g m} {h : History g m c.st} (ph : Phases h), BodyCharge c.st c.unit sp →
    Tables (site c sp) ph.declared ∧ Interval c sp h.source ph.declared

theorem phaseInputsOfSetup (setup : Setup c) : PhaseInputs c :=
  phaseInputs (c := c) setup (fun h => lowering h)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
