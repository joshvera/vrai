import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleDefinitions

/-! F0019, #440. Callable registration installs impl metadata before
choosing ordinary headers. Only the receiver and signature types
can check expressions in this pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat} {s : St} {α : Type}

private theorem patternState (start : Ready c (modelFocus c j) s)
    (support : Tables (site c sp) c.st) : State ((site c sp).home j) s := by
  refine ⟨(start.2 sp support).change,start.1.mode,?_,?_,?_⟩ <;> intro _ h <;> contradiction

private theorem administrative [Support α] {f : M α} (support : Tables (site c sp) c.st)
    (same : ∀ {s t x}, f.run s = .ok (x,t) → t.patternRoles = s.patternRoles)
    (safe : ∀ pos, Tables (site c pos) c.st → Slots.Safe ((site c pos).home j) f) :
    SiteWalk c sp (modelFocus c j) f := by
  intro s x t run start
  have step := fun pos h => (safe pos h (patternState start h) run).1
  refine ⟨⟨Want.resumeSources (Tables.inactive _ ?_) (step sp support).mode,
    fun pos h => (step pos h).toTables.change⟩,unchanged run (same run)⟩
  intro u live
  have bad : none = some c.key := live.2
  contradiction

open Check (builtinHead monoImpl q) in
private def prepare (j : Nat) (xs : List _root_.Surface.Item) : M (Std.HashMap (String × String) _root_.Surface.TypeExpr) :=
  forIn xs ({} : Std.HashMap (String × String) _root_.Surface.TypeExpr) fun item acc => do
    let mut acc := acc
    if let .trait t := item then
      if j == 0 && t.keyword == .trait && t.typeParams.isEmpty then
        for method in t.items do
          acc := acc.insert (t.name.text, method.name.text) method.ret
    let .impl i := item | return .yield acc
    if ← builtinHead i then
      modify fun s => { s with builtinImpls := s.builtinImpls ++ [(j,i)] }
    else if i.traitPath.isNone && (← monoImpl i) then
      let key ← q i.ty.text
      modify fun s => { s with genericImpls := s.genericImpls.insert key ((s.genericImpls.getD key []) ++ [(j,i)]) }
    return .yield acc

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

attribute [local instance] Good.opaqueReturns in
private theorem prepareWalk (support : Tables (site c sp) c.st)
    (start : Ready c (modelFocus c j) s) :
    SiteWalk c sp (modelFocus c j) (prepare j s.units[s.cur]!.file.items) := by
  apply administrative support
  · intro b t x run
    have keeps : BodyExpr.Lexical.Keeps (fun a => a.patternRoles = b.patternRoles)
        (prepare j s.units[s.cur]!.file.items) := by
      unfold prepare Check.monoImpl Check.builtinHead Check.q Check.unit
      open Lean Elab Tactic in
        run_tac
          BodyExpr.Lexical.preserveProof (``SameRoles.declareSpecs).getPrefix
            (fun goal => goal.assumption) (← getMainGoal)
    exact keeps rfl run
  intro pos tables
  have h := patternState start tables
  rw [show s.cur = j from congrArg Mode.cur h.mode]
  unfold prepare Check.monoImpl Check.builtinHead
  checker_slots

private theorem chosen {k : FocusFor .pattern} :
    Slots.Safe (k.home j) Check.fnItems := by
  unfold Check.fnItems Check.monoImpl Check.builtinHead
  checker_slots

private theorem install (support : Tables (site c sp) c.st) (key : String) (v : Check.Callable) :
    SiteWalk c sp (modelFocus c j)
      (modify fun s => { s with callables := s.callables.insert key v } : M Unit) := by
  apply administrative support (by intro b t x h; cases h; rfl)
  intro pos _
  have ok : Good ((site c pos).home j) v := by cases v <;> trivial
  checker_slots

private theorem ordinary {β : Type} {next : List BodyHistory.Header → M β}
    (support : Tables (site c sp) c.st)
    (step : ∀ hs, Good ((site c sp).home j) hs → SiteWalk c sp (modelFocus c j) (next hs)) :
    SiteWalk c sp (modelFocus c j) (Check.fnItems >>= next) := by
  intro b x z run start
  obtain ⟨hs,t,get,last⟩ := bindRun run
  have src := (chosen (k := site c sp) (patternState start support) get).2
  rw [Pass.itemsRun] at get
  cases get
  exact step _ src last start

private theorem fieldsRead (t : Check.Ty) :
    SiteWalk c sp (modelFocus c j) (Check.structFields t) := by
  unfold Check.structFields
  split
  · unfold Check.defOf
    intro s v z run
    rw [StateT.run_bind,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,pure_bind] at run
    split at run <;> cases run <;> exact Carries.refl _
  exact SiteWalk.ret _

set_option maxHeartbeats 6000000 in
theorem callables (support : Tables (site c sp) c.st) :
    SiteWalk c sp (modelFocus c 0) Check.declareCallables := by
  unfold Check.declareCallables
  apply SiteWalk.read
  intro _ _
  apply SiteWalk.bind
  · apply SiteWalk.loop
    intro u _ _
    apply SiteWalk.bind
    · apply SiteWalk.inUnit
      unfold Check.unit
      apply SiteWalk.read
      intro b start
      apply SiteWalk.bind (prepareWalk (j := u) support start)
      intro returns
      apply ordinary (j := u) support
      intro hs headers
      apply SiteWalk.bind
      · apply SiteWalk.loop
        rintro ⟨o,i,f⟩ mem ⟨⟩
        have good : Good ((site c sp).home u) f := (headers _ mem).2.2
        dsimp (config := {zeta := false}) only
        -- Keep the shared continuations folded until the corresponding
        -- branch. Inlining them duplicates all later signature checks.
        extract_lets formula params read checked
        split
        case isFalse => intro _ _ _ bad; contradiction
        apply SiteWalk.bind
        · intro s v z run
          rw [Pass.keyRun s (o,i,f)] at run
          cases run; exact Carries.refl _
        intro key
        apply SiteWalk.read
        intro _ _
        extract_lets commit post
        split
        · intro _ _ _ bad; contradiction
        unfold post
        clear checked post
        have finish : ∀ r, SiteWalk c sp (modelFocus c u) (commit r) := by
          intro r
          unfold commit
          apply SiteWalk.bind
          · refine Alias.cache (fun _ => rfl) ?_
            intro _ active
            exact active.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          intro _
          clear commit
          cases formula with
          | some fair =>
            dsimp (config := {zeta := false}) only
            extract_lets
            split
            · intro _ _ _ bad; contradiction
            apply SiteWalk.read
            intro _ _
            apply SiteWalk.bind (install support _ _)
            intro _; exact SiteWalk.ret _
          | none =>
            dsimp (config := {zeta := false}) only
            apply SiteWalk.bind
            · cases o with
              | none => exact SiteWalk.ret _
              | some id =>
                rw [Option.mapM_some,← bind_pure_comp]
                apply SiteWalk.bind (namedWalk support id)
                intro _; exact SiteWalk.ret _
            intro owner
            extract_lets signature
            have check : ∀ r ts, SiteWalk c sp (modelFocus c u) (signature r ts) := by
              intro _ _
              unfold signature
              apply SiteWalk.bind
              · apply SiteWalk.loop
                rintro ⟨_,ty,_⟩ pos _
                apply SiteWalk.bind (Alias.selfScope ((modelChecks support u).ty
                  (t := ty) (Nat.le_refl checkDepth) (good.1 _ pos)))
                intro _; exact SiteWalk.ret _
              intro _
              apply SiteWalk.bind (Alias.selfScope ((modelChecks support u).ty
                (t := f.ret) (Nat.le_refl checkDepth) good.2.1))
              intro ret
              cases f.kind <;> dsimp only
              case fn =>
                apply SiteWalk.bind (install support _ _)
                intro _; exact SiteWalk.ret _
              case action =>
                apply SiteWalk.read
                intro _ _
                apply SiteWalk.bind (fieldsRead _)
                intro _
                split
                · intro _ _ _ bad; contradiction
                apply SiteWalk.bind (install support _ _)
                intro _; exact SiteWalk.ret _
            cases f.selfParam
            · exact check () _
            cases owner
            · intro _ _ _ bad; contradiction
            exact check () _
        split
        · split
          · dsimp only
            split
            · exact finish ()
            apply SiteWalk.bind
            · refine Alias.cache (fun _ => rfl) ?_
              intro _ active
              exact active.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            exact finish
          exact finish ()
        exact finish ()
      intro _; exact SiteWalk.ret _
    intro _; exact SiteWalk.ret _
  intro _; exact SiteWalk.ret _

/-- A declaration run can write other patterns. The selected one is
disjoint from the visited signatures, bounds and constant values. -/
theorem setup (inj : BodyLimits.SpanInjective c.st) : Model.Setup c := by
  intro sp g m w ph charge
  obtain ⟨r⟩ := schedule ph
  have init := sourceState w charge inj
  have decl := r.tables ph init
  have support := finalTables ph decl
  obtain ⟨ready,defs⟩ := definitions support r.types (r.beforeTypes ph init)
  have calls := (callables support r.calls ready).2
  have vals := r.constantInterval ph charge inj support
  exact ⟨decl,(reserved r.names r.constants r.givens).seq (defs.seq
    (calls.seq ((installed r.fields r.specs).seq vals)))⟩

/-- Selection at the committed job supplies the span budget. -/
theorem phases (c : Cx) : PhaseInputs c := by
  intro sp g m w rs ph selected job
  exact Model.phaseInputsOfSetup (setup (BodyLimits.roots_spanInjective selected)) ph selected job

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
