import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleConstants

/-! F0019, #440. Type definitions check struct fields, variant payloads
and uncached aliases before callable registration. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat}

private theorem fields {ds : List _root_.Surface.FieldDecl}
    (support : Tables (site c sp) c.st) (src : Good (modelFocus c j) ds)
    (away : Good ((site c sp).home j) ds) :
    SiteWalk c sp (modelFocus c j) (Check.fields ds) :=
  Alias.fields (k := modelFocus c j) (home := j) (n := checkDepth)
    (fun _ _ good => (modelChecks support j).ty (Nat.le_refl _) good) src away

local macro "register_row" : tactic => `(tactic| (
  refine Alias.cache (fun _ => rfl) ?_
  intro s start
  exact start.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))

private theorem kind (id ty) :
    SiteWalk c sp (modelFocus c j) (Check.setKind id ty) := by
  unfold Check.setKind
  register_row

private theorem payload {p : _root_.Surface.Payload}
    (support : Tables (site c sp) c.st) (src : Good (modelFocus c j) p)
    (away : Good ((site c sp).home j) p) :
    SiteWalk c sp (modelFocus c j) (match p with
      | .none => pure []
      | .named fs => Check.fields fs
      | .positional ts => (ts.zip (List.range ts.length)).mapM fun (te, i) => do
          return (⟨toString i, ← Check.ty te⟩ : Check.Field)) := by
  cases p with
  | none => exact SiteWalk.ret _
  | named => exact fields support src away
  | positional =>
    apply SiteWalk.list
    rintro ⟨t,i⟩ mem
    apply SiteWalk.bind ((modelChecks support j).ty (Nat.le_refl checkDepth)
      (away t (List.of_mem_zip mem).1))
    intro _; exact SiteWalk.ret _

set_option maxHeartbeats 2400000 in
theorem definitions (support : Tables (site c sp) c.st) :
    SiteWalk c sp (modelFocus c 0) Check.defineTypes := by
  unfold Check.defineTypes
  apply SiteWalk.read
  intro _ _
  apply SiteWalk.bind
  · apply SiteWalk.loop
    intro u _ _
    apply SiteWalk.bind
    · apply SiteWalk.inUnit
      unfold Check.unit
      apply SiteWalk.read
      intro b active
      have cur : b.cur = u := congrArg Mode.cur active.1.mode
      apply SiteWalk.bind
      · apply SiteWalk.loop
        intro item mem _
        have src := active.1.sources.files b.cur item mem
        have away := ((active.2 sp support).files b.cur).1 item mem
        rw [cur] at src away
        cases item <;> try exact SiteWalk.ret _
        case struct =>
          dsimp only
          apply SiteWalk.read
          intro _ _
          unfold Check.q Check.unit
          apply SiteWalk.read
          intro _ _
          split
          · apply SiteWalk.bind (fields (j := u) support src.1 away.1)
            intro _
            apply SiteWalk.bind (kind _ _)
            intro _
            split
            · apply SiteWalk.bind
              · apply SiteWalk.loop
                intro _ _ _
                split
                · apply SiteWalk.bind
                  · register_row
                  intro _; exact SiteWalk.ret _
                exact SiteWalk.ret _
              intro _; exact SiteWalk.ret _
            exact SiteWalk.ret _
          exact SiteWalk.ret _
        case type d =>
          dsimp only
          split
          · exact SiteWalk.ret _
          change Good (modelFocus c u) d.def_ at src
          change Good ((site c sp).home u) d.def_ at away
          cases h : d.def_ with
          | atoms => exact SiteWalk.ret _
          | alias =>
            apply SiteWalk.bind (namedWalk support _)
            intro _; exact SiteWalk.ret _
          | variant ds =>
            rw [h] at src away
            apply SiteWalk.read
            intro _ _
            unfold Check.q Check.unit
            apply SiteWalk.read
            intro _ _
            split
            · apply SiteWalk.bind
              · apply SiteWalk.loop
                rintro ⟨ctor,i⟩ pos _
                dsimp only
                split
                · exact atSite (Walks.failure _)
                have mem := (List.of_mem_zip pos).1
                have work := payload (j := u) (p := ctor.payload) support
                  (src ctor mem) (away ctor mem)
                cases p : ctor.payload <;> rw [p] at work <;> apply SiteWalk.bind work
                all_goals
                  intro _
                  apply SiteWalk.read
                  intro _ _
                  apply SiteWalk.bind
                  · register_row
                  intro _; exact SiteWalk.ret _
              intro _
              apply SiteWalk.bind (kind _ _)
              intro _; exact SiteWalk.ret _
            exact SiteWalk.ret _
      intro _; exact SiteWalk.ret _
    intro _; exact SiteWalk.ret _
  intro _; exact SiteWalk.ret _

/-- Only callable registration remains between type definitions and
the first pass that installs derived fields. -/
def CallChecks (c : Cx) : Prop :=
  ∀ {sp g m} {w : History g m c.st} (ph : Phases w) (r : Runs w.source ph.declared),
    BodyCharge c.st c.unit sp → Tables (site c sp) c.st → Ready c (modelFocus c 0) r.defined →
      Interval c sp r.defined r.registered

theorem withDefinitions (inj : BodyLimits.SpanInjective c.st) (calls : CallChecks c) :
    PhaseInputs c := by
  apply phases inj
  intro sp g m w ph r charge support
  obtain ⟨ready,steps⟩ := definitions support r.types (r.beforeTypes ph (sourceState w charge inj))
  exact ⟨steps,calls ph r charge support ready⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Registration
