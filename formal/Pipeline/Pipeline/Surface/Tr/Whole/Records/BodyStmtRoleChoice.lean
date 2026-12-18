import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleRefinement

/-! F0019, #440. Recover settings and the behavior owner before
entering the model checks. Only the chosen continuation needs support. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat} {s t : St} {α : Type}

theorem entries {resolver out}
    (tables : Tables (site c sp) c.st) (live : Ready c (modelFocus c 0) s)
    (run : (BodyRecords.modelEntryLoop resolver s.model.entries).run s = .ok (out,t)) :
    t = s ∧ Good ((site c sp).home 0) out.2.1 := by
  unfold BodyRecords.modelEntryLoop at run
  apply collectResult run (fun a => Good ((site c sp).home 0) a.2.1) Good.nil
  intro e mem acc good y z one
  have src := (live.2 sp tables).model.settings e mem
  cases e <;> dsimp only at one
  all_goals repeat' first | split at one | contradiction
  all_goals cases one
  all_goals first | exact ⟨rfl,good⟩ | exact ⟨rfl,Good.append good (Good.cons ⟨trivial,src⟩ Good.nil)⟩

theorem selectSpec {settings : Slots.Entries} {spec : Option _root_.Surface.Path}
    {next : BodyRecords.SpecChoice → M α} {x}
    (tables : Tables (site c sp) c.st) (live : Ready c (modelFocus c j) s)
    (run : (match spec with
      | some p => do
        for key in ["init", "next", "fairness"] do
          if let some e := settings.lookup key then
            Check.err e.sp s!"the model's spec, {Check.pathText p}, gives its {key}"
        let (item, unit) ← Check.findSpec p
        let choice ← pure (some (← Check.specSettings item unit, unit, item))
        next choice
      | none => do
        let choice ← pure none
        next choice : M α).run s = .ok (x,t)) :
    ∃ choice, Good ((site c sp).home j) choice ∧ (next choice).run s = .ok (x,t) := by
  split at run
  · obtain ⟨⟨⟩,_,loop,tail⟩ := bindRun run
    obtain ⟨rfl,_⟩ := collectResult loop (fun _ => True) trivial (by
      intro key _ _ _ _ _ one
      split at one
      · contradiction
      cases one
      exact ⟨rfl,trivial⟩)
    obtain ⟨⟨item,unit⟩,_,find,rest⟩ := bindRun tail
    obtain ⟨rfl,src⟩ := findSpec tables live find
    obtain ⟨ss,_,read,last⟩ := bindRun rest
    obtain ⟨rfl,values⟩ := specSettings src read
    rw [pure_bind] at last
    exact ⟨some (ss,unit,item),Good.some ⟨values,src⟩,last⟩
  · rw [pure_bind] at run
    exact ⟨none,Good.none,run⟩

theorem Walk.state : Walk c sp j (get : M St) := by
  refine ⟨fun _ _ => Pass.query,?_⟩
  intro _ _ _ run _ _
  cases run
  exact .refl _

theorem allocate (d) : Walk c sp j (Check.pushType d) := by
  apply Walk.lift (Pass.Safe.pushType d)
  unfold Check.pushType
  stmt_preserve_metadata

theorem stateless (settings rs) : Walk c sp j (Check.noStates settings rs) := by
  unfold Check.noStates
  apply Walk.bind Walk.state
  intro _
  apply Walk.bind
  · apply Walk.loop
    intro key _ _
    split
    · exact Walk.impossible (by intro _ _ _ run; contradiction)
    exact Walk.ret _
  intro _
  split
  · exact Walk.impossible (by intro _ _ _ run; contradiction)
  apply Walk.bind Walk.state
  intro _
  split
  · unfold Check.defOf
    apply Walk.bind
    · apply Walk.bind Walk.state
      intro _; exact Walk.ret _
    intro d
    split
    · exact Walk.ret _
    exact Walk.bind (allocate _) (fun _ => Walk.ret _)
  exact Walk.bind (allocate _) (fun _ => Walk.ret _)

theorem behaviorChoice {settings : Slots.Entries} {choice : BodyRecords.SpecChoice}
    {rs : List _root_.Surface.Refinement} {name : Ident} {noSt : Bool}
    {next : String × String × Check.Ty → M α}
    (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) settings)
    (selected : Good ((site c sp).home j) choice)
    (after : ∀ x, Walk c sp j (next x)) :
    Walk c sp j (match choice with
      | some (ss,unit,item) => Check.inUnit unit (Check.behavior ss "spec" item.name) >>= next
      | none => if noSt then Check.noStates settings rs >>= next
        else Check.behavior settings "model" name >>= next) := by
  rcases choice with _ | ⟨ss,unit,item⟩
  · apply Walk.cond
    · intro _; exact Walk.bind (stateless _ _) after
    intro _; exact Walk.bind (behavior tables src _ _) after
  have values : Good ((site c sp).home unit) ss := selected.unsome.1
  exact Walk.bind (Walk.inUnit (behavior tables values _ _)) after

open BodyHistory.Pass in
theorem stateType (ty : Check.Ty) :
    Walk c sp j (modify fun s => {s with stateTy := some ty}) := by
  apply Walk.lift (by checker_effect)
  stmt_preserve_metadata

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
