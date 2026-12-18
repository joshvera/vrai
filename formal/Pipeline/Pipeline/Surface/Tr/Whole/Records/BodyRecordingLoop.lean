import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPass

/-! F0019, #440. Iterate over source entries at their actual home.
An item read in an earlier iteration remains a source for that
iteration's continuation, even if the current unit has changed. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M)
open Slots (Focus Good Address quiet)

variable {s t : St} {r : Address} {k : Focus} {policy : Policy} {α β : Type}

theorem Walks.read {g : St → M α} (next : ∀ b, Active k b → Walks policy k (g b)) :
    Walks policy k (get >>= g) := by
  intro s x t run h
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  exact next s h run h

theorem Walks.pure (a : α) : Walks policy k (pure a) := by
  intro s x t run
  cases run; exact .refl _

theorem Walks.loop {xs : List α} {init : β} {step : α → β → M (ForInStep β)}
    (body : ∀ a ∈ xs, ∀ b, Walks policy k (step a b)) :
    Walks policy k (forIn xs init step) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact Walks.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Walks.bind (body x (.head _) init)
    intro result
    cases result with
    | done => exact Walks.pure _
    | yield => exact ih (fun a mem => body a (.tail _ mem))

theorem Walks.edit {f : St → St} (ok : Passive policy)
    (neutral : ∀ b, (f b).tyAt = b.tyAt ∧ (f b).wantAt = b.wantAt ∧
      (f b).monoWant = b.monoWant)
    (post : ∀ s, Active k s → Active k (f s)) : Walks policy k (modify f : M Unit) := by
  intro s x t run h
  cases run
  exact ⟨post s h,ok.change f neutral s⟩

/-- Feed only the actual spec entries into the table, keeping the
file's unit rather than the unit in the current recording mode. -/
theorem declareSpecs (ok : Passive policy) : Walks policy (quiet r) Check.declareSpecs := by
  unfold Check.declareSpecs
  apply Walks.read
  intro _ _
  apply Walks.bind
  · apply Walks.loop
    intro u _ x
    apply Walks.read
    intro b input
    apply Walks.bind
    · apply Walks.loop
      intro item mem y
      have good := input.sources.files u item mem
      cases item <;> try exact Walks.pure _
      case spec sp =>
        apply Walks.read
        intro c _
        split
        · intro _ _ _ bad; contradiction
        apply Walks.bind
        · apply Walks.edit ok
          · exact fun _ => ⟨rfl,rfl,rfl⟩
          intro s h
          have src := h.sources
          exact ⟨⟨src.names,src.consts,src.structs,src.types,src.impls,src.builtin,src.model,
            Good.insert src.specs (Good.putSpec (k := quiet r) (u := u) good),
            src.calls,src.files,src.used⟩,h.mode⟩
        · intro _; exact Walks.pure _
    · intro _; exact Walks.pure _
  · intro _; exact Walks.pure _

theorem Walks.arrayLoop {xs : Array α} {init : β} {step : α → β → M (ForInStep β)}
    (body : ∀ a ∈ xs.toList, ∀ b, Walks policy k (step a b)) :
    Walks policy k (forIn xs init step) := by
  rw [← Array.forIn_toList]
  exact Walks.loop body

theorem Walks.failure (d : Check.Diag) : Walks policy k (throw d : M α) := by
  intro s x t bad; contradiction

/-- Given validation can reject an import or a duplicate. It never
installs the expressions supplied by that import. -/
theorem checkGivens : Walks policy k Check.checkGivens := by
  unfold Check.checkGivens
  apply Walks.read
  intro _ _
  apply Walks.bind
  · apply Walks.arrayLoop
    intro unit _ _
    split
    · apply Walks.bind
      · apply Walks.loop
        intro given _ seen
        cases given <;> dsimp only
        all_goals
          apply Walks.read
          intro _ _
          repeat' first
            | exact Walks.pure _
            | exact Walks.failure _
            | split
      · intro _; exact Walks.pure _
    · exact Walks.pure _
  · intro _; exact Walks.pure _

theorem registrationPrefix
    (types : Walks policy k Check.declareTypes)
    (consts : Walks policy k (Check.declareConsts false))
    (defs : Walks policy k Check.defineTypes) :
    Walks policy k registrationInput :=
  types.bind fun _ => consts.bind fun _ => checkGivens.bind fun _ => defs

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
