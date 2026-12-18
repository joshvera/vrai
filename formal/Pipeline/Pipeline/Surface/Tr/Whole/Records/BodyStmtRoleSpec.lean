import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleProperties

/-! F0019, #440. Refinements obtain their settings from the registered
specification and count fairness entries in its declaring unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat}

theorem findSpec {α : Type} {p : _root_.Surface.Path} {next : SpecItem × Nat → M α}
    (tables : Tables (site c sp) c.st) (eff : Pass.Safe (Check.findSpec p >>= next))
    (rest : ∀ item u, Good ((site c sp).home u) item → Walk c sp j (next (item,u))) :
    Walk c sp j (Check.findSpec p >>= next) := by
  refine ⟨eff,?_⟩
  intro s x t run nd reg live
  rw [Check.findSpec,bind_assoc,StateT.run_bind,StateT.run_get,pure_bind] at run
  have support := (live.2 sp tables).specs
  simp only [bind_assoc] at run
  refine Walk.steps ?_ run nd reg live
  apply Walk.bind (Walk.qualify p)
  · intro key
    split
    · rename_i row found
      rw [pure_bind]
      exact rest row.1 row.2 (support key row found)
    · exact Walk.impossible (by intro _ _ _ bad; contradiction)

theorem Walk.collect {α β γ : Type} {xs : List α} {init : β}
    {step : α → β → M (ForInStep β)} {next : β → M γ}
    (eff : Pass.Safe (forIn xs init step >>= next))
    (P : β → Prop) (start : P init)
    (one : ∀ x ∈ xs, ∀ a, P a → ∀ b y z, (step x a).run b = .ok (y,z) →
      z = b ∧ match y with | .yield v | .done v => P v)
    (rest : ∀ v, P v → Walk c sp j (next v)) :
    Walk c sp j (forIn xs init step >>= next) := by
  refine ⟨eff,?_⟩
  clear eff
  induction xs generalizing init with
  | nil => rw [List.forIn_nil,pure_bind]; exact (rest _ start).steps
  | cons x xs ih =>
    rw [List.forIn_cons,bind_assoc]
    intro b y z run nd reg
    obtain ⟨v,m,first,tail⟩ := bindRun run
    obtain ⟨rfl,good⟩ := one x (.head _) init start b v m first
    cases v with
    | done v => exact (rest v good).steps tail nd reg
    | yield v => exact ih good (fun i mem => one i (.tail _ mem)) tail nd reg

open BodyHistory.Pass in
theorem specSettings {α : Type} {item : SpecItem} {unit : Nat} {next : Slots.Entries → M α}
    (src : Good ((site c sp).home unit) item)
    (safe : ∀ values, Pass.Safe (next values))
    (rest : ∀ values, Good ((site c sp).home unit) values → Walk c sp j (next values)) :
    Walk c sp j (Check.specSettings item unit >>= next) := by
  simp only [Check.specSettings,bind_assoc,pure_bind]
  apply Walk.read (by checker_effect)
  intro s _
  apply Walk.collect (by checker_effect) (Good ((site c sp).home unit)) Good.nil _ rest
  intro e mem acc good b y z run
  have input := src.specEntries e mem
  cases e <;> dsimp only at run <;> try (cases run; exact ⟨rfl,good⟩)
  split at run
  · contradiction
  split at run
  · contradiction
  cases run
  exact ⟨rfl,Good.append good (Good.cons ⟨trivial,input⟩ Good.nil)⟩

theorem countedFairness {settings : Slots.Entries} (tables : Tables (site c sp) c.st)
    (src : Good ((site c sp).home j) settings) (ty) :
    Walk c sp j (do
      let mut n := 0
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
        n := n + 1
      pure n) := by
  apply Walk.bind
  · apply Walk.loop
    intro e mem _
    apply Walk.bind (Walk.withBody (fairness tables checkDepth ty j e 0 (fairnessItems src e mem)))
    intro _; exact Walk.ret _
  exact Walk.ret

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
