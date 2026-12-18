import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleProperties

/-! F0019, #440. Refinements obtain their settings from the registered
specification and count fairness entries in its declaring unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {c : Cx} {sp : Span} {j : Nat}

variable {s t : St}

/-- The shared expression frame gives state equality. For the pattern
slot, read the spec from the additional tables at the same active state. -/
theorem findSpec {p : _root_.Surface.Path} {item : SpecItem} {unit}
    (tables : Tables (site c sp) c.st) (live : Ready c (modelFocus c j) s)
    (run : (Check.findSpec p).run s = .ok ((item,unit),t)) :
    t = s ∧ Good ((site c sp).home unit) item := by
  refine ⟨(BodyExpr.Ordinary.foundSpec live.1 run).1,?_⟩
  rw [Check.findSpec,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨key,_,_,tail⟩ := bindRun run
  split at tail
  · rename_i row found
    cases tail
    exact (live.2 sp tables).specs key _ found
  contradiction

/-- Successful setting collection can extend the accumulator, but
never advances the checker. Keep the invariant at each reached prefix. -/
theorem collectResult {α β : Type} {xs : List α} {init out : β}
    {step : α → β → M (ForInStep β)}
    (run : (forIn xs init step).run s = .ok (out,t))
    (P : β → Prop) (start : P init)
    (one : ∀ x ∈ xs, ∀ a, P a → ∀ y z, (step x a).run s = .ok (y,z) →
      z = s ∧ match y with | .yield v | .done v => P v) :
    t = s ∧ P out := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨rfl,start⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,m,first,tail⟩ := bindRun run
    obtain ⟨rfl,good⟩ := one x (.head _) init start v m first
    cases v with
    | done v => cases tail; exact ⟨rfl,good⟩
    | yield v => exact ih tail good (fun i mem => one i (.tail _ mem))

theorem specSettings {item : SpecItem} {unit values}
    (src : Good ((site c sp).home unit) item)
    (run : (Check.specSettings item unit).run s = .ok (values,t)) :
    t = s ∧ Good ((site c sp).home unit) values := by
  rw [Check.specSettings,StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨_,_,loop,last⟩ := bindRun run
  cases last
  apply collectResult loop (Good ((site c sp).home unit)) Good.nil
  intro e mem acc good y z run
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
