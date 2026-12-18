import Pipeline.Surface.Tr.Whole.Records.BodyRecordAlternatives

/-! F0019, #440. Discharging the additional export checks in a later
alternative preserves the exact pattern and checker state. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (M St IPat)
open BodyHistory (bindRun)

set_option maxHeartbeats 350000
set_option maxRecDepth 4096

private structure Replay {α : Type} (test plain : M α) : Prop where
  run : ∀ {b v z}, test.run b = .ok (v,z) → plain.run b = .ok (v,z)

private theorem Replay.same {α : Type} (f : M α) : Replay f f := ⟨fun h => h⟩

private theorem Replay.bind {α β : Type} {m n : M α} {f g : α → M β}
    (first : Replay m n) (next : ∀ v, Replay (f v) (g v)) :
    Replay (m >>= f) (n >>= g) := by
  constructor
  intro b v z run
  obtain ⟨x,u,test,rest⟩ := bindRun run
  rw [StateT.run_bind,first.run test]
  exact (next x).run rest

private theorem Replay.list {α β : Type} {f g : α → M β} {xs : List α}
    (one : ∀ x, Replay (f x) (g x)) : Replay (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact .same _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact .bind (one x) (fun _ => .bind ih (fun _ => .same _))

private theorem Replay.loop {α β : Type} {f g : α → β → M (ForInStep β)} {xs : List α} {init : β}
    (one : ∀ x y, Replay (f x y) (g x y)) :
    Replay (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact .same _
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply Replay.bind (one x init)
    intro step
    cases step with
    | done => exact .same _
    | yield => exact ih

private theorem Replay.err {α : Type} {s msg} {m : M α} : Replay (Check.err s msg) m := by
  constructor
  intro b v z run
  contradiction

private theorem unchecked (d : Nat) (p : Pattern) (t : Check.Ty) (bound : Option Exports) :
    Replay (Check.patternAt d p t bound) (Check.patternAt d p t none) := by
  induction d generalizing p t bound with
  | zero => rw [Check.patternAt.eq_def,Check.patternAt.eq_def]; exact .same _
  | succ d ih =>
    cases bound with
    | none => exact .same _
    | some names =>
      obtain ⟨kind,s⟩ := p
      rw [Check.patternAt.eq_def,Check.patternAt.eq_def]
      cases kind <;> dsimp only
      all_goals
        with_reducible repeat' first
          | exact Replay.same _
          | exact Replay.err
          | exact ih _ _ _
          | apply Replay.list; intro item; cases item
          | apply Replay.loop; intro item acc; cases item
          | refine Replay.bind ?_ (fun x => ?_)
          | split

theorem replayPattern {d : Nat} {p : Pattern} {t : Check.Ty} {bound : Option Exports}
    {b z : St} {pat : IPat}
    (run : (Check.patternAt d p t bound).run b = .ok (pat,z)) :
    (Check.patternAt d p t none).run b = .ok (pat,z) :=
  (unchecked d p t bound).run run

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
