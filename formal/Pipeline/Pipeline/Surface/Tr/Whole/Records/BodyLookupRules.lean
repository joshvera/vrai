import Pipeline.Surface.Tr.Whole.Records.BodyRequirements

/-! F0019, #440. Track local missing-record sites across the
requirements monad. Named limits stop a branch, and child failures
belong to a separate recursive visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Requirements
open _root_.Surface
open BodyLimits (ScanCx)
variable {c : ScanCx} {n : Nat} {s : Span}

def Gaps {α} (allowed : Span → Prop) (r : Requirements α) :=
  ∀ ⦃loc⦄, r.issue loc .missingRecord → allowed loc

namespace Gaps
variable {α β : Type} {allowed : Span → Prop} {a : Requirements α}

theorem pure {x : α} : Gaps allowed (Pure.pure x) := fun _ h => False.elim h

theorem bind {f : α → Requirements β} (left : Gaps allowed a)
    (right : ∀ x, Gaps allowed (f x)) : Gaps allowed (a >>= f) := by
  rintro loc (why | ⟨x,_,why⟩)
  · exact left why
  exact right x why

theorem loop {xs : List α} {acc : β} {f : α → β → Requirements (ForInStep β)}
    (each : ∀ x ∈ xs, ∀ y, Gaps allowed (f x y)) : Gaps allowed (forIn xs acc f) := by
  induction xs generalizing acc with
  | nil => rw [List.forIn_nil]; exact pure
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x List.mem_cons_self acc)
    intro step
    cases step
    · exact pure
    exact ih (fun x hit => each x (List.mem_cons_of_mem _ hit))

theorem branch {p : Prop} [Decidable p] {a' : Requirements α} (yes : Gaps allowed a)
    (no : Gaps allowed a') : Gaps allowed (if p then a else a') := by split <;> assumption

theorem ask {x eq} : Gaps allowed ((source c).ask x eq) := fun _ h => False.elim h

theorem pay {msg} : Gaps allowed ((source c).pay s n msg) := by
  cases n with
  | zero => exact fun _ h => nomatch h.2
  | succ => exact fun _ h => False.elim h

theorem limit {tag} : Gaps allowed (Requirements.fault (α := α) s (.limit tag)) :=
  fun _ h => nomatch h.2

theorem stopped {tag} {f : α → Requirements β} :
    Gaps allowed (Requirements.fault s (.limit tag) >>= f) := by
  rintro loc (why | ⟨_,bad,_⟩)
  · exact nomatch why.2
  contradiction

end Gaps

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Requirements
