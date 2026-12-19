import MapWitness
import Pipeline.SymEval

namespace F0029.Machine
open TypedTLA Pipeline.SymEval

/-- Partial correctness for all choices, plus freedom from evaluation
faults. Nonempty initialization and progress are separate obligations. -/
def AllResults (P : Val → Prop) (r : Outcomes) : Prop := r.2 = false ∧ ∀ v ∈ r.1, P v

namespace AllResults
variable {P : Val → Prop} {a b : Outcomes}

theorem give {v} (h : P v) : AllResults P ([v],false) :=
  ⟨rfl,by simpa using h⟩

theorem empty : AllResults P ([],false) := ⟨rfl,by simp⟩

theorem both (ha : AllResults P a) (hb : AllResults P b) : AllResults P (together a b) :=
  ⟨by simp [together,ha.1,hb.1],fun v hv => (List.mem_append.mp hv).elim (ha.2 v) (hb.2 v)⟩

theorem over {f : Val → Outcomes} {xs} (h : ∀ i ∈ xs, AllResults P (f i)) :
    AllResults P (collect f xs) := by
  induction xs with
  | nil => exact empty
  | cons i xs ih =>
    exact both (h i List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem i hv))

theorem guard {c : Bool} (h : c = true → AllResults P a) :
    AllResults P (reqR (.ok (.bool c)) a) := by
  cases c
  · exact empty
  · exact h rfl

end AllResults

theorem every_true {f : Val → EvalRes} {xs : List Val}
    (h : ∀ i ∈ xs, f i = .ok (.bool true)) : every f xs = .ok (.bool true) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [every,h x List.mem_cons_self]
    exact ih fun v hv => h v (List.mem_cons_of_mem _ hv)

end F0029.Machine
