import Pipeline.Check
import Pipeline.Search

/-!
# `verify`: search and check in one closed term

No certificate: a verdict is the proposition `verify M = true`, closed by `decide +kernel` (small
models, `verifyK` with a structural search) or `native_decide` (`verifyN`, with `Std.TreeSet`).
The searches are unproved and need not be: `verifyK_sound` and `verifyN_sound` hold for any
tree the search returns, because `checkTree` checks it.
-/

namespace Pipeline

open TypedTLA

/-- The structural search of a model's states reachable from `seeds`: `Tree.search`. -/
def SearchK.searchFrom (M : Model) (seeds : List Val) (fuel : Nat) : VTree :=
  Tree.search Val.cmp (fun s => (M.evA (Model.env s) M.next).1) seeds fuel

/-- The structural search of a model's states, from its initial states. -/
def SearchK.search (M : Model) (fuel : Nat) : VTree :=
  SearchK.searchFrom M (sortVals (M.evA (fun _ => none) M.init).1) fuel

/-- Search and check, for the kernel. `fuel` bounds the search's depth; too little fails. -/
def verifyK (M : Model) (fuel : Nat := 1000) : Bool := checkTree M (SearchK.search M fuel)

/-- Search and check, for the compiler. -/
def verifyN (M : Model) : Bool :=
  match searchSorted M with
  | .ok S => checkTree M (Tree.ofList S)
  | .error _ => false

theorem verifyK_sound {M : Model} {fuel : Nat} (h : verifyK M fuel = true) : Safe M :=
  checkTree_sound M _ h

theorem verifyN_sound {M : Model} (h : verifyN M = true) : Safe M := by
  unfold verifyN at h
  split at h
  · exact checkTree_sound _ _ h
  · cases h

/-! ## A model without states -/

/-- **The verdict of a model without states** (a spock model with neither `init` nor `next`):
its assumptions hold, and it has no initial state, so nothing else is checked of it. `Safe`
does not hold of such a model: it asks for an initial state. -/
def Assumed (M : Model) : Prop :=
  M.evA (fun _ => none) M.init = ([], false) ∧
    ∀ φ ∈ M.assumes, M.ev (fun _ => none) φ = .ok (.bool true)

def verifyAssumed (M : Model) : Bool :=
  let i := M.evA (fun _ => none) M.init
  i.1.isEmpty && !i.2 && M.assumes.all (fun φ => isTrue (M.ev (fun _ => none) φ))

theorem verifyAssumed_sound {M : Model} (h : verifyAssumed M = true) : Assumed M := by
  simp only [verifyAssumed, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    List.all_eq_true, isTrue_iff] at h
  exact ⟨Prod.ext h.1.1 h.1.2, h.2⟩

end Pipeline
