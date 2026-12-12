import Surface.Check.Contracts
import Lean.PrivateName

/-!
Experimental F0026. A result of the provider loop, for one resolved contract
and fixed state and constants. No claim about callers or about resolving the
contract from source.
-/

namespace Surface.Check.Contracts

open MonadAttach (CanReturn)

-- Invert only successful IO returns. Printing can fail, and no law about
-- the text or success of an IO operation is needed.
private theorem returned_bind {α β : Type} {act : IO α} {k : α → IO β} {b : β}
    (h : CanReturn (act >>= k) b) : ∃ a, CanReturn act a ∧ CanReturn (k a) b := by
  obtain ⟨w, w', h⟩ := h
  change EST.bind act k w = .ok b w' at h
  unfold EST.bind at h
  cases ha : act w with
  | error => simp [ha] at h
  | ok a v => exact ⟨a, ⟨w, v, ha⟩, v, w', by simpa [ha] using h⟩

private theorem returned_pure {α : Type} {a b : α}
    (h : CanReturn (pure a : IO α) b) : a = b := by
  obtain ⟨w, w', h⟩ := h
  exact (EST.Out.ok.inj h).1

/-- A successful finite scan cannot have taken a failing early exit.
Every continued row satisfies its obligation. If the initial state was
not accepting, some row must also have supplied an admission. -/
theorem enumeration_sound {α σ : Type} (xs : List α) (step : α → σ → IO (ForInStep σ))
    (live accept : σ → Prop) (admits valid : α → Prop)
    (row : ∀ x s r, live s → CanReturn (step x s) r → match r with
      | .done t => ¬ accept t
      | .yield t => live t ∧ valid x ∧ (accept t → accept s ∨ admits x))
    {start stop : σ} (run : CanReturn (forIn xs start step) stop) (ok : accept stop) (init : live start) :
    (accept start ∨ ∃ x ∈ xs, admits x) ∧ ∀ x ∈ xs, valid x := by
  induction xs generalizing start with
  | nil =>
    rw [List.forIn_nil] at run
    cases returned_pure run
    exact ⟨.inl ok, by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r, hr, rest⟩ := returned_bind run
    have h := row x start r init hr
    cases r with
    | done t =>
      cases returned_pure rest
      exact False.elim (h ok)
    | yield t =>
      obtain ⟨ht, hx, hw⟩ := h
      obtain ⟨witness, all⟩ := ih rest ht
      refine ⟨?_, List.forall_mem_cons.mpr ⟨hx, all⟩⟩
      rcases witness with ht | ⟨y, hy, ha⟩
      · exact (hw ht).imp_right fun ha => ⟨x, .head _, ha⟩
      · exact .inr ⟨y, .tail _ hy, ha⟩

-- Contracts predates the module system. Resolve its private names
-- locally to refer to the original definitions without copying them or
-- changing the executable's API.
open Lean in
local macro:max "reviewed% " id:ident : term => do
  let ns := `Surface.Check.Contracts
  return mkIdent (mkPrivateNameCore ns (ns ++ id.getId.eraseMacroScopes))

open Lean in
local macro "unfold_enumerate" h:ident : tactic => do
  let ns := `Surface.Check.Contracts
  let name := mkIdent (mkPrivateNameCore ns (ns ++ `enumerate))
  `(tactic| unfold $name:ident at $h:ident)

local notation "invoke" => reviewed% call
local notation "byteVal" => reviewed% Scalar.byte
local notation "boolVal" => reviewed% Scalar.bool

/-- The provider obligation at one byte. Only an admitted input needs a
return, and the promise receives that exact return as its second argument. -/
def ProviderAt (st : St) (constants : reviewed% Constants) (c : Contract) (x : Nat) : Prop :=
  (∃ b, invoke st constants c.admission [byteVal x] = .ok (boolVal b)) ∧
  (invoke st constants c.admission [byteVal x] = .ok (boolVal true) →
    ∃ result, invoke st constants c.subject [byteVal x] = .ok result ∧
      invoke st constants c.promise [byteVal x, result] = .ok (boolVal true))

/-- Success of the reviewed exhaustive provider loop implies feasibility
and all provider duties over the complete u8 domain. -/
theorem byte_provider_sound (st : St) (constants : reviewed% Constants) (c : Contract)
    (run : CanReturn (reviewed% enumerate st constants c true 256) (reviewed% Verdict.success)) :
    (∃ x < 256, invoke st constants c.admission [byteVal x] = .ok (boolVal true)) ∧
    ∀ x < 256, ProviderAt st constants c x := by
  unfold_enumerate run
  obtain ⟨stop, loop, finish⟩ := returned_bind run
  clear run
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  -- The for-loop state holds an optional early return, two counts and
  -- the first witness. A normal finish needs a witness. No early exit
  -- in provider mode can carry success.
  let accepts := fun (s : Option (reviewed% Verdict) × Nat × Nat × Option Nat) =>
    match s.1 with
    | some v => v = reviewed% Verdict.success
    | none => s.2.2.2.isSome = true
  have ok : accepts stop := by
    clear loop
    rcases stop with ⟨_ | v, n, m, _ | w⟩
    · obtain ⟨_, _, h⟩ := returned_bind finish
      cases returned_pure h
    · rfl
    · exact returned_pure finish
    · exact returned_pure finish
  clear finish
  have result := enumeration_sound _ _ (fun s => s.1 = none) accepts
    (fun x => invoke st constants c.admission [byteVal x] = .ok (boolVal true))
    (ProviderAt st constants c) (by
      intro x s r live step
      clear loop ok
      rcases s with ⟨v, a, b, w⟩
      change v = none at live
      subst v
      dsimp only [ite_true] at step
      split at step
      -- False skips the body and preserves the previous witness.
      · cases returned_pure step
        simp_all [ProviderAt]
      case' h_2 =>
        -- True sets or keeps the witness. Both paths run the same body
        -- and pass its successful return to the promise.
        simp only [↓reduceIte] at step
        split at step <;> split at step
        case' h_1 | h_1 =>
          obtain ⟨value, pureValue, step⟩ := returned_bind step
          cases returned_pure pureValue
          split at step
          · cases returned_pure step
            simp_all [ProviderAt]
          -- A false promise fails with or without a source location.
          · obtain ⟨_, _, site⟩ := returned_bind step
            split at site
            · split at site
              obtain ⟨_, _, verdict⟩ := returned_bind site
              cases returned_pure verdict
              simp [accepts]
            · cases returned_pure site
              simp [accepts]
      -- The remaining admission, body and promise errors all report
      -- specError after one or two successful diagnostic writes.
      all_goals
        obtain ⟨v, report, done⟩ := returned_bind step
        cases returned_pure done
        clear step
        try split at report
        all_goals
          repeat obtain ⟨_, _, report⟩ := returned_bind report
          cases returned_pure report
          simp [accepts]
    ) loop ok rfl
  change (accepts (none, 0, 0, none) ∨ ∃ x ∈ List.range' 0 256, _) ∧ ∀ x ∈ List.range' 0 256, _ at result
  simpa [accepts, List.mem_range'_1] using result

#print axioms enumeration_sound
#print axioms byte_provider_sound
end Surface.Check.Contracts
