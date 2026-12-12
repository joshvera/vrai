import Surface.Check.ContractEnumeration

/-! Experimental F0026. Lift the byte proof through the provider loop. -/

namespace Surface.Check.Contracts

open MonadAttach (CanReturn)

-- Refer to the evaluator and the byte proof's IO inversion lemmas in
-- their original modules without changing the visibility of either.
open Lean in
local macro:max "reviewed% " id:ident : term => do
  let ns := `Surface.Check.Contracts
  let name := id.getId.eraseMacroScopes
  let mod := if name == `returned_bind || name == `returned_pure then
    `Surface.Check.ContractEnumeration else ns
  return mkIdent (mkPrivateNameCore mod (ns ++ name))

local notation "V" => reviewed% Verdict
local notation "success" => reviewed% Verdict.success
local notation "combine" => reviewed% Verdict.combine
local notation "invoke" => reviewed% call
local notation "byteVal" => reviewed% Scalar.byte
local notation "boolVal" => reviewed% Scalar.bool

private theorem combine_success (a b : V) (h : combine a b = success) :
    a = success ∧ b = success := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

-- Keep the incoming verdict arbitrary. Success of the tail forces the
-- combined verdict at its head to be success, hence both operands were.
theorem all_byte_providers_sound (st : St) (constants : reviewed% Constants)
    (cs : List Contract) (initial : V)
    (run : CanReturn (forIn cs initial fun c v => do
      return ForInStep.yield (combine v (← reviewed% enumerate st constants c true 256))) success) :
    initial = success ∧
    ∀ c ∈ cs,
      (∃ x < 256, invoke st constants c.admission [byteVal x] = .ok (boolVal true)) ∧
      ∀ x < 256, ProviderAt st constants c x := by
  induction cs generalizing initial with
  | nil =>
    rw [List.forIn_nil] at run
    exact ⟨reviewed% returned_pure run, by simp⟩
  | cons c cs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step, row, rest⟩ := reviewed% returned_bind run
    obtain ⟨v, hv, yieldStep⟩ := reviewed% returned_bind row
    cases reviewed% returned_pure yieldStep
    obtain ⟨h, tail⟩ := ih _ rest
    obtain ⟨start, rfl⟩ := combine_success _ _ h
    exact ⟨start, List.forall_mem_cons.mpr ⟨byte_provider_sound st constants c hv, tail⟩⟩

/-- For a fixed selection and initialized constants, a zero provider
exit over the full domain implies feasibility and every byte duty for
each selected contract. No correctness of source resolution is assumed
beyond identifying the actual inputs to this run. -/
theorem check_providers_sound (g : Graph) (model : String) (enabled : Bool)
    (info : ModelInfo) (st : St) (constants : reviewed% Constants)
    (selected : reviewed% selectedModel g model enabled = .ok (info, st))
    (initialized : reviewed% initConstants st = .ok constants)
    (run : CanReturn (check g model enabled true 256) 0) :
    info.contracts ≠ [] ∧ ∀ c ∈ info.contracts,
      (∃ x < 256, invoke st constants c.admission [byteVal x] = .ok (boolVal true)) ∧
      ∀ x < 256, ProviderAt st constants c x := by
  simp only [check, selected, initialized, Nat.lt_irrefl, ↓reduceIte] at run
  split at run
  · obtain ⟨_, _, ret⟩ := reviewed% returned_bind run
    cases reviewed% returned_pure ret
  next nonempty =>
    refine ⟨by simpa using nonempty, ?_⟩
    split at run
    · obtain ⟨_, _, ret⟩ := reviewed% returned_bind run
      cases reviewed% returned_pure ret
    obtain ⟨_, values, rest⟩ := reviewed% returned_bind run
    cases reviewed% returned_pure values
    obtain ⟨⟨early, _⟩, assumptions, finish⟩ := reviewed% returned_bind rest
    cases early with
    | some code =>
      -- A failed assumption exits with 150. No assumption can exit with 0.
      cases reviewed% returned_pure finish
      have impossible := enumeration_sound _ _ (fun _ => True)
        (fun s => s.1 = some 0) (fun _ => False) (fun _ => True) (by
          intro a s r _ step
          split at step
          · cases reviewed% returned_pure step
            simp
          · obtain ⟨_, _, ret⟩ := reviewed% returned_bind step
            cases reviewed% returned_pure ret
            simp) assumptions rfl trivial
      simp at impossible
    | none =>
      obtain ⟨v, loop, ret⟩ := reviewed% returned_bind finish
      have ok := reviewed% returned_pure ret
      cases v <;> cases ok
      exact (all_byte_providers_sound st constants info.contracts success loop).2

#print axioms all_byte_providers_sound
#print axioms check_providers_sound
end Surface.Check.Contracts
