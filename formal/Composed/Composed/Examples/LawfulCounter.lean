import Composed.Lawful
import Std.Tactic.Do

/-!
# `mvcgen` on the semantic monad

A small program over `Sem Nat String`: read a counter, fail if it has reached the bound,
otherwise increment it; then pick an amount from a list and add it. `mvcgen` generates the
verification conditions of a total-correctness triple with the `Std.Do` instance of
`Composed.Lawful`; it stops inside the choice, and the last step is closed by hand with
`Sem.wpD_modify`. `triple_iff` turns the triple into the semantic statement `Sem.wp`.
`mvcgen` is deprecated in Lean 4.36 in favour of `vcgen`, which runs on the `Std.WP` instance
(`LawfulCounterWP.lean`).
-/

namespace Composed.Examples.LawfulCounter

open Std.Do Composed.Sem

set_option linter.deprecated.syntax false

/-- Increment below a bound, then add an amount picked from `[1, 2]`. -/
noncomputable def tick (bound : Nat) : Sem Nat String Unit := do
  let n ← get
  if n < bound then
    set (n + 1)
  else
    fail "full"
  let d ← pick (.list [1, 2])
  modify (· + d)

/-- Below the bound, `tick` halts without failing and raises the counter by 2 or 3. -/
theorem tick_spec (bound n₀ : Nat) (h : n₀ < bound) :
    ⦃fun s => ⌜s = n₀⌝⦄ tick bound ⦃⇓ _ s => ⌜s = n₀ + 2 ∨ s = n₀ + 3⌝⦄ := by
  mvcgen [tick]
  case vc1 s hs _ hlt =>
    intro d hd
    subst s
    show (Sem.modify (· + d) : Sem Nat String Unit).wp _ _ (n₀ + 1)
    refine wpD_modify.2 ?_
    show n₀ + 1 + d = n₀ + 2 ∨ n₀ + 1 + d = n₀ + 3
    have hd' : d ∈ [1, 2] := hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd'
    rcases hd' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  case vc2 s hs _ hge =>
    subst s
    exact absurd h hge

/-- The same fact read semantically: from `n₀ < bound`, `tick` halts and every outcome ends in
`n₀ + 2` or `n₀ + 3`; there is no error outcome. -/
theorem tick_wp (bound n₀ : Nat) (h : n₀ < bound) :
    (tick bound).wp (fun _ s => s = n₀ + 2 ∨ s = n₀ + 3) (fun _ _ => False) n₀ :=
  (triple_iff.1 (tick_spec bound n₀ h)) n₀ rfl

end Composed.Examples.LawfulCounter
