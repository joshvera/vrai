import Composed.SemWP
import Composed.Examples.LawfulCounter

/-!
# `vcgen` on the semantic monad

The program of `Examples.LawfulCounter`, proved with `Std.WP` and its `vcgen` tactic through
`Sem.instStdWPMonad` and the specifications in `Sem.StdWPSpec`. `vcgen` goes through the `do`
block, the `if` and the choice, and leaves two arithmetic goals.
-/

namespace Composed.Examples.LawfulCounter

open Composed.Sem Std.WP

set_option experimental.vcgen true

theorem tick_spec_stdWP (bound n₀ : Nat) (h : n₀ < bound) :
    Std.WP.Triple (tick bound) (fun s => s = n₀) (fun _ s => s = n₀ + 2 ∨ s = n₀ + 3)
      (fun _ _ => False) := by
  vcgen [tick]
  case vc1 hn _ hd =>
    subst hn
    have hd' : d ∈ [1, 2] := hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd'
    rcases hd' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  case vc2 hn hge =>
    subst hn
    exact absurd h hge

/-- The same, read semantically (`stdWP_wp_iff`): total correctness, no error outcome. -/
theorem tick_wp_stdWP (bound n₀ : Nat) (h : n₀ < bound) :
    (tick bound).wp (fun _ s => s = n₀ + 2 ∨ s = n₀ + 3) (fun _ _ => False) n₀ :=
  stdWP_wp_iff.1 ((tick_spec_stdWP bound n₀ h).le_wp n₀ rfl)

end Composed.Examples.LawfulCounter
