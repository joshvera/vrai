import Pipeline.IR.Check
import Pipeline.Surface.Tr.Reading
import Pipeline.IR.SimInt
import Pipeline.Replay
import Pipeline.Surface.Verify
import Pipeline.Surface.GenG.Overflow

/-!
# Recursion and the integer mode, in the kernel

Recursion: `gauss d` has an invariant that calls a recursive function, at depth `d`. At
`SpockIR.maxDepth` the IR route proves it (the lowering emits an IR function and a call, with
no unrolling) and agrees with the Typed TLA route; at a depth too small for its calls the
Typed TLA run errs and both routes reject.

Integer mode: `wide m` doubles a counter past `i64`. Under `math` it is safe; under
`checked64` the step errs. `ci/overflow/overflow.spock` is the same model in spock's syntax:
spock reports `integer overflow` on `doubling`, and here its elaborated model is proved unsafe.
`below_least`, `partial_sums` and `set_sizes` of that file are safe: spock answers on each, and
`elab` erred on the first two before F0019's change of `lo..n` and `sum`. These verdicts run
the typed translator under `native_decide` and carry its axiom; the others use Lean's three.
-/

namespace Pipeline.Proofs

open TypedTLA
open Pipeline.IR
open Pipeline.Surface (OfElab ElabSafe ElabUnsafe elabUnsafeK elabSafeK)

/-! ### Recursion -/

/-- `sumTo(n) = if n == 0 { 0 } else { n + sumTo(n - 1) }`, called on `e`. -/
def sumTo (e : Expr) : Expr :=
  .letRec "sumTo" "n"
    (.ite (.eq (.var "n") (.intLit 0)) (.intLit 0)
      (.add (.var "n") (.call "sumTo" (.sub (.var "n") (.intLit 1)))))
    (.call "sumTo" e)

/-- A counter `0..3` with the invariant `2 * sumTo(self) == self * (self + 1)`, under
`checked64` and recursion depth `d`. -/
def gauss (d : Nat) : Model where
  deadlock := false
  init := .ret (.intLit 0)
  next := .req (.lt (.var "self") (.intLit 3)) (.ret (.add (.var "self") (.intLit 1)))
  invs := [.eq (.mul (.intLit 2) (sumTo (.var "self")))
    (.mul (.var "self") (.add (.var "self") (.intLit 1)))]
  cfg := { ints := .checked64, fuel := d }

theorem gauss_ir : verifyIR (gauss SpockIR.maxDepth) 32 100 = true := by decide +kernel

/-- **A recursive function through the IR**: lowered to an IR function and a call. -/
theorem gaussIR : Safe (gauss SpockIR.maxDepth) := verifyIR_sound gauss_ir

example : verifyIR (gauss SpockIR.maxDepth) 32 100 = verifyK (gauss SpockIR.maxDepth) 100 := by
  rw [gauss_ir]; decide +kernel

/-- Depth 3 is one short of `sumTo(3)`: the Typed TLA run errs. -/
theorem gaussShallow_unsafe : ¬ Safe (gauss 3) := refuteB_sound (fuel := 100) (by decide +kernel)

/-- Depth 4 suffices in Typed TLA. -/
theorem gaussFour : Safe (gauss 4) := verifyK_sound (fuel := 100) (by decide +kernel)

/-- The IR route claims only models whose depth covers the engine's: it rejects both. -/
example : verifyIR (gauss 3) 32 100 = false := by decide +kernel
example : verifyIR (gauss 4) 32 100 = false := by decide +kernel

/-- `TypedTLA.eval` has no functions: a call errs, as an unbound variable does. -/
example : eval (fun _ => none) (.call "sumTo" (.intLit 0)) = .err := rfl

/-! ### Integer mode -/

/-- A counter from `2^62` that doubles while below `2^64`. -/
def wide (m : IntMode) : Model where
  deadlock := false
  init := .ret (.intLit (2 ^ 62))
  next := .req (.lt (.var "self") (.intLit (2 ^ 64))) (.ret (.mul (.var "self") (.intLit 2)))
  invs := []
  cfg := { ints := m }

/-- Under mathematical integers the counter reaches `2^64` and stops. -/
theorem wideMath : Safe (wide .math) := verifyK_sound (fuel := 100) (by decide +kernel)

/-- **Under `checked64` the same model errs**: `2^62 * 2` is not an `i64`. -/
theorem wideChecked_unsafe : ¬ Safe (wide .checked64) :=
  refuteB_sound (fuel := 100) (by decide +kernel)

/-- The IR route rejects it too: the IR's `chk` is the same check (`same_chk`). -/
example : verifyIR (wide .checked64) 32 100 = false := by decide +kernel

/-- **spock's `integer overflow` on `doubling`, as a Lean verdict** on the model
the typed translator makes of `ci/overflow/overflow.spock`. -/
theorem overflowDoubling : ElabUnsafe (Surface.Tr.Frontend.ofJson Surface.GenG.overflow) "doubling" :=
  elabUnsafeK (fuel := 100) (by native_decide)

/-- `bounded` stops below `2^62`: spock's `ok`. -/
theorem overflowBounded : ElabSafe (Surface.Tr.Frontend.ofJson Surface.GenG.overflow) "bounded" :=
  elabSafeK (fuel := 100) (by native_decide)

/-! ### Where spock answers and a first reading of the construct overflows (F0019)

Each model is `ok` in spock, and the diff of its tree against spock's IR agrees. -/

/-- **`0..n` at the least 64-bit integer is the empty set**: `elab` writes `lo..n` as `lo..=n`
without `n` (`rangeExcl`), so the bound `n - 1` is not computed. -/
theorem overflowBelowLeast : ElabSafe (Surface.Tr.Frontend.ofJson Surface.GenG.overflow) "below_least" :=
  elabSafeK (fuel := 100) (by native_decide)

/-- **A sum adds in the order of the values and checks each partial sum**: -1, 0,
`i64::MAX`. From the right, `1 + i64::MAX` overflows. -/
theorem overflowPartialSums : ElabSafe (Surface.Tr.Frontend.ofJson Surface.GenG.overflow) "partial_sums" :=
  elabSafeK (fuel := 100) (by native_decide)

/-- `len`, `subsets`, `flatten` and `maps` as Typed TLA's `setCard`, `powerset`, `bigUnion`
and `setMaps`. -/
theorem overflowSetSizes : ElabSafe (Surface.Tr.Frontend.ofJson Surface.GenG.overflow) "set_sizes" :=
  elabSafeK (fuel := 100) (by native_decide)

end Pipeline.Proofs
