# Lia: kernel-checked certificates for linear integer arithmetic

Spike. Checks the UNSAT certificates that `spock-lia` (`spock/crates/spock_lia`) writes for
`spock prove`'s obligations, so that a refutation rests on the Lean kernel rather than on z3.

- `Lia.Basic`: problems (free, atom `Σ c·x ≤ k`, AND gate definitions; root literals) and
  `Models`. `Models.slice`: a refutation of a slice (some definitions and roots dropped)
  refutes the whole problem.
- `Lia.Check`: the checker (RUP steps with hints over the Tseitin clauses, Farkas steps,
  branch-and-bound atoms) and `check_sound`.
- `Lia.Kernel`: the same checker on raw recursors and kernel `Nat` primitives, which the kernel
  evaluates about 3x faster; `checkK_eq` proves it equal to `check`.
- `Lia.Data`: `lia_data% "file"` reads a certificate; `Refutes d` is checked by
  `decide +kernel`, and `refutes_sound` gives `∀ x σ, ¬ Models d.1 x σ`.

```lean
import Lia
open Lia
set_option maxRecDepth 100000
theorem t : Refutes (lia_data% "cert.txt") := by decide +kernel
```

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Not covered: the translation from the SMT-LIB that `spock prove` emits to a `Problem`
(`spock_lia::front`, a sound relaxation of arrays, datatypes and quantifiers) is trusted.
