import Cert.Kernel.TokenRing
import Cert.Kernel.IncrementLocked
import Cert.Kernel.IncrementLockedRacy
import Cert.Kernel.LockHs
import Cert.Kernel.LockHsPeterson
import Cert.Kernel.Peterson
import Cert.Kernel.Gate
/-!
How much fairness each kernel-checked certificate of this directory carries (written by hand;
each generated file states the strengths themselves, as its `fairness`). A `refines` theorem
quantifies over the spec's fairness instances and the model's helpers of its World
(`certifyIR_sound`); these are their numbers, by strength, checked by the kernel.

Five of the seven are safety theorems: no instance, no helper. `TokenRing` has one weak
instance and one weak helper. `Gate` (ci/fair/gate.spock) is the one with weak and strong
fairness on both sides: its spec has two strong instances (`enter(p)`) and two weak
(`leave(p)`), its model two strong helpers (`take(p)`) and four weak (`finish(p)`,
`unlock(p)`). Each kind is needed: with `take` weak, or `unlock` not fair, spock refuses the
refinement (ci/certs_refused.txt, models `starved` and `held`).

`Avoids` (ci/vacuous/avoids10.spock, the file in the `certifyPartIR` form) is not listed
here: a safety spec and one strongly fair helper, stated by `Avoids.fairness`.
-/
open SpockIR SpockCert

namespace KernelFairness

/-- No fairness: the `refines` theorem is stuttering refinement of the safety part. -/
def safety : FairCounts := { specStrong := 0, specWeak := 0, helperStrong := 0, helperWeak := 0 }

theorem incrementLocked : fairCounts IncrementLocked.prog IncrementLocked.k = some safety := by
  decide +kernel
theorem incrementLockedRacy :
    fairCounts IncrementLockedRacy.prog IncrementLockedRacy.k = some safety := by decide +kernel
theorem lockHs : fairCounts LockHs.prog LockHs.k = some safety := by decide +kernel
theorem lockHsPeterson : fairCounts LockHsPeterson.prog LockHsPeterson.k = some safety := by
  decide +kernel
theorem peterson : fairCounts Peterson.prog Peterson.k = some safety := by decide +kernel

theorem tokenRing : fairCounts TokenRing.prog TokenRing.k =
    some { specStrong := 0, specWeak := 1, helperStrong := 0, helperWeak := 1 } := by
  decide +kernel

/-- Weak and strong fairness on both sides. -/
theorem gate : fairCounts Gate.prog Gate.k =
    some { specStrong := 2, specWeak := 2, helperStrong := 2, helperWeak := 4 } := by
  decide +kernel

/-- `Gate.refines` concludes strong fairness of the spec's two strong instances: its third
conjunct per instance, `w.spec[i].strong = true → strong_fairness (w.ARun i) ea`, has a true
premise for exactly those. -/
theorem gate_strong : fairShape Gate.prog Gate.k =
    some ([true, true, false, false], [true, true, false, false, false, false]) := Gate.fairness

/-- The machine-closure test itself, run by the kernel on `Gate`'s graph with its two strongly
fair helpers. `Gate.check` does not run it: its parts prove non-vacuity from the sub-action
condition (SubAction.lean). -/
theorem gate_closure_test :
    (match World.ofIR Gate.prog Gate.k with
      | .ok w => w.nonvacuousAt Gate.file 0
      | .error _ => false) = true := by decide +kernel

end KernelFairness
