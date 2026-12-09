import Cert.Spock
/-!
How much fairness a refinement theorem is about. `certifyIR_sound` quantifies over the spec's
fairness instances and the model's helpers of `World.ofIR prog k`; with none of either it is a
safety theorem. `fairShape` reads both lists' strengths off the World, so a kernel-checked
certificate can state them next to its `refines` (`spockcert --lean` writes that statement).
-/
open SpockIR

namespace SpockCert

/-- The strengths (`true` = strong, `false` = weak) of the spec's fairness instances and of
the model's helpers, in the World of refinement `k` of `prog`. -/
def fairShape (prog : Program) (k : Nat) : Option (List Bool × List Bool) :=
  (World.ofIR prog k).toOption.map fun w =>
    (w.spec.toList.map (·.strong), w.helpers.toList.map (·.strong))

/-- Counts of a refinement's fairness. -/
structure FairCounts where
  specStrong : Nat
  specWeak : Nat
  helperStrong : Nat
  helperWeak : Nat
  deriving DecidableEq, Repr

def fairCounts (prog : Program) (k : Nat) : Option FairCounts :=
  (fairShape prog k).map fun (s, h) =>
    { specStrong := s.count true, specWeak := s.count false,
      helperStrong := h.count true, helperWeak := h.count false }

end SpockCert
