import Supplied

namespace Certificate273

theorem accepted : check ctx supplied = true := by decide +kernel

theorem certificate : Checked ctx supplied := check_sound accepted

theorem safety (x : SpockIR.Val) (hr : TypedTLA.Reachable (Init ctx) (Next ctx) x) :
    x ∈ supplied ∧ ctx.predicate 0 x = .ok true :=
  ⟨certificate.covers hr, (certificate.expand x (certificate.covers hr)).2.1.2⟩

#print axioms loaded
#print axioms requested
#print axioms accepted
#print axioms certificate
#print axioms safety

end Certificate273
