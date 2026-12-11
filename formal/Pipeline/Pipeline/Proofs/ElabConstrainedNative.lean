import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.Fifo
import Pipeline.Surface.GenG.Tcp

/-!
# Compiled verdicts about models with constraints (M10)

As `Proofs/ElabConstrained`, by `native_decide`: each theorem trusts the Lean compiler and
carries the one axiom `native_decide` adds for it.
-/

namespace Pipeline.Proofs.ElabConstrained

open Pipeline.Surface

/-- **`fifo.spock`, `three_messages`** (3,864 states of the model): under the state constraint
`q_constraint`, `self.q.len() <= Q_LEN`. A successor with a longer queue is not a state of the
model; the declared types hold of it. -/
theorem fifoThreeMessages : ElabSafeC (Tr.Frontend.ofJson GenG.fifo) "three_messages" := elabSafeCN (by native_decide)

/-- The constraint is what makes the model finite: its states are those of the search under
the constraint, and some step leaves them. -/
theorem fifoThreeMessages_excludes : checkElab (Tr.Frontend.ofJson GenG.fifo) "three_messages" (fun M =>
    match searchC M with
    | .ok S => S.length == 3864 && S.any fun s =>
        (M.evA (Model.env s) M.next).1.any fun s' => M.inModel s s' == some false
    | .error _ => false) = true := by native_decide

/-- **`tcp.spock`, `two_peers`** (1,182 states of the model): under the state constraint
`no_retransmission` and the step constraint `single_active_open`, the assumption
`peers_assumption` and the invariant `inv` hold. -/
theorem tcpTwoPeers : ElabSafeC (Tr.Frontend.ofJson GenG.tcp) "two_peers" := elabSafeCN (by native_decide)

/-- Both constraints exclude a step: one fails `no_retransmission` at its successor, another
holds it and fails `single_active_open`. -/
theorem tcpTwoPeers_excludes : checkElab (Tr.Frontend.ofJson GenG.tcp) "two_peers" (fun M =>
    match searchC M with
    | .ok S => S.length == 1182 &&
        (S.any fun s => (M.evA (Model.env s) M.next).1.any fun s' =>
          M.stateIn s' == some false) &&
        (S.any fun s => (M.evA (Model.env s) M.next).1.any fun s' =>
          M.stateIn s' == some true && M.stepIn s s' == some false)
    | .error _ => false) = true := by native_decide

end Pipeline.Proofs.ElabConstrained

#print axioms Pipeline.Proofs.ElabConstrained.fifoThreeMessages
#print axioms Pipeline.Proofs.ElabConstrained.tcpTwoPeers
