import Pipeline.Surface.Verify
import Pipeline.Surface.Gen.HourClock
import Pipeline.Surface.Gen.ResetCause
import Pipeline.Surface.Gen.SnapshotOrder
import Pipeline.Surface.Gen.SeatReservations

/-!
# Kernel-checked verdicts about models with step properties and a terminal predicate (M10)

Each theorem is `ElabSafeC`: `SafeC` (`Pipeline/Constrained.lean`) of the model `elabModel`
makes of the tree `ast_dump` wrote, which is in the statement. The search and the check run in
one closed term that `decide +kernel` evaluates. Axioms: Lean's three.
-/

namespace Pipeline.Proofs.ElabConstrained

open Pipeline.Surface

/-- **`hour_clock.spock`, `hc2`** (12 states): every step that changes the state holds the step
property `hc_nxt2`, `next.hr == self.hr % 12 + 1`; nothing errs, no state is a deadlock and
`hr` stays within `1..=12`. -/
theorem hourClockHc2 : ElabSafeC (.elab Gen.hourClock []) "hc2" := elabSafeCK (fuel := 100) (by decide +kernel)

/-- The model has a step property, so `ElabSafe`'s check does not pass on it: `Safe` does not
speak about step properties. -/
example : checkElab (.elab Gen.hourClock []) "hc2" (plainly (verifyK · 100)) = false := by decide +kernel

/-- `hc`, the same clock without the step property, is plain: its `ElabSafe` gives `ElabSafeC`. -/
theorem hourClockHc : ElabSafeC (.elab Gen.hourClock []) "hc" :=
  ElabSafe.safeC (elabSafeK (fuel := 100) (by decide +kernel))

/-- **`examples/reset_cause.spock`, `one_reader`** (4 states): a state without successors holds
the terminal predicate `closed`. -/
theorem resetCauseOneReader : ElabSafeC (.elab Gen.resetCause []) "one_reader" :=
  elabSafeCK (fuel := 100) (by decide +kernel)

/-- Negative test: without its terminal predicate the model deadlocks. -/
example : checkElab (.elab Gen.resetCause []) "one_reader"
    (fun M => !verifyCK { M with terminal := none } 100 &&
      refuteCB { M with terminal := none } 100) = true := by decide +kernel

/-- **`examples/snapshot_order.spock`, `two_views`** (5 states): the step property
`held_stays_put` and the terminal predicate `complete`. -/
theorem snapshotOrderTwoViews : ElabSafeC (.elab Gen.snapshotOrder []) "two_views" :=
  elabSafeCK (fuel := 100) (by decide +kernel)

/-- **`examples/seat_reservations.spock`, `first_booking_wins`** (9 states): the step property
`bookings_kept`. -/
theorem seatReservationsFirstBookingWins : ElabSafeC (.elab Gen.seatReservations []) "first_booking_wins" :=
  elabSafeCK (fuel := 100) (by decide +kernel)

/-- **`examples/seat_reservations.spock`, `booking_overwritten`: the step property
`bookings_kept` is violated**, as spock reports (`expect = step_property(..)`). -/
theorem seatReservationsBookingOverwritten :
    OfElab (.elab Gen.seatReservations []) "booking_overwritten" (¬ SafeC ·) :=
  elabUnsafeCK (fuel := 100) (by decide +kernel)

/-- It is the step property that fails: without it the model passes. -/
example : checkElab (.elab Gen.seatReservations []) "booking_overwritten"
    (fun M => verifyCK { M with stepProps := [] } 100) = true := by decide +kernel

end Pipeline.Proofs.ElabConstrained

#print axioms Pipeline.Proofs.ElabConstrained.hourClockHc2
#print axioms Pipeline.Proofs.ElabConstrained.hourClockHc
#print axioms Pipeline.Proofs.ElabConstrained.resetCauseOneReader
#print axioms Pipeline.Proofs.ElabConstrained.snapshotOrderTwoViews
#print axioms Pipeline.Proofs.ElabConstrained.seatReservationsFirstBookingWins
#print axioms Pipeline.Proofs.ElabConstrained.seatReservationsBookingOverwritten
