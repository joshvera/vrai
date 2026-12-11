import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.HourClock
import Pipeline.Surface.GenG.ResetCause
import Pipeline.Surface.GenG.SnapshotOrder
import Pipeline.Surface.GenG.SeatReservations

/-!
# Compiled verdicts about models with step properties and a terminal predicate (M10)

Each theorem is `ElabSafeC`: `SafeC` (`Pipeline/Constrained.lean`) of the model the typed
translator makes of the source graph `surface_ast_dump` wrote, which is in the statement. The
translation, the search and the check run in one closed term that `native_decide` evaluates.
Axioms: Lean's three and that theorem's `native_decide` axiom.
-/

namespace Pipeline.Proofs.ElabConstrained

open Pipeline.Surface

/-- **`hour_clock.spock`, `hc2`** (12 states): every step that changes the state holds the step
property `hc_nxt2`, `next.hr == self.hr % 12 + 1`; nothing errs, no state is a deadlock and
`hr` stays within `1..=12`. -/
theorem hourClockHc2 : ElabSafeC (Tr.Frontend.ofJson GenG.hourClock) "hc2" := elabSafeCK (fuel := 100) (by native_decide)

/-- The model has a step property, so `ElabSafe`'s check does not pass on it: `Safe` does not
speak about step properties. -/
example : checkElab (Tr.Frontend.ofJson GenG.hourClock) "hc2" (plainly (verifyK · 100)) = false := by native_decide

/-- `hc`, the same clock without the step property, is plain: its `ElabSafe` gives `ElabSafeC`. -/
theorem hourClockHc : ElabSafeC (Tr.Frontend.ofJson GenG.hourClock) "hc" :=
  ElabSafe.safeC (elabSafeK (fuel := 100) (by native_decide))

/-- **`examples/reset_cause.spock`, `one_reader`** (4 states): a state without successors holds
the terminal predicate `closed`. -/
theorem resetCauseOneReader : ElabSafeC (Tr.Frontend.ofJson GenG.resetCause) "one_reader" :=
  elabSafeCK (fuel := 100) (by native_decide)

/-- Negative test: without its terminal predicate the model deadlocks. -/
example : checkElab (Tr.Frontend.ofJson GenG.resetCause) "one_reader"
    (fun M => !verifyCK { M with terminal := none } 100 &&
      refuteCB { M with terminal := none } 100) = true := by native_decide

/-- **`examples/snapshot_order.spock`, `two_views`** (5 states): the step property
`held_stays_put` and the terminal predicate `complete`. -/
theorem snapshotOrderTwoViews : ElabSafeC (Tr.Frontend.ofJson GenG.snapshotOrder) "two_views" :=
  elabSafeCK (fuel := 100) (by native_decide)

/-- **`examples/seat_reservations.spock`, `first_booking_wins`** (9 states): the step property
`bookings_kept`. -/
theorem seatReservationsFirstBookingWins : ElabSafeC (Tr.Frontend.ofJson GenG.seatReservations) "first_booking_wins" :=
  elabSafeCK (fuel := 100) (by native_decide)

/-- **`examples/seat_reservations.spock`, `booking_overwritten`: the step property
`bookings_kept` is violated**, as spock reports (`expect = step_property(..)`). -/
theorem seatReservationsBookingOverwritten :
    OfElab (Tr.Frontend.ofJson GenG.seatReservations) "booking_overwritten" (¬ SafeC ·) :=
  elabUnsafeCK (fuel := 100) (by native_decide)

/-- It is the step property that fails: without it the model passes. -/
example : checkElab (Tr.Frontend.ofJson GenG.seatReservations) "booking_overwritten"
    (fun M => verifyCK { M with stepProps := [] } 100) = true := by native_decide

end Pipeline.Proofs.ElabConstrained

#print axioms Pipeline.Proofs.ElabConstrained.hourClockHc2
#print axioms Pipeline.Proofs.ElabConstrained.hourClockHc
#print axioms Pipeline.Proofs.ElabConstrained.resetCauseOneReader
#print axioms Pipeline.Proofs.ElabConstrained.snapshotOrderTwoViews
#print axioms Pipeline.Proofs.ElabConstrained.seatReservationsFirstBookingWins
#print axioms Pipeline.Proofs.ElabConstrained.seatReservationsBookingOverwritten
