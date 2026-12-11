import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.HourClock
import Pipeline.Surface.GenG.TokenRing
import Pipeline.Proofs.ElabRefineNative

/-!
# Compiled verdicts about `.spock` files' temporal properties (S3b)

`ElabProps`: every property of the model, as `elabTemp` reads it, holds on every fair
behaviour under the model's own weak and strong fairness conditions; the model is safe and its
fairness is machine closed. By `native_decide`: each theorem carries the one axiom it adds.
-/

namespace Pipeline.Proofs.ElabProps

open Pipeline.Surface
open Pipeline.Proofs.ElabRefine (allocatorDeps)

/-- **`hour_clock.spock`, `live`** (LiveHourClock, 12 states): under `weakly_fair(next)`,
infinitely many steps are `hc_nxt` steps that change the hour (`always_tick`, a step predicate
under `always(eventually(..))`), and every hour is shown infinitely often (`all_times`). -/
theorem hourClockLive : ElabProps (Tr.Frontend.ofJson GenG.hourClock) "live" := checkElabProps_sound (by native_decide)

/-- **`scheduling_allocator.spock`, `three_clients`** (1,690 states; seven weakly fair
actions, some under `all` binders): `clients_will_return` and `clients_will_obtain`
(`leads_to` under `all c` and `all c, r`) and `inf_often_satisfied`. -/
theorem schedulingAllocatorThree : ElabProps (Tr.Frontend.ofJson GenG.schedulingAllocator) "three_clients" :=
  checkElabProps_sound (by native_decide)

/-- **`token_ring.spock`, `six`** (46,656 states): `stab`, `eventually(always(unique_token))`,
which `Proofs/ElabNative`'s `tokenRingSixStab` proves through `Stab`; here through the general
checker. -/
theorem tokenRingSixProps : ElabProps (Tr.Frontend.ofJson GenG.tokenRing) "six" := checkElabProps_sound (by native_decide)

end Pipeline.Proofs.ElabProps

#print axioms Pipeline.Proofs.ElabProps.hourClockLive
#print axioms Pipeline.Proofs.ElabProps.schedulingAllocatorThree
#print axioms Pipeline.Proofs.ElabProps.tokenRingSixProps
