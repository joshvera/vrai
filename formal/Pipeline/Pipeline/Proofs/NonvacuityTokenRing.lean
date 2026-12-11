import Pipeline.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.TokenRing
import Pipeline.Surface.Verify
import Pipeline.Surface.GenG.TokenRing

/-!
# Negative controls: the token ring's safety verdicts

`Proofs/Kernel.tokenRing33`, `tokenRing44` and `Proofs/Native.tokenRing55`, `tokenRing66` prove
`Safe (TokenRing.model n m)`, whose invariants are `typeOk` and `someToken`. `init` is every
typed state, so every reachable state is initial, and

* `someToken` ("some node holds the token") is a tautology over maps on `0..n`: if
  `c[0] ≠ c[n-1]` the counters are not all equal, so two neighbours differ. It holds for
  counters outside `0..m` as well (`someToken3_tautology`).
* `Safe` therefore says only: the assumptions hold, and `next` keeps the counters in range
  without error. A ring whose `next` jumps to any configuration is `Safe` with the same
  invariants (`havoc33_safe`), and so is the elaborated `six` with a `next` that sets node 0
  to any counter (`havocSix_safe`).

The liveness theorems (`tokenRingStab33/55/66`, `Elab.tokenRingSixStab`) are the content; the
havoc rings are not stabilizing (`havoc33_notStab`).
-/

namespace Pipeline.Proofs.Nonvacuity.TokenRing

open Pipeline Pipeline.Surface TypedTLA

/-- Counters `a, b, c` at nodes `0, 1, 2`, in `mapUpdate`'s layout. -/
def ring3 (a b c : Int) : Val :=
  match (TokenRing.model 3 3).ev (fun _ => none)
      (.mapUpdate (.mapUpdate (.mapUpdate .mapEmpty (.intLit 0) (.intLit a)) (.intLit 1) (.intLit b))
        (.intLit 2) (.intLit c)) with
  | .ok v => v
  | .err => .bool false

def vals : List Int := [-2, -1, 0, 1, 2, 3, 4, 5]

/-- **`someToken 3` holds at all 512 maps on `0..3` with counters in `-2..5`**, 485 of them
outside the declared type. -/
theorem someToken3_tautology :
    (vals.all fun a => vals.all fun b => vals.all fun c =>
      isTrue ((TokenRing.model 3 3).ev (Model.env (ring3 a b c)) (TokenRing.someToken 3))) = true := by
  decide +kernel

/-- Every reachable state of the 3x3 ring is initial: `init` lists all 27 typed states. -/
theorem init33_all : ((TokenRing.model 3 3).evA (fun _ => none) (TokenRing.model 3 3).init).1.length = 27 := by
  decide +kernel

/-- The 3x3 ring with `next` replaced by "go to any typed configuration". -/
def havoc33 : Model := { TokenRing.model 3 3 with next := TokenRing.init 3 3 }

/-- **The havoc ring passes the same safety verdict as Dijkstra's ring** (`tokenRing33`). -/
theorem havoc33_safe : Safe havoc33 := verifyK_sound (fuel := 100) (by decide +kernel)

/-- The havoc ring does not stabilize, so the check that does separate them is the liveness one. -/
theorem havoc33_notStab : verifyStabK havoc33 (TokenRing.uniqueToken 3 3) 100 = false := by
  decide +kernel

/-- Node 0 takes any counter in `0..M`: a `next` with no relation to the protocol. -/
def havocNext : Action :=
  .oneOf "v" (.rangeSet (.intLit 0) (.intLit 5))
    (.ret (.mapUpdate (.var "self") (.intLit 0) (.var "v")))

/-- **The elaborated `six` with `havocNext` passes `ElabSafe`'s check**, as `Elab.tokenRingSix`
does: the safety verdict on `token_ring.spock` `six` says only that counters stay in range. -/
theorem havocSix_safe :
    checkElab (Tr.Frontend.ofJson GenG.tokenRing) "six" (plainly fun M => verifyN { M with next := havocNext }) = true := by
  native_decide

end Pipeline.Proofs.Nonvacuity.TokenRing
