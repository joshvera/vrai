import Pipeline.Surface.Verify
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.GenG.EffectsTokenRing

/-!
# Negative control: `lossy` is `bag` up to stuttering

`examples/effects/token_ring.spock`'s `Lossy.send` either delivers or returns `self` with
`Sent::Lost`, and `pass` then keeps the token. After handler substitution, a lost send is a
self-loop. So the substituted `lossy` model has the same reachable states as `bag` and the
same state-changing steps: `Proofs/ElabFx.tokenRingLossy` ("a network that may lose the
token") proves nothing that `tokenRingBag` does not, and no reachable behaviour loses a token.
-/

namespace Pipeline.Proofs.Nonvacuity.Lossy

open Pipeline Pipeline.Surface TypedTLA

def moves (M : Model) (S : List Val) : List (Val × Val) :=
  S.flatMap fun s => ((M.evA (Model.env s) M.next).1.filter (· != s)).map (s, ·)

def sameUpToStutter (M N : Model) : Bool :=
  match searchSorted M, searchSorted N with
  | .ok S, .ok T => S == T && moves M S == moves N T
  | _, _ => false

/-- The effect form of model `m` of `token_ring.spock`, from the typed translator. -/
def fx (m : String) : Except String FxModel :=
  ((Tr.Frontend.ofJson GenG.effectsTokenRing).fxMeaning m).map (·.model)

/-- Both effect models translate, and their substituted models have the same reachable states
and the same state-changing steps (6 states). -/
theorem lossy_eq_bag :
    (match fx "bag", fx "lossy" with
     | .ok B, .ok L => sameUpToStutter B.subst L.subst &&
         (match searchSorted B.subst with | .ok S => S.length == 6 | _ => false)
     | _, _ => false) = true := by native_decide

/-- The control: `lossy` has more steps than `bag`, all of them self-loops. -/
theorem lossy_has_selfloops :
    (match fx "bag", fx "lossy" with
     | .ok B, .ok L => (match searchSorted L.subst with
         | .ok S => S.any fun s => (L.subst.evA (Model.env s) L.subst.next).1.contains s &&
             !(B.subst.evA (Model.env s) B.subst.next).1.contains s
         | _ => false)
     | _, _ => false) = true := by native_decide

end Pipeline.Proofs.Nonvacuity.Lossy
