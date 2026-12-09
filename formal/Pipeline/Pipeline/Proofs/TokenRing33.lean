import Pipeline.TokenRing
import Pipeline.Proofs.TokenRingStates33

namespace Pipeline.TokenRing

theorem check33 : checkWith (model 3 3) states33 = true := by decide +kernel

/-- **Dijkstra's token ring, 3 nodes, 3 counter values**: there is an initial state, nothing
reachable errs, and every reachable state is well typed and has a token. -/
theorem safe33 : Safe (model 3 3) := check_sound _ _ check33

end Pipeline.TokenRing
#print axioms Pipeline.TokenRing.safe33
