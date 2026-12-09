import Pipeline.TokenRing
import Pipeline.Proofs.TokenRingTree44

namespace Pipeline.TokenRing

theorem check44 : checkTree (model 4 4) tree44 = true := by decide +kernel

/-- **Dijkstra's token ring, 4 nodes, 4 counter values** (256 states). -/
theorem safe44 : Safe (model 4 4) := checkTree_sound _ _ check44

end Pipeline.TokenRing
#print axioms Pipeline.TokenRing.safe44
