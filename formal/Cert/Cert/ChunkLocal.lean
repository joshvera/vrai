import Cert.NodeCert

/-!
Chunk-local loading (F0014, binary certificates). `checkNode c n` reads node `n`'s own row
of `tgt`, `seg` and `wit`, and only the node-indexed fields `st`, `rep`, `q` otherwise. So a
checker of the nodes `n % k = j` may leave every other row unset: it reaches the same verdict
on its nodes as one given every row. `checkNode_congr` states that.
-/

namespace LeslieSim

variable {σ : Type u} {τ : Type v} {O : Type w} {ι : Type x} {κ : Type y}
  [DecidableEq σ] [DecidableEq τ] [DecidableEq O] [DecidableEq κ]

namespace LiveOracle
variable (o : LiveOracle σ τ O ι κ)

omit [DecidableEq κ] in
/-- Two certificates that agree on the node-indexed fields and on node `n`'s row get the same
    `checkNode` at `n`. -/
theorem checkNode_congr (c c' : LCert σ τ ι κ) (n : Nat)
    (hsize : c.size = c'.size) (hst : c.st = c'.st) (hrep : c.rep = c'.rep) (hq : c.q = c'.q)
    (hstrong : c.strong = c'.strong) (ht : c.tgt n = c'.tgt n) (hseg : c.seg n = c'.seg n) :
    o.checkNode c n = o.checkNode c' n := by
  have hm : ∀ j, c.m n j = c'.m n j := fun j => by simp only [LCert.m, hseg]
  have hg : ∀ j l, c.g n j l = c'.g n j l := fun j l => by simp only [LCert.g, hseg, hrep]
  have hsf : ∀ i j, o.segFair c i n j = o.segFair c' i n j := fun i j => by
    simp only [segFair, hm, hg, hq, ht]
  have he : o.checkEdge c n = o.checkEdge c' n := by
    funext j s'
    simp only [checkEdge, ht, hsize, hst, hseg, hrep, hstrong, hsf]
  simp only [checkNode, hst, hrep, hq, he]

end LiveOracle

end LeslieSim
