import Cert.Spock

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

namespace SpockCert
open SpockIR LeslieSim

/-- What a `--chunk j/k` process may leave out of the file: every row of `tgt` and `seg` at a
    node `n % k ≠ j`, unless a spec fairness instance `i % k = j` is in the chunk, or the
    chunk is chunk `0` and the model has a fairness condition (the graph check of the one and
    the machine-closure test of the other read every row). Two files that agree elsewhere get the same `certifyChunk`, so the chunk's
    verdict on the emptied file is its verdict on the whole one, and `certifyChunk_all`
    applies to the whole file. -/
theorem certifyChunk_local (w : World) (F F' : File) (k j : Nat)
    (hst : F.st = F'.st) (hrep : F.rep = F'.rep) (hini : F.ini = F'.ini) (hq : F.q = F'.q)
    (hlv : F.levels = F'.levels) (hd : F.depth = F'.depth)
    (hrow : ∀ n, n % k = j →
      F.tgt.getD n #[] = F'.tgt.getD n #[] ∧ F.seg.getD n #[] = F'.seg.getD n #[])
    (hall : ((∃ i : w.I, i.val % k = j) ∨ (j = 0 ∧ w.helpers.size ≠ 0)) →
      F.tgt = F'.tgt ∧ F.seg = F'.seg ∧ F.wit = F'.wit) :
    certifyChunk w F k j = certifyChunk w F' k j := by
  by_cases hi : (∃ i : w.I, i.val % k = j) ∨ (j = 0 ∧ w.helpers.size ≠ 0)
  · obtain ⟨h1, h2, h3⟩ := hall hi
    cases F; cases F'; simp_all
  · have hnot : ∀ i : w.I, i.val % k ≠ j := fun i h => hi (Or.inl ⟨i, h⟩)
    have hj0 : j ≠ 0 ∨ w.helpers.size = 0 := by
      by_cases h0 : j = 0
      · exact Or.inr (Classical.byContradiction fun h => hi (Or.inr ⟨h0, h⟩))
      · exact Or.inl h0
    have hsize : F.st.size = F'.st.size := by rw [hst]
    have hinit : w.oracle.checkInit (F.lcert w) = w.oracle.checkInit (F'.lcert w) := by
      funext a s
      cases F; cases F'
      simp only at hst hrep hini
      subst hst hrep hini
      rfl
    have hnode : ∀ n, (decide (n % k ≠ j) || w.oracle.checkNode (F.lcert w) n) =
        (decide (n % k ≠ j) || w.oracle.checkNode (F'.lcert w) n) := by
      intro n
      by_cases hn : n % k = j
      · obtain ⟨ht, hs⟩ := hrow n hn
        rw [LiveOracle.checkNode_congr w.oracle (F.lcert w) (F'.lcert w) n]
        · simp only [File.lcert, hsize]
        · simp only [File.lcert, hst]
        · simp only [File.lcert, hrep]
        · simp only [File.lcert, hq]
        · rfl
        · funext a; simp only [File.lcert, ht, hsize]
        · funext a; simp only [File.lcert, hs]
      · simp [hn]
    have hsz : (F.lcert w).size = (F'.lcert w).size := hsize
    have hnv : w.nonvacuousAt F j = w.nonvacuousAt F' j := by
      rw [World.nonvacuousAt_rowfree hj0, World.nonvacuousAt_rowfree hj0]
    simp only [certifyChunk, hinit, hst, hsz, hnode, hnv]
    simp [hnot]
